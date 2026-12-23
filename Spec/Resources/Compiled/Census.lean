import Spec.Resources.SegmentHistory
import Spec.RoundTrip.Tier2

/-!
# What the packets of one tile leave in its store (Plan.md §3 rule 3, §4 S3; T.800 B.10)

The reference budgets multiply the largest number of precincts, bands, blocks and segments with
each other. This file adds them up instead. Over the whole store of a tile,

* the passes of all segments are the passes of its packets, so `Limits.maxCodingPasses` bounds
  their sum over the image;
* every segment holds a pass, and every byte range came with a pass, so the same number bounds
  the segments and the ranges before translation to the tile-parts;
* the code-blocks of the tile are at most `Limits.maxCodeBlocks`, and its precincts at most
  `Limits.maxPrecincts`.

`tile_census` states this for the store that reconstruction reads.
-/

namespace JPEG2000.Spec.Resources.Compiled.Census

open JPEG2000 JPEG2000.Header JPEG2000.Bytes JPEG2000.TilePart JPEG2000.Progression
open JPEG2000.Tier2.Packet JPEG2000.Tier2.Headers JPEG2000.Tier2.Geometry
open PacketTraversal PacketLocalWork SegmentHistory
open Tier2Equiv (bind_ok)
open AssemblyCost (rangeCount)

/-- Sum of `f` over an array. -/
def total {α : Type} (xs : Array α) (f : α → Nat) : Nat := (xs.toList.map f).sum

/-- Replacing one entry changes the sum by at most the growth of that entry. -/
theorem total_set {α : Type} (f : α → Nat) {xs : Array α} {i : Nat} {old new : α} {n : Nat}
    (get : xs[i]? = some old) (h : f new ≤ f old + n) :
    total (xs.setIfInBounds i new) f ≤ total xs f + n := by
  have aux (ys : List α) (j : Nat) (ok : ys[j]? = some old) :
      ((ys.set j new).map f).sum ≤ (ys.map f).sum + n := by
    induction ys generalizing j with
    | nil => simp at ok
    | cons y ys ih =>
      cases j with
      | zero => simp at ok; subst y; simp; omega
      | succ j =>
        have := ih j (by simpa using ok)
        simp only [List.set, List.map_cons, List.sum_cons]; omega
  simpa [total] using aux xs.toList i (by simpa using get)

/-- Termwise comparison of two sums. -/
theorem total_le {α : Type} (xs : Array α) (f h : α → Nat) (le : ∀ x ∈ xs, f x ≤ h x) :
    total xs f ≤ total xs h := by
  unfold total
  have aux (ys : List α) (le : ∀ x ∈ ys, f x ≤ h x) : (ys.map f).sum ≤ (ys.map h).sum := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le y (by simp)) (ih fun x hx => le x (by simp [hx]))
  exact aux _ fun x hx => le x (Array.mem_toList_iff.mp hx)

/-- Mapping the entries moves the map into the weight. -/
theorem total_map {α β : Type} (xs : Array α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (f ∘ g) := by
  simp [total, Array.toList_map, List.map_map]

/-- A pushed entry adds its weight. -/
theorem total_push {α : Type} (xs : Array α) (x : α) (f : α → Nat) :
    total (xs.push x) f = total xs f + f x := by simp [total]

/-- Sum over the segments of a code-block. -/
def blockSum (f : Segment → Nat) (cb : CodeBlock) : Nat := total cb.segments f

/-- Sum over the segments of the bands of a precinct. -/
def bandsSum (f : Segment → Nat) (bs : Array BandState) : Nat :=
  total bs fun b => total b.blocks (blockSum f)

/-- Sum over the segments of the precincts of a tile. -/
def statesSum (f : Segment → Nat) (ps : Array PrecState) : Nat := total ps fun st => bandsSum f st.bands

/-- `f` measures a segment, and appending a piece `(passes, range)` with at least one pass adds at
most `g` of the piece. -/
structure Weighs (f : Segment → Nat) (g : Nat × ByteRange → Nat) : Prop where
  /-- A segment opened by the piece. -/
  fresh : ∀ p rg, 1 ≤ p → f { ranges := pushRange #[] rg, passes := p } ≤ g (p, rg)
  /-- A segment continued by the piece. -/
  more : ∀ s p rg, 1 ≤ p →
    f { ranges := pushRange s.ranges rg, passes := s.passes + p } ≤ f s + g (p, rg)

private theorem push_count (xs : Array ByteRange) (r : ByteRange) :
    (pushRange xs r).size ≤ xs.size + 1 := by
  unfold pushRange
  (repeat' split) <;> simp [Array.size_pop]

/-- Passes weigh their pieces' passes. -/
theorem weighs_passes : Weighs (·.passes) (·.1) :=
  ⟨fun _ _ _ => Nat.le_refl _, fun _ _ _ _ => Nat.le_refl _⟩

/-- One unit per segment is covered by the pass that opened it. -/
theorem weighs_one : Weighs (fun _ => 1) (·.1) :=
  ⟨fun _ _ h => h, fun _ _ _ _ => Nat.le_add_right ..⟩

/-- Every range came with a pass. -/
theorem weighs_ranges : Weighs (·.ranges.size) (·.1) :=
  ⟨fun p rg h => Nat.le_trans (push_count #[] rg) (by simpa using h),
    fun s p rg h => Nat.le_trans (push_count s.ranges rg) (Nat.add_le_add_left h _)⟩

/-- Appending pieces adds at most their weight. -/
theorem addPieces_weight {f : Segment → Nat} {g : Nat × ByteRange → Nat} (w : Weighs f g)
    (cb : CodeBlock) (cont : Bool) (rs : List (Nat × ByteRange)) (pos : ∀ x ∈ rs, 1 ≤ x.1) :
    blockSum f (addPieces cb cont rs) ≤ blockSum f cb + (rs.map g).sum := by
  induction rs generalizing cb cont with
  | nil => simp [addPieces]
  | cons x xs ih =>
    obtain ⟨p, r⟩ := x
    have hp : 1 ≤ p := pos (p, r) (by simp)
    unfold addPieces
    refine Nat.le_trans (ih _ false fun y hy => pos y (by simp [hy])) ?_
    simp only [List.map_cons, List.sum_cons, blockSum]
    generalize cb.segments = ss
    have opened : total (ss.push { ranges := pushRange #[] r, passes := p }) f ≤ total ss f + g (p, r) := by
      rw [total_push]; exact Nat.add_le_add_left (w.fresh p r hp) _
    by_cases he : ss = #[]
    · subst ss
      cases cont <;> simp only [Array.back?_empty] <;> omega
    · obtain ⟨a, s, rfl⟩ := Array.exists_push_of_ne_empty he
      cases cont
      · dsimp only; omega
      · simp only [Array.back?_push, Array.pop_push]
        have := w.more s p r hp
        simp only [total_push]
        omega

/-- The header parse changes no segment. -/
private theorem block_kept (f : Segment → Nat) {L : Limits} {style layer bi k bs br out}
    (ok : headerBlock L style layer bi k bs br = .ok out) :
    out.1.blocks.map (blockSum f) = bs.blocks.map (blockSum f) ∧
      ∀ c, out.2.1 = some c → ∀ p ∈ c.pieces, 1 ≤ p.1 := by
  have field {lb : Nat} {ps : List Nat} {b : BitReader} {z} (ok : readLengths lb ps b = .ok z) :
      z.1.map Prod.fst = ps := by
    induction ps generalizing b z with
    | nil => cases ok; rfl
    | cons p ps ih =>
      simp only [readLengths] at ok
      obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok ok
      obtain ⟨⟨_, _⟩, h, ok⟩ := bind_ok ok
      cases ok
      exact congrArg (p :: ·) (ih h)
  have positive {lb : Nat} {st n i : Nat} {b : BitReader} {z}
      (ok : readLengths lb (segmentPasses st n i) b = .ok z) : ∀ p ∈ z.1, 1 ≤ p.1 := by
    intro p hp
    have mem := List.mem_map_of_mem (f := Prod.fst) hp
    rw [field ok, Tier2Equiv.segmentPasses_eq] at mem
    exact Spec.Tier1.segmentPasses_pos (Spec.Tier1.Mode.ofStyle st) n i _ mem
  unfold headerBlock at ok
  cases hx : bs.blocks[k]? with
  | none => simp [hx] at ok
  | some cb =>
    have keep (cb' : CodeBlock) (same : cb'.segments = cb.segments) :
        (bs.blocks.setIfInBounds k cb').map (blockSum f) = bs.blocks.map (blockSum f) :=
      Tier2WF.map_set_eq _ _ _ _ (by
        intro y hy; rw [hx] at hy; cases hy; unfold blockSum; rw [same])
    have bok {α β : Type} {x : Except Error α} {f : α → Except Error β} {z} :
        (x >>= f) = .ok z ↔ ∃ y, x = .ok y ∧ f y = .ok z := by
      cases x <;> simp [bind, Except.bind]
    cases prev : cb.included <;>
      simp only [hx, prev, Bool.false_eq_true, ↓reduceIte, bok, pure, Except.pure, Except.ok.injEq] at ok
    all_goals
      obtain ⟨⟨inc, src⟩, _, _, rfl, ok⟩ := ok
      cases inc
      · cases ok; exact ⟨rfl, fun c no => by cases no⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bok, Except.ok.injEq] at ok
        first
        | obtain ⟨⟨_, _, _⟩, _, _, rfl, ⟨_, _⟩, _, ⟨_, _⟩, _, _, _, ⟨_, _⟩, h, ok⟩ := ok
        | obtain ⟨_, rfl, ⟨_, _⟩, _, ⟨_, _⟩, _, _, _, ⟨_, _⟩, h, ok⟩ := ok
        cases ok
        refine ⟨keep _ rfl, ?_⟩
        rintro c eq; cases eq
        exact positive h

private def Pos (cs : Array Contribution) : Prop := ∀ c ∈ cs, ∀ p ∈ c.pieces, 1 ≤ p.1

open Tier2Equiv in
private theorem header_kept (f : Segment → Nat) {L : Limits} {layer st br out}
    (ok : headerBands L layer st br = .ok out) :
    bandsSum f out.1.bands = bandsSum f st.bands ∧ Pos out.2.1 := by
  have sums {a b : BandState} (h : a.blocks.map (blockSum f) = b.blocks.map (blockSum f)) :
      total a.blocks (blockSum f) = total b.blocks (blockSum f) := by
    unfold total
    rw [← Array.toList_map, ← Array.toList_map, h]
  have band {style bi bs b z} (ok : headerBand L style layer bi bs b = .ok z) :
      total z.1.blocks (blockSum f) = total bs.blocks (blockSum f) ∧ Pos z.2.1 := by
    rw [headerBand_eq] at ok
    obtain ⟨s, hr, ok⟩ := bind_ok ok
    cases ok
    refine forIn_inv (fun (s : BandState × BitReader × Array Contribution) =>
      total s.1.blocks (blockSum f) = total bs.blocks (blockSum f) ∧ Pos s.2.2)
      _ ?_ _ _ _ ⟨rfl, by simp [Pos]⟩ hr
    intro k s step hs ht
    unfold bandBody at ht
    obtain ⟨⟨b, c, r⟩, hb, ht⟩ := bind_ok ht
    obtain ⟨same, pos⟩ := block_kept f hb
    cases c with
    | none => cases ht; exact ⟨(sums same).trans hs.1, hs.2⟩
    | some c =>
      cases ht
      refine ⟨(sums same).trans hs.1, fun x hx => ?_⟩
      rcases Array.mem_push.mp hx with h | h
      · exact hs.2 x h
      · exact h ▸ pos c rfl
  rw [headerBands_eq] at ok
  obtain ⟨s, hr, ok⟩ := bind_ok ok
  cases ok
  refine forIn_inv (fun (s : Array BandState × BitReader × Array Contribution) =>
    bandsSum f s.1 = bandsSum f st.bands ∧ Pos s.2.2) _ ?_ _ _ _ ⟨rfl, by simp [Pos]⟩ hr
  intro k s step hs ht
  unfold bandsBody at ht
  split at ht <;> try contradiction
  rename_i b get
  obtain ⟨⟨b', c, r⟩, hb, ht⟩ := bind_ok ht
  cases ht
  refine ⟨Eq.trans ?_ hs.1, fun x hx => ?_⟩
  · unfold bandsSum total
    rw [← Array.toList_map, ← Array.toList_map]
    exact congrArg (fun (a : Array Nat) => a.toList.sum) (Tier2WF.map_set_eq _ _ _ _ (by
      intro y hy
      rw [get] at hy
      cases hy
      exact (band hb).1))
  · rcases Array.mem_append.mp hx with h | h
    · exact hs.2 x h
    · exact (band hb).2 x h

/-- Weight of the pieces a contribution reads, for a weight that only depends on the pass count. -/
private def pieceSum (cs : List Contribution) : Nat := (cs.map fun c => (c.pieces.map (·.1)).sum).sum

private theorem taken_passes {r : Reader} {ps : List (Nat × Nat)} {rs r'}
    (ok : takePieces r ps = .ok (rs, r')) : rs.map (·.1) = ps.map (·.1) := by
  induction ps generalizing r rs r' with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [takePieces] at ok
    split at ok <;> try contradiction
    obtain ⟨b, _, ok⟩ := bind_ok ok
    obtain ⟨⟨rest, t⟩, tail, ok⟩ := bind_ok ok
    cases ok
    exact congrArg (p :: ·) (ih tail)

open Tier2Equiv in
private theorem body_weight {f : Segment → Nat} (w : Weighs f (·.1)) (xs : List Contribution)
    (s t : Array BandState × Reader) (pos : ∀ c ∈ xs, ∀ p ∈ c.pieces, 1 ≤ p.1)
    (ok : forIn xs s bodyBody = .ok t) : bandsSum f t.1 ≤ bandsSum f s.1 + pieceSum xs := by
  induction xs generalizing s with
  | nil => cases ok; simp
  | cons c xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨y, hy, ok⟩ := bind_ok ok
    unfold bodyBody at hy
    obtain ⟨⟨rs, b⟩, ht, hy⟩ := bind_ok hy
    dsimp only at hy
    split at hy <;> try contradiction
    rename_i bs bsGet
    split at hy <;> try contradiction
    rename_i cb cbGet
    cases hy
    have same := taken_passes ht
    have rsPos : ∀ x ∈ rs, 1 ≤ x.1 := by
      intro x hx
      have mem := List.mem_map_of_mem (f := (·.1)) hx
      rw [same] at mem
      obtain ⟨p, hp, e⟩ := List.mem_map.mp mem
      exact e ▸ pos c (by simp) p hp
    have grow := addPieces_weight w cb c.cont rs rsPos
    rw [same] at grow
    have inner := total_set (blockSum f) cbGet grow
    have outer : bandsSum f (s.1.setIfInBounds c.band
        { bs with blocks := bs.blocks.setIfInBounds c.block (addPieces cb c.cont rs) }) ≤
        bandsSum f s.1 + (c.pieces.map (·.1)).sum :=
      total_set (fun b : BandState => total b.blocks (blockSum f)) bsGet (new := { bs with blocks := _ }) inner
    have tail := ih _ (fun c hc => pos c (by simp [hc])) ok
    simp only [pieceSum, List.map_cons, List.sum_cons] at tail ⊢
    omega

private theorem fold_passes (cs : Array Contribution) :
    cs.foldl (fun a c => c.pieces.foldl (fun n p => n + p.1) a) 0 = pieceSum cs.toList := by
  have inner : ∀ (ps : List (Nat × Nat)) (a : Nat), ps.foldl (fun a p => a + p.1) a = a + (ps.map (·.1)).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro a; rw [List.foldl_cons, ih]; simp; omega
  have outer : ∀ (cs : List Contribution) (a : Nat),
      cs.foldl (fun a c => c.pieces.foldl (fun a p => a + p.1) a) a = a + pieceSum cs := by
    intro cs
    induction cs with
    | nil => simp [pieceSum]
    | cons c cs ih => intro a; rw [List.foldl_cons, ih, inner]; simp [pieceSum]; omega
  rw [← Array.foldl_toList, outer, Nat.zero_add]

/-- One packet adds to the store at most the passes it reports. -/
theorem packet_weight {f : Segment → Nat} (w : Weighs f (·.1))
    {L : Limits} {sop eph seq layer st same hdr body st' info hdr' body'}
    (ok : decodePacket L sop eph seq layer st same hdr body = .ok (st', info, hdr', body')) :
    bandsSum f st'.bands ≤ bandsSum f st.bands + info.newPasses := by
  obtain ⟨_, _, ne, _, pre, cs, _, _, _, _, _, head, _, _, bdy, passes⟩ := decodePacket_contributions ok
  rw [Tier2Equiv.readBody_eq] at bdy
  obtain ⟨⟨bs, rd⟩, read, bdy⟩ := bind_ok bdy
  cases bdy
  have kept : bandsSum f pre.bands = bandsSum f st.bands ∧ Pos cs := by
    cases ne
    · cases head; exact ⟨rfl, by simp [Pos]⟩
    · exact header_kept f head
  have grow := body_weight w _ _ _ (fun c hc => kept.2 c (Array.mem_toList_iff.mp hc)) read
  rw [passes, fold_passes, ← kept.1]
  exact grow

/-- The store of a tile weighs at most its passes, at every step of the packet loop. -/
theorem step_weight {f : Segment → Nat} (w : Weighs f (·.1))
    {L : Limits} {c base same pb s p z} (ok : packetStep L c base same pb s p = .ok z)
    (h : statesSum f s.precs ≤ s.passes) : statesSum f z.precs ≤ z.passes := by
  simp only [packetStep] at ok
  split at ok <;> try contradiction
  rename_i st sel
  obtain ⟨⟨st', info, h', b'⟩, rd, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  unfold statesSum at h ⊢
  dsimp only
  rw [Array.setIfInBounds_setIfInBounds]
  have := total_set (fun st : PrecState => bandsSum f st.bands) sel (packet_weight w rd)
  omega

/-! ## From the packet loop's precinct array to the store -/

/-- Sum of a block price over the bands of a precinct state. -/
def stateSum (W : CodeBlock → Nat) (st : PrecState) : Nat := total st.bands fun b => total b.blocks W

/-- Sum of a price per precinct over the store that reconstruction reads. -/
def precinctSum (Q : PrecinctOut → Nat) (comps : Array (Array (Array PrecinctOut))) : Nat :=
  total comps fun row => total row fun ps => total ps Q

/-- Sum of a block price over every record of the store that reconstruction reads. -/
def storeSum (W : CodeBlock → Nat) (comps : Array (Array (Array PrecinctOut))) : Nat :=
  total comps fun row => total row fun ps => total ps fun p => total p.bands fun b => total b.blocks W

/-- The same sum at the optional store of one visited tile. -/
def tileSum (W : CodeBlock → Nat) : Option TileCodeBlocks → Nat
  | none => 0
  | some out => storeSum W out.comps

/-- Sums of two weights split. -/
theorem total_add {α : Type} (xs : Array α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  unfold total
  induction xs.toList with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- A constant factor comes out of the sum. -/
theorem total_mul {α : Type} (xs : Array α) (f : α → Nat) (c : Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  unfold total
  induction xs.toList with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- A larger block price gives a larger sum. -/
theorem storeSum_le (V W : CodeBlock → Nat) (h : ∀ cb, V cb ≤ W cb) (cs) : storeSum V cs ≤ storeSum W cs :=
  total_le _ _ _ fun _ _ => total_le _ _ _ fun _ _ => total_le _ _ _ fun _ _ =>
    total_le _ _ _ fun _ _ => total_le _ _ _ fun cb _ => h cb

/-- Sums of two block prices split. -/
theorem storeSum_add (V W : CodeBlock → Nat) (cs) :
    storeSum (fun cb => V cb + W cb) cs = storeSum V cs + storeSum W cs := by
  simp only [storeSum, total_add]

/-- A constant factor comes out of the sum over the store. -/
theorem storeSum_mul (W : CodeBlock → Nat) (c : Nat) (cs) :
    storeSum (fun cb => c * W cb) cs = c * storeSum W cs := by
  simp only [storeSum, total_mul]

private def rangeSum (w : Nat → Nat) (start n : Nat) : Nat := ((List.range n).map fun k => w (start + k)).sum

private theorem range_split (w : Nat → Nat) (m n : Nat) :
    rangeSum w 0 (m + n) = rangeSum w 0 m + rangeSum w m n := by
  unfold rangeSum
  rw [List.range_add]
  simp [List.map_append, Function.comp_def]

/-- The spans of a tile enumerate its precinct array once. -/
private theorem spans_sum {L : Limits} {g ps base spans} (w : Nat → Nat)
    (init : initPrecincts L g = .ok (ps, base, spans)) :
    total spans (fun row => total row fun sn => rangeSum w sn.1 sn.2) = rangeSum w 0 ps.size := by
  unfold initPrecincts at init
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at init
  obtain ⟨s, loop, init⟩ := bind_ok init
  cases init
  refine Tier2Equiv.forIn_inv (fun (a : Array PrecState × Array (Array Nat) × Array (Array (Nat × Nat)) × Nat) =>
    total a.2.2.1 (fun row => total row fun sn => rangeSum w sn.1 sn.2) = rangeSum w 0 a.1.size)
    _ ?_ _ _ _ rfl loop
  intro i a y inv run
  obtain ⟨z, middle, run⟩ := bind_ok run
  cases run
  have mid := Tier2Equiv.forIn_inv (fun (v : Array PrecState × Nat × Array Nat × Array (Nat × Nat)) =>
    rangeSum w 0 a.1.size + total v.2.2.2 (fun sn => rangeSum w sn.1 sn.2) = rangeSum w 0 v.1.size)
    _ ?_ _ _ _ (by simp [total]) middle
  · simp only [ForInStep.value, total_push] at inv mid ⊢
    omega
  intro r v y inv run
  obtain ⟨res, _, run⟩ := bind_ok run
  obtain ⟨_, _, run⟩ := bind_ok run
  obtain ⟨t, inner, run⟩ := bind_ok run
  cases run
  have len := Tier2WF.forIn_range'_inv (fun k (a : Array PrecState × Nat) =>
    a.1.size = v.1.size + k) _ ?_ _ 0 _ _ (by simp) inner
  · simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Nat.zero_add] at len
    simp only [ForInStep.value, total_push]
    rw [len, range_split]
    omega
  intro k a y inv run
  obtain ⟨pg, _, run⟩ := bind_ok run
  obtain ⟨_, _, run⟩ := bind_ok run
  obtain ⟨st, _, run⟩ := bind_ok run
  cases run
  exact ⟨_, rfl, by simp [inv, Nat.add_assoc]⟩

private theorem range_total {α : Type} (xs : Array α) (d : α) (f : α → Nat) :
    rangeSum (fun j => f (xs.getD j d)) 0 xs.size = total xs f := by
  unfold rangeSum total
  congr 1
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, Nat.zero_add, Array.getElem?_toList]
  by_cases h : j < xs.size
  · simp [Array.getD, h]
  · simp [h]

/-- Number of code-blocks of a precinct state. -/
private def blockCount (st : PrecState) : Nat := stateSum (fun _ => 1) st

private theorem count_shape (st : PrecState) :
    blockCount st = total (Tier2WF.pshape st) (fun b => b.2.size) := by
  unfold blockCount stateSum Tier2WF.pshape
  rw [total_map]
  unfold total Tier2WF.bshape
  simp [Function.comp_def, List.map_const', List.sum_replicate_nat]

private theorem fresh_count {L : Limits} {p r pg st} (ok : PrecState.init L p r pg = .ok st) :
    blockCount st = pg.bands.foldl (fun a b => a + b.codeBlocks.size) 0 := by
  unfold PrecState.init at ok
  obtain ⟨bs, hm, ok⟩ := bind_ok ok
  cases ok
  rw [Array.mapM_eq_mapM_toList] at hm
  cases run : List.mapM (fun pb => do
      let incl ← TagTree.create L pb.cw pb.ch
      let zbp ← TagTree.create L pb.cw pb.ch
      let bs : BandState :=
        { band := pb.band, rect := pb.rect, maxZero := bandMb p r pb.band + p.roiShift, incl, zbp,
          blocks := pb.codeBlocks.map fun g => { geom := g } }
      return bs) pg.bands.toList with
  | error e => erw [run] at hm; cases hm
  | ok l =>
    erw [run] at hm
    cases hm
    rw [← Array.foldl_toList]
    have go : ∀ (xs : List _) (l : List BandState) (a : Nat),
        List.mapM (fun (pb : PrecinctBandGeom) => (do
          let incl ← TagTree.create L pb.cw pb.ch
          let zbp ← TagTree.create L pb.cw pb.ch
          let bs : BandState :=
            { band := pb.band, rect := pb.rect, maxZero := bandMb p r pb.band + p.roiShift, incl, zbp,
              blocks := pb.codeBlocks.map fun g => { geom := g } }
          return bs : Except Error BandState)) xs = .ok l →
        xs.foldl (fun a b => a + b.codeBlocks.size) a =
          a + (l.map fun b => total b.blocks fun _ => 1).sum := by
      intro xs
      induction xs with
      | nil => intro l a h; cases h; simp
      | cons x xs ih =>
        intro l a h
        rw [List.mapM_cons] at h
        obtain ⟨b, hb, h⟩ := bind_ok h
        obtain ⟨bs, hbs, h⟩ := bind_ok h
        cases h
        obtain ⟨_, _, hb⟩ := bind_ok hb
        obtain ⟨_, _, hb⟩ := bind_ok hb
        cases hb
        rw [List.foldl_cons, ih bs _ hbs]
        simp [total, List.map_const', List.sum_replicate_nat]
        omega
    have := go _ _ 0 run
    simp only [Nat.zero_add] at this
    exact this.symm

/-- The cumulative counter of the initialization loops counts every record of the tile. -/
private theorem initial_blocks {L : Limits} {g ps base spans}
    (init : initPrecincts L g = .ok (ps, base, spans)) : total ps blockCount ≤ L.maxCodeBlocks := by
  unfold initPrecincts at init
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at init
  obtain ⟨s, loop, init⟩ := bind_ok init
  cases init
  suffices total s.1 blockCount = s.2.2.2 ∧ s.2.2.2 ≤ L.maxCodeBlocks by
    exact this.1 ▸ this.2
  refine Tier2Equiv.forIn_inv (fun (a : Array PrecState × Array (Array Nat) × Array (Array (Nat × Nat)) × Nat) =>
    total a.1 blockCount = a.2.2.2 ∧ a.2.2.2 ≤ L.maxCodeBlocks) _ ?_ _ _ _ ⟨rfl, Nat.zero_le _⟩ loop
  intro i a y inv run
  obtain ⟨z, middle, run⟩ := bind_ok run
  cases run
  refine Tier2Equiv.forIn_inv (fun (v : Array PrecState × Nat × Array Nat × Array (Nat × Nat)) =>
    total v.1 blockCount = v.2.1 ∧ v.2.1 ≤ L.maxCodeBlocks) _ ?_ _ _ _ inv middle
  intro r v y inv run
  obtain ⟨res, _, run⟩ := bind_ok run
  obtain ⟨_, _, run⟩ := bind_ok run
  obtain ⟨t, inner, run⟩ := bind_ok run
  cases run
  refine Tier2Equiv.forIn_inv (fun (v : Array PrecState × Nat) =>
    total v.1 blockCount = v.2 ∧ v.2 ≤ L.maxCodeBlocks) _ ?_ _ _ _ inv inner
  intro k a y inv run
  obtain ⟨pg, _, run⟩ := bind_ok run
  obtain ⟨_, quota, run⟩ := bind_ok run
  obtain ⟨st, hi, run⟩ := bind_ok run
  cases run
  refine ⟨?_, (Limits.check_eq_ok_iff ..).1 quota⟩
  simp only [ForInStep.value, total_push, inv.1, fresh_count hi]

/-- Passes of a record's segments. -/
def passCount (cb : CodeBlock) : Nat := blockSum (·.passes) cb

private theorem fresh_sum (f : Segment → Nat) {L : Limits} {g ps base spans}
    (init : initPrecincts L g = .ok (ps, base, spans)) : statesSum f ps = 0 := by
  have zero {α : Type} (xs : Array α) (F : α → Nat) (h : ∀ x ∈ xs, F x = 0) : total xs F = 0 := by
    have := total_le xs F (fun _ => 0) fun x hx => Nat.le_of_eq (h x hx)
    simpa [total, List.map_const', List.sum_replicate_nat] using this
  apply zero ps; intro p hp
  apply zero p.bands; intro b hb
  apply zero b.blocks; intro cb hc
  have empty := congrArg CodeBlock.segments ((Tier2Equiv.initPrecincts_fresh init p (Array.mem_toList_iff.mpr hp) b (Array.mem_toList_iff.mpr hb)).2.2.2.2 cb (Array.mem_toList_iff.mpr hc))
  simp only at empty
  simp [blockSum, empty, total]

/-- The store of a completed tile, summed precinct by precinct. `V` prices a precinct of the packet
loop and `Q` the translated one. -/
private theorem store_from_states {L : Limits} {g ps base spans} (V : PrecState → Nat)
    (Q : PrecinctOut → Nat)
    (parts : List (Nat × Nat × Nat)) (s : LoopState)
    (init : initPrecincts L g = .ok (ps, base, spans)) (sz : s.precs.size = ps.size)
    (le : ∀ (st : PrecState) k, Q (st.out parts k) ≤ V st) :
    precinctSum Q (spans.map fun si => si.map fun (start, n) =>
      (Array.range n).map fun k => (s.precs.getD (start + k) default).out parts k) ≤
      total s.precs V := by
  rw [← range_total s.precs default, sz, ← spans_sum _ init]
  unfold precinctSum
  rw [total_map]
  refine total_le _ _ _ fun row _ => ?_
  simp only [Function.comp_def, total_map]
  refine total_le _ _ _ fun sn _ => ?_
  refine Nat.le_trans (total_le _ _ _ fun k _ => le _ _) ?_
  unfold rangeSum total
  rw [Array.toList_range]
  exact Nat.le_refl _

/-- **What one tile leaves for reconstruction**, when its packet loop finished or stopped. Summed over the whole store: the precincts are
at most `maxPrecincts`; the
records are at most `maxCodeBlocks`; their passes and their segments are at most the passes of
the tile's packets; and each range is split into at most one part per tile-part. -/
theorem tile_census_of {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {hs : Option HeaderStream} {pb : Nat} {out : TileCodeBlocks}
    (cap : tp.tile.parts.size ≤ L.maxTilePartsPerTile) (kept : PartialStore L h data tp hs pb out) :
    precinctSum (fun _ => 1) out.comps ≤ L.maxPrecincts ∧
    storeSum (fun _ => 1) out.comps ≤ L.maxCodeBlocks ∧
    storeSum passCount out.comps ≤ out.passes ∧
    storeSum (·.segments.size) out.comps ≤ out.passes ∧
    storeSum rangeCount out.comps ≤ out.passes * L.maxTilePartsPerTile := by
  obtain ⟨g, c, ps, base, spans, buf, parts, s, reached, _, eq, comps⟩ := kept
  have init := reached.init
  have len := ((HeaderWork.tileData_copy_charge data tp.tile).2.2 buf parts reached.input).2
  have inv := reached.invariant (fun s : LoopState =>
      s.precs.map Tier2WF.pshape = ps.map Tier2WF.pshape ∧
      statesSum (·.passes) s.precs ≤ s.passes ∧ statesSum (fun _ => 1) s.precs ≤ s.passes ∧
      statesSum (·.ranges.size) s.precs ≤ s.passes) (by
    intro a p b hyp step
    exact ⟨(Tier2WF.fastStep_pres (L := L) (sop := c.sop) (eph := c.eph) (base := base) (pb := pb) step).trans hyp.1,
      step_weight weighs_passes step hyp.2.1, step_weight weighs_one step hyp.2.2.1,
      step_weight weighs_ranges step hyp.2.2.2⟩)
    ⟨rfl, Nat.le_of_eq (fresh_sum _ init), Nat.le_of_eq (fresh_sum _ init), Nat.le_of_eq (fresh_sum _ init)⟩
  rw [eq]
  obtain ⟨shape, passes, segs, ranges⟩ := inv
  have sz : s.precs.size = ps.size := by simpa using congrArg Array.size shape
  have blocks : total s.precs (stateSum fun _ => 1) ≤ L.maxCodeBlocks := by
    have e : total s.precs blockCount = total ps blockCount := by
      have (xs : Array PrecState) : total xs blockCount =
          total (xs.map Tier2WF.pshape) (fun p => total p fun b => b.2.size) := by
        rw [total_map]
        exact congrArg _ (funext count_shape)
      rw [this, this, shape]
    exact e ▸ initial_blocks init
  have lift (V W : CodeBlock → Nat)
      (each : ∀ cb : CodeBlock, W { cb with segments := cb.segments.map fun s =>
        { s with ranges := s.ranges.foldl (fun acc r => translate r parts acc) #[] } } ≤ V cb) :=
    comps ▸ store_from_states (stateSum V) (fun p => total p.bands fun b => total b.blocks W) parts s init sz (by
      intro st k
      unfold PrecState.out stateSum
      simp only [total_map, Function.comp_def]
      exact total_le _ _ _ fun _ _ => total_le _ _ _ fun cb _ => each cb)
  have precincts : total s.precs (fun _ => 1) ≤ L.maxPrecincts := by
    simpa [total, List.map_const', List.sum_replicate_nat, sz] using (HeaderWork.initPrecincts_storage init).1
  refine ⟨Nat.le_trans (comps ▸ store_from_states (fun _ => 1) (fun _ => 1) parts s init sz
      fun _ _ => Nat.le_refl _) precincts,
    Nat.le_trans (lift (fun _ => 1) (fun _ => 1) fun _ => Nat.le_refl _) blocks,
    Nat.le_trans (lift passCount passCount fun cb => ?_) passes,
    Nat.le_trans (lift (blockSum fun _ => 1) (·.segments.size) fun cb => ?_) segs,
    Nat.le_trans (lift (fun cb => tp.tile.parts.size * rangeCount cb) rangeCount fun cb => ?_) ?_⟩
  · simp [passCount, blockSum, total_map, Function.comp_def]
  · simp [blockSum, total, List.map_const', List.sum_replicate_nat]
  · change blockSum (·.ranges.size) _ ≤ tp.tile.parts.size * blockSum (·.ranges.size) cb
    unfold blockSum
    rw [total_map, ← total_mul]
    refine total_le _ _ _ fun sg _ => ?_
    have fold (xs : List ByteRange) (a : Array ByteRange) :
        (xs.foldl (fun acc r => translate r parts acc) a).size ≤ a.size + parts.length * xs.length := by
      induction xs generalizing a with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨eq, count, growth⟩ := translate_visits x parts a
        rw [eq, count] at growth
        have rest := ih (translate x parts a)
        simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
        omega
    have := fold sg.ranges.toList #[]
    rw [len] at this
    simpa using this
  · have e : total s.precs (stateSum fun cb => tp.tile.parts.size * rangeCount cb) =
        tp.tile.parts.size * statesSum (·.ranges.size) s.precs := by
      unfold stateSum statesSum bandsSum
      simp only [total_mul]
      rfl
    rw [e, Nat.mul_comm s.passes]
    exact Nat.mul_le_mul cap ranges

/-- **What one tile leaves for reconstruction.** Summed over the whole store: the precincts are
at most `maxPrecincts`; the
records are at most `maxCodeBlocks`; their passes and their segments are at most the passes of
the tile's packets; and each range is split into at most one part per tile-part. -/
theorem tile_census {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    {hs : Option HeaderStream} {pb : Nat} {out : TileCodeBlocks}
    (parsed : Header.parse L data = .ok h) (member : tp ∈ h.tiles)
    (ok : decodeWithStream L h data tp hs pb = .ok out) :
    precinctSum (fun _ => 1) out.comps ≤ L.maxPrecincts ∧
    storeSum (fun _ => 1) out.comps ≤ L.maxCodeBlocks ∧
    storeSum passCount out.comps ≤ out.passes ∧
    storeSum (·.segments.size) out.comps ≤ out.passes ∧
    storeSum rangeCount out.comps ≤ out.passes * L.maxTilePartsPerTile :=
  have facts : HeaderFacts L data h := .of_parse parsed
  tile_census_of (facts.storage tp member).1 (.of_decoded facts ok)

end JPEG2000.Spec.Resources.Compiled.Census
