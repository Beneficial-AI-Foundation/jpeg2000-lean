import Spec.HeaderWF

/-!
# The tile-component-resolution count of a header
(Plan.md §3 rule 3, §4 S3; T.800 A.6.1, A.6.2 (`COD`, `COC`), A.6 (precedence), B.3, B.5)

Task 9.13. `Header.checkResolutions` bounds `Σ_t Σ_c (NL_{t,c} + 1)` over the tile grid by
`Limits.maxCodeBlocks` before the tiles' parameters are merged, from their `COD` and `COC`
segments alone.

* `tileResolutions_eq`: for a tile that merges, the count read from the segments is the number of
  resolutions of the merged coding. (A tile whose `COC` segments are refused counts 0.)
* `parse_resolutions`: a parsed header has at most `maxCodeBlocks` tile-component-resolutions,
  summed over the whole grid with the coding every later stage uses (`HeaderWF.codingOf`).
* `checkResolutions_error`: a refusal carries the exact total.
* `declaredResolutions_le`: a bound on the reported value from the sizes alone.
-/

namespace JPEG2000.Spec.HeaderResolutions

open JPEG2000 JPEG2000.Marker JPEG2000.TilePart JPEG2000.Header
open JPEG2000.Spec.HeaderWF (codingOf)

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem foldl_sum {α : Type} (f : α → Nat) (xs : List α) (a : Nat) :
    xs.foldl (fun a x => a + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) (cap : Nat)
    (h : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- `Coding.resolutions` as a list sum. -/
theorem resolutions_eq (c : Coding) :
    c.resolutions = (c.comps.toList.map fun p => p.levels + 1).sum := by
  rw [Coding.resolutions, ← Array.foldl_toList, foldl_sum, Nat.zero_add]

/-! ## Maps that can fail -/

private theorem mapM_toList {α β : Type} {f : α → Except Error β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : xs.toList.mapM f = .ok ys.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hm : List.mapM f xs.toList with
  | error e => rw [hm] at h; cases h
  | ok l => rw [hm] at h; cases h; rfl

private theorem mapM_sum {α β : Type} {f : α → Except Error β} (w : α → Nat) (v : β → Nat)
    {xs : List α} (hf : ∀ a ∈ xs, ∀ b, f a = .ok b → w a = v b) {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length ∧ (xs.map w).sum = (ys.map v).sum := by
  induction xs generalizing ys with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨zs, hz, h⟩ := bind_ok h
    cases h
    obtain ⟨l, s⟩ := ih (fun a ha => hf a (by simp [ha])) hz
    simp only [List.map_cons, List.sum_cons, List.length_cons, l, s, hf x (by simp) y hy, and_self]

private theorem mapM_get {α β : Type} {f : α → Except Error β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (a : α) (hi : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ f a = .ok b := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨zs, hz, h⟩ := bind_ok h
    cases h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢; subst hi; exact ⟨y, rfl, hy⟩
    | succ i => simpa using ih hz i (by simpa using hi)

/-! ## One tile -/

private theorem mkComp_levels {pos : Nat} {s : CodingStyle} {q : QCD} {roi : Nat} {p : CompParams}
    (h : mkComp pos s q roi = .ok p) : p.levels = s.levels.toNat := by
  unfold mkComp at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h; rfl

/-- The table of component overrides does not depend on the offset reported by a refusal. -/
private theorem overrides_pos {α : Type} {pos : Nat} {what : String} {n : Nat}
    {items : Array (UInt16 × α)} {out : Array (Option α)}
    (h : overrides pos what n items = .ok out) (pos' : Nat) (what' : String) :
    overrides pos' what' n items = .ok out := by
  unfold overrides at h ⊢
  rw [← Array.foldlM_toList] at h ⊢
  generalize Array.replicate n none = a at h ⊢
  generalize items.toList = xs at h ⊢
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨c, v⟩ := x
    dsimp only at hb ⊢
    split at hb <;> cases hb
    exact ih _ h

private theorem overrides_coc {pos n : Nat} {cs qs rs} {ov : Overrides}
    (h : mkOverrides pos n cs qs rs = .ok ov) :
    overrides pos "COC" n (cs.map fun c => (c.component, c.style)) = .ok ov.coc := by
  unfold mkOverrides at h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h; exact hc

/-- The default coding has the levels that the main header gives to each component. -/
private theorem default_levels {mh : MainHeader} {ov : Overrides} {d : Coding}
    (hov : mkOverrides mh.endPos mh.siz.csiz mh.coc mh.qcc mh.rgn = .ok ov)
    (hd : mainCoding mh = .ok d) {c : Nat} (hc : c < mh.siz.csiz) :
    (d.comps.getD c default).levels = ((ov.coc.getD c none).getD mh.cod.style).levels.toNat := by
  unfold mainCoding at hd
  obtain ⟨ov', h', hd⟩ := bind_ok hd
  cases h'.symm.trans hov
  obtain ⟨xs, hx, hd⟩ := bind_ok hd
  obtain ⟨_, _, hd⟩ := bind_ok hd
  obtain ⟨_, _, hd⟩ := bind_ok hd
  cases hd
  obtain ⟨p, hp, mk⟩ := mapM_get (mapM_toList hx) c c (by simp [hc])
  rw [Array.getElem?_toList] at hp
  rw [Array.getD_eq_getD_getElem?, hp]
  exact mkComp_levels mk

/-- **The count read from a tile's segments is the merged count** (task 9.13): `tileResolutions`
on the tile-part headers equals `Coding.resolutions` of the coding that `tileCoding` returns. The
equality needs the merge to succeed; a tile with refused `COC` segments counts 0. -/
theorem tileResolutions_eq {mh : MainHeader} {ov : Overrides} {d c : Coding} {t : Tile}
    (hov : mkOverrides mh.endPos mh.siz.csiz mh.coc mh.qcc mh.rgn = .ok ov)
    (hd : mainCoding mh = .ok d) (h : tileCoding mh ov d t = .ok c) :
    tileResolutions mh.siz.csiz d d.resolutions t = c.resolutions := by
  have main {i : Nat} (hi : i < mh.siz.csiz) := default_levels hov hd hi
  have size : d.comps.size = mh.siz.csiz := by
    unfold mainCoding at hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    obtain ⟨xs, hx, hd⟩ := bind_ok hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    cases hd
    simpa using (mapM_sum (fun _ => 0) (fun _ => 0) (fun _ _ _ _ => rfl) (mapM_toList hx)).1
  unfold tileCoding at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_ok h
  unfold tileResolutions
  dsimp only
  generalize tileSegs t = ts at h ⊢
  split at h
  · rename_i none'
    obtain ⟨_, e, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases e; cases h
    rw [ite_eq_left ⟨none'.1, none'.2.2.1⟩]
    rfl
  · obtain ⟨tov, ho, h⟩ := bind_ok h
    obtain ⟨comps, hm, h⟩ := bind_ok h
    obtain ⟨_, e, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases e; cases h
    have coc := overrides_pos (overrides_coc ho) 0 "COC"
    -- the component sum, whichever way the levels are looked up
    have total : ((List.range mh.siz.csiz).map
        fun i => declaredLevels d ts.cod tov.coc i + 1).sum =
        (comps.toList.map fun p => p.levels + 1).sum := by
      have hl := mapM_toList hm
      rw [Array.toList_range] at hl
      refine (mapM_sum _ _ (fun i hi p hp => ?_) hl).2
      rw [mkComp_levels hp]
      unfold declaredLevels
      cases tov.coc.getD i none with
      | some s => rfl
      | none =>
        cases ts.cod with
        | some s => rfl
        | none => exact congrArg (· + 1) (main (List.mem_range.1 hi))
    refine Eq.trans ?_ (resolutions_eq _).symm
    change _ = (comps.toList.map fun p => p.levels + 1).sum
    split
    · rename_i none'
      obtain ⟨nocod, nococ⟩ := none'
      rw [← total, resolutions_eq]
      have empty : tov.coc = Array.replicate mh.siz.csiz none := by
        rw [Array.isEmpty_iff.1 nococ] at coc
        simp only [overrides, Array.map_empty, ← Array.foldlM_toList] at coc
        exact (Except.ok.inj coc).symm
      have cod : ts.cod = none := Option.isNone_iff_eq_none.1 nocod
      have list : d.comps.toList =
          (List.range mh.siz.csiz).map fun i => d.comps.getD i default := by
        apply List.ext_getElem
        · simp [size]
        · intro i h1 h2
          simp [Array.getD_eq_getD_getElem?, show i < d.comps.size by simpa using h1]
      rw [list, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
      simp [declaredLevels, cod, empty, Array.getD_eq_getD_getElem?, List.mem_range.1 hi]
    · rw [coc]
      dsimp only
      rw [foldl_sum, Nat.zero_add, total]

/-! ## The whole grid -/

/-- The tiles that `assembleTiles` adds have increasing indices in the range it walks. -/
private theorem assembled_indices {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)}
    {f i pk : Nat} {a z : Array Tile} (below : ∀ t ∈ a.toList, t.index < i)
    (nodup : (a.toList.map Tile.index).Nodup) (h : assembleTiles L corr parts f i pk a = .ok z) :
    (∀ t ∈ z.toList, t.index < i + f) ∧ (z.toList.map Tile.index).Nodup := by
  induction f generalizing i pk a with
  | zero => cases h; exact ⟨below, nodup⟩
  | succ f ih =>
    have up : ∀ t ∈ a.toList, t.index < i + 1 := fun t ht => Nat.lt_succ_of_lt (below t ht)
    simp only [assembleTiles] at h
    rw [show i + (f + 1) = i + 1 + f by omega]
    split at h
    · exact ih up nodup h
    split at h <;> try contradiction
    rename_i t ht
    split at h <;> try contradiction
    have index : t.index = i := by
      unfold assembleTile at ht
      dsimp only at ht
      split at ht <;> split at ht <;> try contradiction
      all_goals repeat' obtain ⟨_, _, ht⟩ := bind_ok ht
      all_goals cases ht; rfl
    refine ih ?_ ?_ h
    · intro v hv
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact up v hv
      · omega
    · rw [Array.toList_push, List.map_append, List.nodup_append]
      refine ⟨nodup, by simp, ?_⟩
      intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      have := below v hv
      omega

/-- The present tiles have distinct indices inside the grid, so there are at most `numTiles`. -/
theorem parseTileParts_indices {L : Limits} {mh : MainHeader} {r : Bytes.Reader} {ts : Array Tile}
    (h : parseTileParts L mh r = .ok ts) :
    (∀ t ∈ ts.toList, t.index < numTiles mh.siz) ∧ (ts.toList.map Tile.index).Nodup ∧
      ts.size ≤ numTiles mh.siz := by
  unfold parseTileParts at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨range, nodup⟩ := assembled_indices (by simp) (by simp) h
  rw [Nat.zero_add] at range
  refine ⟨range, nodup, ?_⟩
  have sub : ts.toList.map Tile.index ⊆ List.range (numTiles mh.siz) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (range t ht)
  simpa using nodup.length_le_of_subset sub

/-- Changing one term of a sum over distinct indices. -/
private theorem sum_update (xs : List Nat) (nodup : xs.Nodup) (k v : Nat) (mem : k ∈ xs)
    (g : Nat → Nat) :
    (xs.map fun t => if k = t then v else g t).sum + g k = (xs.map g).sum + v := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · have same : (xs.map fun t => if k = t then v else g t) = xs.map g :=
        by
        refine List.map_congr_left fun t ht => ?_
        have : k ≠ t := fun e => fresh (by rw [e]; exact ht)
        simp only [this, ↓reduceIte]
      rw [same]
      simp only [↓reduceIte]
      omega
    · have ne : k ≠ x := fun e => fresh (e ▸ mem)
      have := ih nodup mem
      simp only [ne, ↓reduceIte]
      omega

/-- Summing over the grid is summing over the present tiles and the default for the others. -/
private theorem grid_sum (n base : Nat) (w : TileParams → Nat) (ts : List TileParams)
    (range : ∀ t ∈ ts, t.index < n) (nodup : (ts.map TileParams.index).Nodup) :
    ((List.range n).map fun t => ((ts.find? (·.index == t)).map w).getD base).sum +
      ts.length * base = n * base + (ts.map w).sum := by
  induction ts with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x ts ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    have ih := ih (fun t ht => range t (by simp [ht])) nodup.2
    have absent : ts.find? (·.index == x.index) = none := by
      rw [List.find?_eq_none]
      intro y hy e
      exact nodup.1 (List.mem_map.2 ⟨y, hy, by simpa using e⟩)
    have step := sum_update (List.range n) List.nodup_range x.index (w x)
      (List.mem_range.2 (range x (by simp)))
      (fun t => ((ts.find? (·.index == t)).map w).getD base)
    have head : (fun t => (((x :: ts).find? (·.index == t)).map w).getD base) =
        fun t => if x.index = t then w x else ((ts.find? (·.index == t)).map w).getD base := by
      funext t
      by_cases e : x.index = t <;> simp [e]
    simp only [absent, Option.map_none, Option.getD_none] at step
    rw [head]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Tile-component-resolutions of a header, `Σ_t Σ_c (NL_{t,c} + 1)` over the whole tile grid with
the coding that the packet, tier-1 and reconstruction stages use for tile `t`. -/
def gridResolutions (h : Header) : Nat :=
  ((List.range (numTiles h.siz)).map fun t => (codingOf h t).resolutions).sum

/-- **The bound on per-resolution work** (S3, task 9.13): a parsed header has at most
`maxCodeBlocks` tile-component-resolutions, empty ones included. -/
theorem parse_resolutions {L : Limits} {data : ByteArray} {h : Header}
    (ok : Header.parse L data = .ok h) : gridResolutions h ≤ L.maxCodeBlocks := by
  unfold Header.parse at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  unfold parseCodestreamIn at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨mh, _⟩, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨d, hd, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok ok
  obtain ⟨ts, hts, ok⟩ := bind_ok ok
  obtain ⟨_, check, ok⟩ := bind_ok ok
  obtain ⟨ov, hov, ok⟩ := bind_ok ok
  obtain ⟨tps, hm, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  have bound : declaredResolutions mh.siz d ts ≤ L.maxCodeBlocks :=
    (Limits.check_eq_ok_iff ..).1 check
  obtain ⟨range, nodup, count⟩ := parseTileParts_indices hts
  have hl := mapM_toList hm
  have fields : ∀ t ∈ ts.toList, ∀ tp : TileParams, (do
      let coding ← tileCoding mh ov d t
      let rect := tileRect mh.siz t.index
      let tp : TileParams := { index := t.index, rect, coding, tile := t,
                               compRects := mh.siz.components.map (compRect rect) }
      return tp) = Except.ok tp → t.index = tp.index ∧
      tileResolutions mh.siz.csiz d d.resolutions t = tp.coding.resolutions := by
    intro t _ tp made
    obtain ⟨c, hc, made⟩ := bind_ok made
    cases made
    exact ⟨rfl, tileResolutions_eq hov hd hc⟩
  obtain ⟨len, sum⟩ := mapM_sum _ (fun tp : TileParams => tp.coding.resolutions)
    (fun t ht tp made => (fields t ht tp made).2) hl
  have indices : tps.toList.map TileParams.index = ts.toList.map Tile.index := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hi : ts.toList[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hi
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some t =>
      obtain ⟨tp, hp, made⟩ := mapM_get hl i t hi
      rw [hp]
      exact congrArg some (fields t (List.mem_of_getElem? hi) tp made).1.symm
  have grid := grid_sum (numTiles mh.siz) d.resolutions (fun tp => tp.coding.resolutions) tps.toList
    (by
      intro tp mem
      have := List.mem_map_of_mem (f := TileParams.index) mem
      rw [indices] at this
      obtain ⟨t, ht, e⟩ := List.mem_map.1 this
      exact e ▸ range t ht)
    (indices ▸ nodup)
  unfold declaredResolutions at bound
  dsimp only at bound
  rw [← Array.foldl_toList, foldl_sum, sum] at bound
  have same (h : Header) (hdef : h.defaults = d) (htiles : h.tiles = tps) (t : Nat) :
      (codingOf h t).resolutions = ((tps.toList.find? (·.index == t)).map
        fun tp => tp.coding.resolutions).getD d.resolutions := by
    simp only [codingOf, hdef, htiles, Array.find?_toList]
    cases tps.find? (·.index == t) <;> rfl
  rw [len, Array.length_toList] at grid
  rw [Nat.sub_mul] at bound
  have := Nat.mul_le_mul_right d.resolutions count
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum
    (List.map_congr_left fun t _ => same _ rfl rfl t))) ?_
  change (List.map _ (List.range (numTiles mh.siz))).sum ≤ _
  omega

/-- The guard refuses exactly the excess, with the exact total. -/
theorem checkResolutions_error {L : Limits} {s : SIZ} {d : Coding} {ts : Array Tile} {e : Error}
    (h : checkResolutions L s d ts = .error e) :
    L.maxCodeBlocks < declaredResolutions s d ts ∧ e = .limitExceeded (.atOffset .marker 2)
      .codeBlocks (declaredResolutions s d ts) L.maxCodeBlocks := by
  unfold checkResolutions Limits.check Limits.checkLe at h
  split at h
  · cases h
  · rename_i over
    cases h
    exact ⟨Nat.lt_of_not_le over, rfl⟩

/-! ## Size of the reported value -/

/-- The count is at most 256 per tile-component: the level fields are bytes. -/
theorem declaredResolutions_le {mh : MainHeader} {d : Coding} {ts : Array Tile}
    (hd : mainCoding mh = .ok d) (count : ts.size ≤ numTiles mh.siz) :
    declaredResolutions mh.siz d ts ≤ numTiles mh.siz * (mh.siz.csiz * 256) := by
  have comps : d.comps.size = mh.siz.csiz ∧ ∀ p ∈ d.comps, p.levels + 1 ≤ 256 := by
    unfold mainCoding at hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    obtain ⟨xs, hx, hd⟩ := bind_ok hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    obtain ⟨_, _, hd⟩ := bind_ok hd
    cases hd
    refine ⟨by simpa using (mapM_sum (fun _ => 0) (fun _ => 0) (fun _ _ _ _ => rfl)
      (mapM_toList hx)).1, HeaderWF.arrayMapM_mem (fun p => p.levels + 1 ≤ 256) _ _ ?_ xs hx⟩
    intro _ _ p hp
    rw [mkComp_levels hp]
    exact UInt8.toNat_lt _
  have base : d.resolutions ≤ mh.siz.csiz * 256 := by
    rw [resolutions_eq, ← comps.1, ← Array.length_toList]
    exact sum_le _ _ _ fun p hp => comps.2 p (by simpa using hp)
  have each (t : Tile) : tileResolutions mh.siz.csiz d d.resolutions t ≤ mh.siz.csiz * 256 := by
    unfold tileResolutions
    dsimp only
    split
    · exact base
    split
    · exact Nat.zero_le _
    · rw [foldl_sum, Nat.zero_add]
      refine Nat.le_trans (sum_le _ _ 256 fun i _ => ?_) (by simp)
      unfold declaredLevels
      split
      · exact UInt8.toNat_lt _
      · exact UInt8.toNat_lt _
      · rw [Array.getD_eq_getD_getElem?]
        cases hi : d.comps[i]? with
        | none => decide
        | some p => exact comps.2 p (Array.mem_of_getElem? hi)
  unfold declaredResolutions
  dsimp only
  rw [← Array.foldl_toList, foldl_sum]
  have a := Nat.mul_le_mul_left (numTiles mh.siz - ts.size) base
  have b := sum_le ts.toList (tileResolutions mh.siz.csiz d d.resolutions) _ fun t _ => each t
  rw [Array.length_toList] at b
  have c : (numTiles mh.siz - ts.size) * (mh.siz.csiz * 256) + ts.size * (mh.siz.csiz * 256) =
      numTiles mh.siz * (mh.siz.csiz * 256) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel count]
  omega

end JPEG2000.Spec.HeaderResolutions
