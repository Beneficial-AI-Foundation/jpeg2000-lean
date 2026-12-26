import JPEG2000.Progression

/-!
# Precinct index of a tile: progression work and iteration without empty scans
(Plan.md §3 rule 3, §8.7, §5.2 "Tier-2"; T.800 B.6, B.9, B.12.1.1–B.12.1.5, B.12.2, A.6.6)

Task 9.8. `Progression.iterationWork` and `Progression.forPackets` are the reference
definitions. Read literally they scan every component and resolution of every progression
volume, and `Volume.re` rescans all components for `Nmax` each time. A codestream of 100 KB can
declare 16384 components, 4096 `POC` entries and 65535 layers, and its tile-components can be
empty (sub-sampling larger than the tile), so those scans are not paid for by packets:
`Limits.maxPackets` does not bound them.

The compiled decoder evaluates every precinct count of the tile once (`Index.build`, one `Row`
per resolution). A row keeps the components that have precincts at that resolution, and prefix
sums over all components. Then

* the work of a volume is one subtraction per resolution (`Index.count`), and
* the iteration visits only non-empty resolutions and components (`Index.active`);
* a volume that emits no packet is dropped from the list of earlier volumes (B.12.2), which
  therefore never outgrows the packets emitted; and
* the position-driven orders sort only precincts that still have a packet to emit.

`iterationWork_eq_idx` and `forPackets_eq_idx` prove both equal to the reference, for every
layout, order, `POC` list and callback, including the first error of the callback. The equality
needs no well-formedness hypothesis.

Tiles with a long `POC` list use `ProgressionPlan` instead (task 9.21).
-/

namespace JPEG2000.Progression

open JPEG2000 JPEG2000.Header JPEG2000.Marker JPEG2000.Tier2.Geometry

/-- The precinct counts of one resolution over the components `0 … n − 1`. -/
structure Row where
  /-- The components with precincts, ascending, each with its count. -/
  entries : Array (Nat × Nat)
  /-- `pos[i]`: number of entries with component `< i` (`n + 1` values). -/
  pos : Array Nat
  /-- `sums[i]`: number of precincts of the components `< i` (`n + 1` values). -/
  sums : Array Nat
  /-- Number of precincts of all components so far. -/
  total : Nat
  deriving Inhabited

/-- Adds component `i` with `f i` precincts. -/
def Row.step (f : Nat → Nat) (w : Row) (i : Nat) : Row :=
  match w with
  | ⟨entries, pos, sums, total⟩ =>
    let k := f i
    let entries := if k = 0 then entries else entries.push (i, k)
    let used := entries.size
    let total := total + k
    ⟨entries, pos.push used, sums.push total, total⟩

/-- The row of the counts `f 0 … f (n − 1)`. -/
def Row.build (f : Nat → Nat) (n : Nat) : Row :=
  (List.range n).foldl (Row.step f) ⟨#[], #[0], #[0], 0⟩

/-- The entries of the components `s ≤ i < e`. -/
def Row.slice (w : Row) (s e : Nat) : Array (Nat × Nat) :=
  if s < e then w.entries.extract (w.pos.getD s 0) (w.pos.getD e 0) else #[]

/-- The number of precincts of the components `s ≤ i < e`. -/
def Row.count (w : Row) (s e : Nat) : Nat :=
  if s < e then w.sums.getD e 0 - w.sums.getD s 0 else 0

/-- The precinct counts of a tile: one row per resolution `0 … Nmax`. -/
abbrev Index := Array Row

namespace Index

/-- Evaluates every precinct count of the tile once (and `Layout.maxLevels` once). -/
def build (g : Layout) : Index :=
  (Array.range (g.maxLevels + 1)).map fun r => Row.build (fun i => g.numPrecincts i r) g.numComps

/-- The number of precincts of a volume. -/
def count (T : Index) (g : Layout) (v : Volume) : Nat :=
  let e := v.ce g
  (List.range' v.resStart (min v.resEnd T.size - v.resStart)).foldl
    (fun a r => a + (T.getD r default).count v.compStart e) 0

/-- `iterationWork` of a list of volumes. -/
def work (T : Index) (g : Layout) (vs : List Volume) : Nat :=
  (vs.zipIdx.map fun (v, j) => (j + 1) * v.le g * T.count g v).foldl (· + ·) 0

/-- The non-empty resolutions of a volume, ascending, each with its non-empty components. -/
def active (T : Index) (g : Layout) (v : Volume) : List (Nat × Array (Nat × Nat)) :=
  let e := v.ce g
  (List.range' v.resStart (min v.resEnd T.size - v.resStart)).filterMap fun r =>
    let row := (T.getD r default).slice v.compStart e
    if row.isEmpty then none else some (r, row)

end Index

/-- `iterationWork` with every precinct count evaluated once per tile. -/
def iterationWorkIdx (g : Layout) (order : Progression) (poc : Array PocEntry) : Nat :=
  (Index.build g).work g (volumes g order poc)

section
variable {m : Type → Type} [Monad m] {β : Type}

/-- The packets of layer `l` and resolution `r` over the components of `row`. -/
@[specialize] def forRow (l r : Nat) (row : Array (Nat × Nat)) (f : β → PacketId → m β) (b : β) :
    m β :=
  row.foldlM (fun b e => forRange 0 e.2 (fun b k => f b ⟨l, r, e.1, k⟩) b) b

/-- The precincts of the active resolutions of a volume. -/
def activeRefs (act : List (Nat × Array (Nat × Nat))) : List PrecRef :=
  act.flatMap fun a => a.2.toList.flatMap fun e => (List.range e.2).map fun k => ⟨e.1, a.1, k⟩

/-- `sortedPrecincts` from the active resolutions, for the precincts selected by `keep`. -/
def sortedActive (g : Layout) (o : Progression) (act : List (Nat × Array (Nat × Nat)))
    (keep : PrecRef → Bool) : List PrecRef :=
  ((((activeRefs act).filter keep).map fun e => (posKey g o e, e)).mergeSort
    (fun a b => decide (a.1 ≤ b.1))).map (·.2)

/-- `forVolume` over the active resolutions of the volume; `le` is its clamped layer end.
`skip` tells which packets the callback ignores. The position-driven orders leave out a precinct
whose last layer is skipped before they sort: volumes start at layer 0, so all its layers are. -/
@[specialize] def forActive (g : Layout) (o : Progression) (le : Nat)
    (act : List (Nat × Array (Nat × Nat))) (skip : PacketId → Bool) (f : β → PacketId → m β)
    (b : β) : m β :=
  match o with
  | .lrcp => forRange 0 le (fun b l => act.foldlM (fun b a => forRow l a.1 a.2 f b) b) b
  | .rlcp => act.foldlM (fun b a => forRange 0 le (fun b l => forRow l a.1 a.2 f b) b) b
  | _ => (sortedActive g o act fun e => !skip (e.packet (le - 1))).foldlM
      (fun b e => forRange 0 le (fun b l => f b (e.packet l)) b) b

/-- `forVolumes` with an index. The fold state carries whether the volume has emitted a packet;
a volume that emits none is not kept as an earlier volume, since every packet it contains is
in one that is kept. So there are never more earlier volumes than packets emitted. -/
@[specialize] def forVolumesIdx (T : Index) (g : Layout) (prev : Array Volume) :
    List Volume → (β → PacketId → m β) → β → m β
  | [], _, b => pure b
  | v :: vs, f, b =>
    let act := T.active g v
    if act.isEmpty then forVolumesIdx T g prev vs f b
    else do
      let skip := fun p => prev.any (·.contains p)
      let s ← forActive g v.order (v.le g) act skip
        (fun (s : β × Bool) p => if skip p then pure s else do let b ← f s.1 p; pure (b, true))
        (b, false)
      forVolumesIdx T g (if s.2 then prev.push v else prev) vs f s.1

end

/-! ## The index is the precinct table -/

/-- The components `s ≤ i < s + n` with precincts, with their counts. -/
def segment (f : Nat → Nat) (s n : Nat) : List (Nat × Nat) :=
  (List.range' s n).filterMap fun i => if f i = 0 then none else some (i, f i)

private theorem segment_append (f : Nat → Nat) (s a b : Nat) :
    segment f s (a + b) = segment f s a ++ segment f (s + a) b := by
  simp only [segment, ← List.filterMap_append, List.range'_append_1]

private theorem segment_sum (f : Nat → Nat) (s n : Nat) :
    ((segment f s n).map Prod.snd).sum = ((List.range' s n).map f).sum := by
  unfold segment
  induction List.range' s n with
  | nil => rfl
  | cons x xs ih => by_cases h : f x = 0 <;> simp [h, ih]

private theorem build_spec (f : Nat → Nat) (n : Nat) :
    (Row.build f n).entries.toList = segment f 0 n ∧
    (Row.build f n).pos.toList = (List.range (n + 1)).map (fun i => (segment f 0 i).length) ∧
    (Row.build f n).sums.toList =
      (List.range (n + 1)).map (fun i => ((segment f 0 i).map Prod.snd).sum) ∧
    (Row.build f n).total = ((segment f 0 n).map Prod.snd).sum := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have hb : Row.build f (n + 1) = Row.step f (Row.build f n) n := by
      simp only [Row.build, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb]
    obtain ⟨he, hp, hs, ht⟩ := ih
    have seg : segment f 0 (n + 1) = segment f 0 n ++ (if f n = 0 then [] else [(n, f n)]) := by
      rw [segment_append, Nat.zero_add]
      by_cases h : f n = 0 <;> simp [segment, h]
    generalize Row.build f n = w at he hp hs ht
    obtain ⟨es, ps, ss, tot⟩ := w
    simp only at he hp hs ht
    have hl : es.size = (segment f 0 n).length := by rw [← he, Array.length_toList]
    rw [List.range_succ (n := n + 1), List.map_append, List.map_append, ← hp, ← hs]
    simp only [Row.step, List.map_cons, List.map_nil, seg]
    by_cases h : f n = 0 <;> simp [h, he, hl, ht]

private theorem slice_build (f : Nat → Nat) {n s e : Nat} (he : e ≤ n) :
    ((Row.build f n).slice s e).toList = segment f s (e - s) := by
  unfold Row.slice
  obtain ⟨h1, h2, -, -⟩ := build_spec f n
  by_cases h : s < e
  · have at' (i : Nat) (hi : i ≤ n) : (Row.build f n).pos.getD i 0 = (segment f 0 i).length := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h2]
      simp [List.getElem?_range (show i < n + 1 by omega)]
    rw [ite_eq_left h, at' s (by omega), at' e he, Array.toList_extract, h1]
    have a := segment_append f 0 s (e - s)
    have b := segment_append f 0 e (n - e)
    simp only [Nat.zero_add, show s + (e - s) = e by omega, show e + (n - e) = n by omega] at a b
    rw [b, a]
    simp [List.extract_eq_take_drop]
  · rw [ite_eq_right h, show e - s = 0 by omega]; rfl

private theorem count_build (f : Nat → Nat) {n s e : Nat} (he : e ≤ n) :
    (Row.build f n).count s e = ((List.range' s (e - s)).map f).sum := by
  unfold Row.count
  obtain ⟨-, -, h3, -⟩ := build_spec f n
  by_cases h : s < e
  · have at' (i : Nat) (hi : i ≤ n) :
        (Row.build f n).sums.getD i 0 = ((segment f 0 i).map Prod.snd).sum := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h3]
      simp [List.getElem?_range (show i < n + 1 by omega)]
    rw [ite_eq_left h, at' s (by omega), at' e he, ← segment_sum]
    have a := segment_append f 0 s (e - s)
    simp only [Nat.zero_add, show s + (e - s) = e by omega] at a
    rw [a, List.map_append, List.sum_append]
    omega
  · rw [ite_eq_right h, show e - s = 0 by omega]; rfl

private theorem size_build (g : Layout) : (Index.build g).size = g.maxLevels + 1 := by
  simp [Index.build]

private theorem row_build (g : Layout) {r : Nat} (h : r < g.maxLevels + 1) :
    (Index.build g).getD r default = Row.build (fun i => g.numPrecincts i r) g.numComps := by
  simp [Index.build, Array.getD_eq_getD_getElem?, h]

/-! ## The packet budget -/

/-- A fold that adds is a sum. -/
theorem foldl_sum {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun n x => n + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sum_add {α : Type} (xs : List α) (f h : α → Nat) :
    (xs.map fun x => f x + h x).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Two sums can be exchanged. -/
theorem sum_swap {α γ : Type} (xs : List α) (ys : List γ) (f : α → γ → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, sum_add, ih]

private theorem count_eq (g : Layout) (v : Volume) :
    (Index.build g).count g v =
      (List.range' v.compStart (v.ce g - v.compStart)).foldl (fun a i =>
        (List.range' v.resStart (v.re g - v.resStart)).foldl
          (fun a r => a + g.numPrecincts i r) a) 0 := by
  simp only [Index.count, foldl_sum, size_build, Nat.zero_add]
  rw [sum_swap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hr' := List.mem_range'_1.1 hr
  rw [row_build g (by omega), count_build _ (show v.ce g ≤ g.numComps from Nat.min_le_right _ _)]

/-- **The indexed packet budget is `iterationWork`** (task 9.8), as a number: the packet check
gives the same verdict and reports the same value. -/
@[csimp] theorem iterationWork_eq_idx : @iterationWork = @iterationWorkIdx := by
  funext g order poc
  simp only [iterationWork, iterationWorkIdx, Index.work, count_eq]

/-! ## The iteration -/

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}

omit [LawfulMonad m] in
/-- `forRange` folds over a range. -/
theorem forRange_foldlM (s n : Nat) (f : β → Nat → m β) (b : β) :
    forRange s n f b = (List.range' s n).foldlM f b := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih => simp only [forRange, List.range'_succ, List.foldlM_cons, ih]

private theorem forRange_pure (s n : Nat) (b : β) :
    forRange s n (fun b _ => (pure b : m β)) b = pure b := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [forRange, pure_bind, ih]

/-- Elements on which a fold does nothing can be dropped. -/
private theorem foldlM_skip {α γ : Type} (h : α → Option γ) (F : β → α → m β) (G : β → γ → m β)
    (xs : List α) (none' : ∀ x ∈ xs, h x = none → ∀ b, F b x = pure b)
    (some' : ∀ x ∈ xs, ∀ y, h x = some y → ∀ b, F b x = G b y) (b : β) :
    xs.foldlM F b = (xs.filterMap h).foldlM G b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have ih := ih (fun y hy => none' y (by simp [hy])) (fun y hy => some' y (by simp [hy]))
    cases hx : h x with
    | none =>
      rw [List.filterMap_cons_none hx, List.foldlM_cons, none' x (by simp) hx, pure_bind, ih]
    | some y =>
      rw [List.filterMap_cons_some hx, List.foldlM_cons, List.foldlM_cons, some' x (by simp) y hx]
      exact congrArg _ (funext ih)

/-- One resolution of one layer: the row visits the packets of all components. -/
private theorem forRow_eq (g : Layout) {l r s e : Nat} (hr : r < g.maxLevels + 1)
    (he : e ≤ g.numComps) (f : β → PacketId → m β) (b : β) :
    forRange s (e - s) (fun b i =>
        forRange 0 (g.numPrecincts i r) (fun b k => f b ⟨l, r, i, k⟩) b) b =
      forRow l r (((Index.build g).getD r default).slice s e) f b := by
  rw [forRow, ← Array.foldlM_toList, row_build g hr, slice_build _ he, forRange_foldlM, segment]
  apply foldlM_skip
  · intro i _ h b
    have : g.numPrecincts i r = 0 := by
      by_cases z : g.numPrecincts i r = 0
      · exact z
      · simp [z] at h
    rw [this]; rfl
  · intro i _ y h b
    by_cases z : g.numPrecincts i r = 0
    · simp [z] at h
    · simp only [z, ↓reduceIte, Option.some.injEq] at h
      subst h; rfl

/-- The resolutions of a volume, with the empty ones dropped. -/
private theorem active_eq (g : Layout) (v : Volume)
    (F : β → Nat → m β) (G : β → Nat × Array (Nat × Nat) → m β)
    (same : ∀ r, r < g.maxLevels + 1 → ∀ b,
      F b r = G b (r, ((Index.build g).getD r default).slice v.compStart (v.ce g)))
    (empty : ∀ r b, G b (r, #[]) = pure b) (b : β) :
    forRange v.resStart (v.re g - v.resStart) F b = ((Index.build g).active g v).foldlM G b := by
  rw [forRange_foldlM, Index.active, size_build]
  apply foldlM_skip
  · intro r hr h b
    have hr' := List.mem_range'_1.1 hr
    unfold Volume.re at hr'
    rw [same r (by omega)]
    dsimp only at h
    split at h
    · rename_i z; rw [Array.isEmpty_iff.1 z, empty]
    · cases h
  · intro r hr y h b
    have hr' := List.mem_range'_1.1 hr
    unfold Volume.re at hr'
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact same r (by omega) b

omit [LawfulMonad m] in
private theorem forRow_empty (l r : Nat) (f : β → PacketId → m β) (b : β) :
    forRow l r #[] f b = pure b := by simp [forRow]

/-! ### Position-driven orders -/

private theorem mem_segment {f : Nat → Nat} {s n : Nat} {e : Nat × Nat} :
    e ∈ segment f s n ↔ (s ≤ e.1 ∧ e.1 < s + n) ∧ f e.1 ≠ 0 ∧ e.2 = f e.1 := by
  obtain ⟨i, k⟩ := e
  simp only [segment, List.mem_filterMap, List.mem_range'_1]
  constructor
  · rintro ⟨x, hx, h⟩
    by_cases z : f x = 0
    · simp [z] at h
    · simp only [z, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, z, rfl⟩
  · rintro ⟨hx, z, h⟩
    exact ⟨i, hx, by simp [show f i ≠ 0 from z, show k = f i from h]⟩

private theorem mem_active {g : Layout} {v : Volume} {r : Nat} {row : Array (Nat × Nat)} :
    (r, row) ∈ (Index.build g).active g v ↔ (v.resStart ≤ r ∧ r < v.re g) ∧ row ≠ #[] ∧
      row.toList = segment (fun i => g.numPrecincts i r) v.compStart (v.ce g - v.compStart) := by
  have key {r} (h : r < g.maxLevels + 1) :
      (((Index.build g).getD r default).slice v.compStart (v.ce g)).toList =
        segment (fun i => g.numPrecincts i r) v.compStart (v.ce g - v.compStart) := by
    rw [row_build g h, slice_build _ (show v.ce g ≤ g.numComps from Nat.min_le_right _ _)]
  simp only [Index.active, List.mem_filterMap, List.mem_range'_1, size_build, Volume.re]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · cases h
    · rename_i z
      cases h
      exact ⟨by omega, fun e => z (by rw [e]; rfl), key (by omega)⟩
  · rintro ⟨hx, ne, h⟩
    refine ⟨r, by omega, ?_⟩
    have : ((Index.build g).getD r default).slice v.compStart (v.ce g) = row :=
      Array.toList_inj.1 ((key (by omega)).trans h.symm)
    rw [this, ite_eq_right (fun h => ne (Array.isEmpty_iff.1 h))]

private theorem mem_refs {g : Layout} {v : Volume} {e : PrecRef} :
    e ∈ precRefs g v ↔ (v.compStart ≤ e.comp ∧ e.comp < v.ce g) ∧
      (v.resStart ≤ e.res ∧ e.res < v.re g) ∧ e.prec < g.numPrecincts e.comp e.res := by
  obtain ⟨i, r, k⟩ := e
  simp only [precRefs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1,
    PrecRef.mk.injEq]
  constructor
  · rintro ⟨i', hi, r', hr, k', hk, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, hk⟩
  · rintro ⟨hi, hr, hk⟩
    exact ⟨i, by omega, r, by omega, k, hk, rfl, rfl, rfl⟩

private theorem mem_activeRefs {g : Layout} {v : Volume} {e : PrecRef} :
    e ∈ activeRefs ((Index.build g).active g v) ↔ e ∈ precRefs g v := by
  rw [mem_refs]
  obtain ⟨i, r, k⟩ := e
  simp only [activeRefs, List.mem_flatMap, List.mem_map, List.mem_range, PrecRef.mk.injEq]
  constructor
  · rintro ⟨⟨r', row⟩, ha, ⟨i', n⟩, hn, k', hk, rfl, rfl, rfl⟩
    obtain ⟨hr, -, hrow⟩ := mem_active.1 ha
    rw [hrow, mem_segment] at hn
    simp only at hn hk ⊢
    exact ⟨by omega, hr, by omega⟩
  · rintro ⟨hi, hr, hk⟩
    have hm : (i, g.numPrecincts i r) ∈
        segment (fun i => g.numPrecincts i r) v.compStart (v.ce g - v.compStart) :=
      mem_segment.2 ⟨by simp only; omega, by simp only; omega, rfl⟩
    refine ⟨(r, (segment (fun i => g.numPrecincts i r) v.compStart
      (v.ce g - v.compStart)).toArray), mem_active.2 ⟨hr, ?_, by simp⟩, _, by simpa using hm,
      k, hk, rfl, rfl, rfl⟩
    intro h
    rw [List.toArray_eq_iff.1 h] at hm
    cases hm

private theorem nodup_flat {α γ : Type} {xs : List α} {f : α → List γ} (hx : xs.Nodup)
    (hf : ∀ x ∈ xs, (f x).Nodup) (tag : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z, z ∈ f x → z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨hf, List.Pairwise.imp_of_mem ?_ hx⟩
  intro a b ha hb ne x hxa y hyb e
  subst e
  exact ne (tag a ha b hb x hxa hyb)

private theorem nodup_refs (g : Layout) (v : Volume) : (precRefs g v).Nodup := by
  refine nodup_flat List.nodup_range' (fun i _ => nodup_flat List.nodup_range' (fun r _ => ?_) ?_) ?_
  · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range
  · intro r _ r' _ z hz hz'
    simp only [List.mem_map] at hz hz'
    obtain ⟨_, _, rfl⟩ := hz
    obtain ⟨_, _, h⟩ := hz'
    cases h; rfl
  · intro i _ i' _ z hz hz'
    simp only [List.mem_flatMap, List.mem_map] at hz hz'
    obtain ⟨_, _, _, _, rfl⟩ := hz
    obtain ⟨_, _, _, _, h⟩ := hz'
    cases h; rfl

private theorem nodup_filterMap {α γ : Type} {xs : List α} {h : α → Option γ} (hx : xs.Nodup)
    (inj : ∀ a b c, h a = some c → h b = some c → a = b) : (xs.filterMap h).Nodup := by
  rw [List.Nodup, List.pairwise_filterMap]
  refine List.Pairwise.imp ?_ hx
  intro a b ne c hc d hd e
  subst e
  exact ne (inj a b c hc hd)

private theorem nodup_activeRefs (g : Layout) (v : Volume) :
    (activeRefs ((Index.build g).active g v)).Nodup := by
  have na : ((Index.build g).active g v).Nodup := by
    refine nodup_filterMap List.nodup_range' fun a b c ha hb => ?_
    simp only at ha hb
    split at ha <;> cases ha
    split at hb <;> cases hb
    rfl
  refine nodup_flat na (fun a ha => nodup_flat ?_ (fun e _ => ?_) ?_) ?_
  · obtain ⟨-, -, h⟩ := mem_active.1 (show (a.1, a.2) ∈ _ from ha)
    rw [h]
    refine nodup_filterMap List.nodup_range' fun a b c ha hb => ?_
    simp only at ha hb
    split at ha <;> cases ha
    split at hb <;> cases hb
    rfl
  · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range
  · intro e he e' he' z hz hz'
    obtain ⟨-, -, h⟩ := mem_active.1 (show (a.1, a.2) ∈ _ from ha)
    rw [h, mem_segment] at he he'
    simp only [List.mem_map] at hz hz'
    obtain ⟨_, _, rfl⟩ := hz
    obtain ⟨_, _, h⟩ := hz'
    injection h with h1 _ _
    exact Prod.ext h1.symm (by rw [he.2.2, he'.2.2, h1])
  · intro a ha a' ha' z hz hz'
    obtain ⟨-, -, h⟩ := mem_active.1 (show (a.1, a.2) ∈ _ from ha)
    obtain ⟨-, -, h'⟩ := mem_active.1 (show (a'.1, a'.2) ∈ _ from ha')
    simp only [List.mem_flatMap, List.mem_map] at hz hz'
    obtain ⟨_, _, _, _, rfl⟩ := hz
    obtain ⟨_, _, _, _, e⟩ := hz'
    injection e with _ e _
    exact Prod.ext e.symm (Array.toList_inj.1 (by rw [h, h', e]))

/-- The active resolutions list every precinct of the volume exactly once. -/
theorem activeRefs_perm (g : Layout) (v : Volume) :
    (activeRefs ((Index.build g).active g v)).Perm (precRefs g v) :=
  (List.perm_ext_iff_of_nodup (nodup_activeRefs g v) (nodup_refs g v)).2 fun _ => mem_activeRefs

/-- An active resolution has a component, and each of its components has a precinct. -/
theorem active_nonempty {g : Layout} {v : Volume} {a : Nat × Array (Nat × Nat)}
    (h : a ∈ (Index.build g).active g v) : a.2 ≠ #[] ∧ ∀ e ∈ a.2.toList, 1 ≤ e.2 := by
  obtain ⟨-, ne, row⟩ := mem_active.1 (show (a.1, a.2) ∈ _ from h)
  refine ⟨ne, fun e he => ?_⟩
  rw [row, mem_segment] at he
  omega

/-- The order key of a precinct determines it. -/
theorem posKey_inj {g : Layout} {o : Progression} {a b : PrecRef}
    (h : posKey g o a = posKey g o b) : a = b := by
  obtain ⟨i, r, k⟩ := a
  obtain ⟨i', r', k'⟩ := b
  cases o <;> simp only [posKey, List.cons.injEq] at h <;> simp only [PrecRef.mk.injEq] <;>
    exact ⟨by omega, by omega, by omega⟩

private theorem sorted_eq (g : Layout) (v : Volume) (keep : PrecRef → Bool) :
    sortedActive g v.order ((Index.build g).active g v) keep =
      (sortedPrecincts g v).filter keep := by
  have perm := activeRefs_perm g v
  unfold sortedPrecincts sortedActive
  rw [List.filter_map]
  refine congrArg (List.map Prod.snd) ?_
  let le := fun a b : List Nat × PrecRef => decide (a.1 ≤ b.1)
  let tag := fun e : PrecRef => (posKey g v.order e, e)
  have sorted (xs : List PrecRef) : ((xs.map tag).mergeSort le).Pairwise (fun a b => le a b) :=
    List.pairwise_mergeSort
      (fun a b c h h' => by simp only [le, decide_eq_true_eq] at *; exact List.le_trans h h')
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _) _
  refine List.Perm.eq_of_pairwise ?_ (sorted _) ((sorted _).filter _) ?_
  · intro a b ha hb h h'
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 ha)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 (List.mem_filter.1 hb).1)
    simp only [le, decide_eq_true_eq] at h h'
    rw [posKey_inj (List.le_antisymm h h')]
  · refine (List.mergeSort_perm _ _).trans (((perm.filter keep).map tag).trans ?_)
    have := ((List.mergeSort_perm ((precRefs g v).map tag) le).filter (keep ∘ Prod.snd)).symm
    rwa [List.filter_map] at this

omit [LawfulMonad m] in
private theorem foldlM_ext {α : Type} (F G : β → α → m β) (xs : List α)
    (h : ∀ x ∈ xs, ∀ b, F b x = G b x) (b : β) : xs.foldlM F b = xs.foldlM G b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons, h x (by simp)]
    exact congrArg _ (funext (ih fun y hy => h y (by simp [hy])))

private theorem foldlM_filter {α : Type} (keep : α → Bool) (F : β → α → m β) (xs : List α)
    (h : ∀ x, keep x = false → ∀ b, F b x = pure b) (b : β) :
    (xs.filter keep).foldlM F b = xs.foldlM F b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases k : keep x with
    | true =>
      rw [List.filter_cons_of_pos k, List.foldlM_cons, List.foldlM_cons]
      exact congrArg _ (funext ih)
    | false =>
      rw [List.filter_cons_of_neg (by simp [k]), List.foldlM_cons, h x k, pure_bind, ih]

/-- One volume: the active resolutions give the packets of the volume in its order. The callback
must do nothing on the packets of `skip`, and a layer below a skipped one must be skipped. -/
theorem forVolume_eq_active (g : Layout) (v : Volume) (skip : PacketId → Bool)
    (f : β → PacketId → m β) (nop : ∀ p, skip p = true → ∀ b, f b p = pure b)
    (down : ∀ (e : PrecRef) (l l' : Nat), l' ≤ l → skip (e.packet l) = true →
      skip (e.packet l') = true) (b : β) :
    forVolume g v f b = forActive g v.order (v.le g) ((Index.build g).active g v) skip f b := by
  have hc : v.ce g ≤ g.numComps := Nat.min_le_right _ _
  unfold forVolume forActive
  have sorted := sorted_eq g v
  cases o : v.order with
  | lrcp =>
    simp only [forLRCP]
    refine congrArg (fun F => forRange 0 (v.le g) F b) (funext fun b => funext fun l => ?_)
    exact active_eq g v _ (fun b a => forRow l a.1 a.2 f b)
      (fun r hr b => forRow_eq g hr hc f b) (fun r b => forRow_empty l r f b) b
  | rlcp =>
    simp only [forRLCP]
    refine active_eq g v _ (fun b a => forRange 0 (v.le g) (fun b l => forRow l a.1 a.2 f b) b)
      (fun r hr b => ?_) (fun r b => ?_) b
    · exact congrArg (fun F => forRange 0 (v.le g) F b)
        (funext fun b => funext fun l => forRow_eq g hr hc f b)
    · simp only [forRow_empty, forRange_pure]
  | rpcl | pcrl | cprl =>
    rw [o] at sorted
    simp only [forPosition, sorted]
    symm
    refine foldlM_filter _ _ _ (fun e he b => ?_) b
    have all (l : Nat) (hl : l < v.le g) (b : β) : f b (e.packet l) = pure b :=
      nop _ (down e (v.le g - 1) l (by omega) (by simpa using he)) b
    rw [forRange_foldlM, foldlM_ext _ (fun b _ => pure b) _ (fun l hl b =>
      all l (by have := List.mem_range'_1.1 hl; omega) b), ← forRange_foldlM, forRange_pure]

/-! ### Earlier volumes -/

/-- A fold over a flattened list is a nested fold. -/
theorem foldlM_flat {α γ : Type} (F : β → γ → m β) (h : α → List γ) (xs : List α) (b : β) :
    (xs.flatMap h).foldlM F b = xs.foldlM (fun b x => (h x).foldlM F b) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, ih]

/-- The packets of a volume in its order (proofs only). -/
def packetList (g : Layout) (v : Volume) : List PacketId :=
  match v.order with
  | .lrcp => (List.range' 0 (v.le g)).flatMap fun l =>
      (List.range' v.resStart (v.re g - v.resStart)).flatMap fun r =>
        (List.range' v.compStart (v.ce g - v.compStart)).flatMap fun i =>
          (List.range' 0 (g.numPrecincts i r)).map fun k => ⟨l, r, i, k⟩
  | .rlcp => (List.range' v.resStart (v.re g - v.resStart)).flatMap fun r =>
      (List.range' 0 (v.le g)).flatMap fun l =>
        (List.range' v.compStart (v.ce g - v.compStart)).flatMap fun i =>
          (List.range' 0 (g.numPrecincts i r)).map fun k => ⟨l, r, i, k⟩
  | _ => (sortedPrecincts g v).flatMap fun e => (List.range' 0 (v.le g)).map e.packet

/-- `forVolume` folds over `packetList`. -/
theorem forVolume_list (g : Layout) (v : Volume) (f : β → PacketId → m β) (b : β) :
    forVolume g v f b = (packetList g v).foldlM f b := by
  unfold forVolume packetList
  cases v.order <;>
    simp only [forLRCP, forRLCP, forPosition, forRange_foldlM, foldlM_flat, List.foldlM_map]

private theorem mem_sorted {g : Layout} {v : Volume} {e : PrecRef} :
    e ∈ sortedPrecincts g v ↔ e ∈ precRefs g v := by
  simp only [sortedPrecincts, List.mem_map, List.mem_mergeSort]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hx
  · intro h; exact ⟨_, ⟨e, h, rfl⟩, rfl⟩

/-- The packets of the tile (as `Layout.InPacketSet`, in terms of `numPrecincts`). -/
private def Real (g : Layout) (p : PacketId) : Prop :=
  p.layer < g.layers ∧ p.comp < g.numComps ∧ p.res < g.maxLevels + 1 ∧
    p.prec < g.numPrecincts p.comp p.res

private theorem mem_packetList {g : Layout} {v : Volume} {p : PacketId} :
    p ∈ packetList g v ↔ Real g p ∧ v.contains p = true := by
  have target : (p.layer < v.le g ∧ (v.compStart ≤ p.comp ∧ p.comp < v.ce g) ∧
      (v.resStart ≤ p.res ∧ p.res < v.re g) ∧ p.prec < g.numPrecincts p.comp p.res) ↔
      Real g p ∧ v.contains p = true := by
    simp only [Real, Volume.contains, Volume.InVolume, decide_eq_true_eq, Volume.le, Volume.re,
      Volume.ce]
    omega
  rw [← target]
  obtain ⟨l, r, i, k⟩ := p
  unfold packetList
  cases v.order with
  | lrcp | rlcp =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1, PacketId.mk.injEq]
    constructor
    · rintro ⟨_, h1, _, h2, _, h3, _, h4, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      first
      | exact ⟨l, by omega, r, by omega, i, by omega, k, by omega, rfl, rfl, rfl, rfl⟩
      | exact ⟨r, by omega, l, by omega, i, by omega, k, by omega, rfl, rfl, rfl, rfl⟩
  | rpcl | pcrl | cprl =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1, mem_sorted, mem_refs,
      PrecRef.packet, PacketId.mk.injEq]
    constructor
    · rintro ⟨⟨i', r', k'⟩, h1, _, h2, rfl, rfl, rfl, rfl⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨i, r, k⟩, h2, l, by omega, rfl, rfl, rfl, rfl⟩

/-- Running a fold with a flag that records whether an element was not skipped. -/
private theorem foldlM_flag {α : Type} (skip : α → Bool) (f : β → α → m β) (xs : List α) (b : β)
    (fl : Bool) :
    xs.foldlM (fun (s : β × Bool) x =>
        if skip x then pure s else do let b ← f s.1 x; pure (b, true)) (b, fl) =
      (do let b ← xs.foldlM (fun b x => if skip x then pure b else f b x) b
          pure (b, fl || xs.any fun x => !skip x)) := by
  induction xs generalizing b fl with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.any_cons]
    cases h : skip x with
    | true => simp only [↓reduceIte, pure_bind, ih, Bool.not_true, Bool.false_or]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ih, Bool.not_false,
        Bool.true_or, Bool.or_true]

/-- Dropping the volumes that emit nothing changes no decision about a packet of the tile. -/
private theorem forVolumes_eq_idx (g : Layout) (f : β → PacketId → m β) (vs prev : List Volume)
    (kept : Array Volume)
    (same : ∀ p, Real g p → prev.any (·.contains p) = kept.any (·.contains p)) (b : β) :
    forVolumes g prev vs f b = forVolumesIdx (Index.build g) g kept vs f b := by
  induction vs generalizing prev kept b with
  | nil => rfl
  | cons v vs ih =>
    have run (b : β) : forVolume g v (fun b p => if prev.any (·.contains p) then pure b else f b p) b =
        (packetList g v).foldlM (fun b p => if kept.any (·.contains p) then pure b else f b p) b := by
      rw [forVolume_list]
      refine foldlM_ext _ _ _ (fun p hp b => ?_) b
      rw [same p (mem_packetList.1 hp).1]
    -- a volume all of whose packets are covered can be dropped
    have covered (h : ∀ p ∈ packetList g v, kept.any (·.contains p) = true) :
        ∀ p, Real g p → (prev ++ [v]).any (·.contains p) = kept.any (·.contains p) := by
      intro p hp
      rw [List.any_append, same p hp]
      cases c : v.contains p with
      | false => simp [c]
      | true => simp [h p (mem_packetList.2 ⟨hp, c⟩)]
    simp only [forVolumes, forVolumesIdx]
    split
    · rename_i e
      have none' : packetList g v = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro p hp
        have hp' := mem_packetList.1 hp
        have := (mem_activeRefs (g := g) (v := v) (e := ⟨p.comp, p.res, p.prec⟩)).2 (mem_refs.2 (by
          obtain ⟨⟨a1, a2, a3, a4⟩, c⟩ := hp'
          simp only [Volume.contains, Volume.InVolume, decide_eq_true_eq] at c
          simp only [Volume.re, Volume.ce]
          exact ⟨by omega, by omega, a4⟩))
        rw [List.isEmpty_iff.1 e] at this
        cases this
      rw [run, none']
      simp only [List.foldlM_nil, pure_bind]
      exact ih _ _ (covered (by simp [none'])) b
    · rw [run, ← forVolume_eq_active g v (fun p => kept.any (·.contains p)) _
        (fun p hp s => by simp only [hp, ↓reduceIte]) ?_, forVolume_list, foldlM_flag]
      rotate_left
      · intro e l l' hl h
        obtain ⟨i, hi, h⟩ := Array.any_eq_true.1 h
        refine Array.any_eq_true.2 ⟨i, hi, ?_⟩
        have h := of_decide_eq_true h
        exact decide_eq_true ⟨Nat.lt_of_le_of_lt hl h.1, h.2⟩
      simp only [Bool.false_or, bind_assoc, pure_bind]
      refine congrArg _ (funext fun b => ?_)
      split
      · refine ih _ _ (fun p hp => ?_) b
        rw [List.any_append, same p hp, Array.any_push]
        simp
      · rename_i e
        refine ih _ _ (covered fun p hp => ?_) b
        cases c : kept.any (·.contains p) with
        | true => rfl
        | false => exact absurd (List.any_eq_true.2 ⟨p, hp, by simp [c]⟩) e

/-- **The indexed iteration is `forPackets`** (task 9.8), for every layout, order, `POC` list
and callback of a lawful monad. In `Except Error` this includes the first error. -/
theorem forPackets_eq_idx (g : Layout) (order : Progression) (poc : Array PocEntry)
    (f : β → PacketId → m β) (b : β) :
    forPackets g order poc f b =
      forVolumesIdx (Index.build g) g #[] (volumes g order poc) f b :=
  forVolumes_eq_idx g f _ [] #[] (fun _ _ => by simp) b

end

end JPEG2000.Progression
