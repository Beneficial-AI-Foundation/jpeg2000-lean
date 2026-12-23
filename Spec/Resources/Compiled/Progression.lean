import Spec.Resources.PacketSortWork
import Spec.Resources.PacketSchedule

/-!
# Work of the compiled packet progression (Plan.md §3 rule 3, §4 S3, §8.7; T.800 B.12, A.6.6)

`PacketLocalWork.preflight` and `progressionSetup` meter the reference iterator, which rescans all
components in every progression volume. The compiled decoder builds `Progression.Index` once per
tile and runs `Index.work` and `forVolumesIdx` on it (task 9.8). The meters here repeat those
loops with a counter.

One unit is a loop step, a list or array cell written, an evaluated precinct count, a key
comparison or a test of a packet against an earlier volume. Arithmetic on one packet, precinct or
resolution is part of its step. Unlike `progressionSetup`, `volumesMeter` includes the visit of
every packet position and its membership tests. The work inside the callback is not included.

* `indexMeter_work`, `index_storage`: the index costs one pass over the pairs (resolution,
  component) of the tile.
* `budgetMeter_work`: the packet budget adds two units per resolution of a volume.
* `traversal_work`: the iteration adds four units per resolution of a volume, and everything else
  is paid for by `iterationWork`, the quantity checked against `Limits.maxPackets`.
-/

namespace JPEG2000.Spec.Resources.Compiled.PacketIndex

open JPEG2000 JPEG2000.Progression
open JPEG2000.Spec.Resources.PacketTraversal (inspectPrevious inspectPrevious_any active_scan)

private theorem fold_count {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun n x => n + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Pointwise bounds add up. -/
theorem sum_mono {α : Type} (xs : List α) (f h : α → Nat) (le : ∀ x ∈ xs, f x ≤ h x) :
    (xs.map f).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := le x (by simp)
    have ht := ih fun y hy => le y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The sum of a constant. -/
theorem sum_const {α : Type} (xs : List α) (n : Nat) : (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_add {α : Type} (xs : List α) (f h : α → Nat) :
    (xs.map fun x => f x + h x).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_mul {α : Type} (xs : List α) (f : α → Nat) (n : Nat) :
    (xs.map fun x => n * f x).sum = n * (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem mem_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-! ## Building the index -/

/-- The fold of `Row.build`. A component costs its range cell, one precinct count and the cells
pushed: `pos`, `sums` and, when it has precincts, an entry. -/
def rowSteps (f : Nat → Nat) : List Nat → Row → Row × Nat
  | [], w => (w, 0)
  | i :: is, w =>
    let q := rowSteps f is (Row.step f w i)
    (q.1, 4 + (if f i = 0 then 0 else 1) + q.2)

/-- `Row.build` with its steps; the two initial zeros of `pos` and `sums` cost a unit each. -/
def rowMeter (f : Nat → Nat) (n : Nat) : Row × Nat :=
  let q := rowSteps f (List.range n) ⟨#[], #[0], #[0], 0⟩
  (q.1, 2 + q.2)

/-- `Index.build` with its steps: one evaluation of `maxLevels` (list, map and fold over the
components), and per resolution a range cell, a step, the row record and the row. -/
def indexMeter (g : Layout) : Index × Nat :=
  let rows := (Array.range (g.maxLevels + 1)).map fun r =>
    rowMeter (fun i => g.numPrecincts i r) g.numComps
  (rows.map (·.1), 3 * g.numComps + (rows.toList.map fun q => 3 + q.2).sum)

private theorem rowSteps_work (f : Nat → Nat) (is : List Nat) (w : Row) :
    (rowSteps f is w).1 = is.foldl (Row.step f) w ∧ (rowSteps f is w).2 ≤ 5 * is.length := by
  induction is generalizing w with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons i is ih =>
    obtain ⟨e, b⟩ := ih (Row.step f w i)
    refine ⟨e, ?_⟩
    simp only [rowSteps, List.length_cons]
    split <;> omega

/-- **The index build** returns `Index.build` and costs one pass over the components, plus five
units per pair (resolution, component), empty pairs included. -/
theorem indexMeter_work (g : Layout) :
    (indexMeter g).1 = Index.build g ∧
      (indexMeter g).2 ≤ 3 * g.numComps + (g.maxLevels + 1) * (5 + 5 * g.numComps) := by
  constructor
  · simp only [indexMeter, Index.build, Array.map_map]
    refine congrArg (fun F => Array.map F _) (funext fun r => ?_)
    exact (rowSteps_work _ _ _).1
  · simp only [indexMeter, Array.toList_map, List.map_map]
    refine Nat.add_le_add_left (Nat.le_trans (sum_mono _ _ (fun _ => 5 + 5 * g.numComps) ?_) ?_) _
    · intro r _
      have := (rowSteps_work (fun i => g.numPrecincts i r) (List.range g.numComps)
        ⟨#[], #[0], #[0], 0⟩).2
      rw [List.length_range] at this
      simp only [Function.comp_apply, rowMeter]
      omega
    · rw [sum_const]; simp

/-- Array slots and record fields of an index: a row has four fields, an entry is a pair behind a
pointer (three slots). -/
def indexSlots (T : Index) : Nat :=
  (T.toList.map fun w => 4 + 3 * w.entries.size + w.pos.size + w.sums.size).sum

private theorem row_sizes (f : Nat → Nat) (is : List Nat) (w : Row) :
    let z := is.foldl (Row.step f) w
    z.pos.size = w.pos.size + is.length ∧ z.sums.size = w.sums.size + is.length ∧
      z.entries.size ≤ w.entries.size + is.length ∧
      z.entries.size ≤ w.entries.size + (is.map f).sum := by
  induction is generalizing w with
  | nil => simp
  | cons i is ih =>
    obtain ⟨a, b, c, d⟩ := ih (Row.step f w i)
    have p : (Row.step f w i).pos.size = w.pos.size + 1 := by simp [Row.step]
    have s : (Row.step f w i).sums.size = w.sums.size + 1 := by simp [Row.step]
    have e : (Row.step f w i).entries.size ≤ w.entries.size + 1 ∧
        (Row.step f w i).entries.size ≤ w.entries.size + f i := by
      simp only [Row.step]
      split
      · omega
      · rw [Array.size_push]; omega
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **Storage of the index**: `pos` and `sums` have `Csiz + 1` slots per resolution, and only
components with precincts have an entry, so entries never outnumber the precincts either. -/
theorem index_storage (g : Layout) :
    (Index.build g).size = g.maxLevels + 1 ∧
    (∀ r, r < g.maxLevels + 1 → ((Index.build g).getD r default).entries.size ≤
      ((List.range g.numComps).map fun i => g.numPrecincts i r).sum) ∧
    indexSlots (Index.build g) ≤ (g.maxLevels + 1) * (6 + 5 * g.numComps) := by
  have row (r : Nat) := row_sizes (fun i => g.numPrecincts i r) (List.range g.numComps)
    ⟨#[], #[0], #[0], 0⟩
  refine ⟨by simp [Index.build], fun r hr => ?_, ?_⟩
  · have := (row r).2.2.2
    simpa [Index.build, Row.build, Array.getD_eq_getD_getElem?, hr] using this
  · simp only [indexSlots, Index.build, Array.toList_map, List.map_map]
    refine Nat.le_trans (sum_mono _ _ (fun _ => 6 + 5 * g.numComps) ?_) ?_
    · intro r _
      obtain ⟨a, b, c, -⟩ := row r
      simp only [List.length_range, List.size_toArray, List.length_nil, List.length_cons] at a b c
      simp only [Function.comp_apply, Row.build]
      omega
    · rw [sum_const]; simp

/-! ## The packet budget -/

/-- The fold of `Index.count`: a range cell and a step per resolution. -/
def countMeter (T : Index) (s e : Nat) : List Nat → Nat → Nat × Nat
  | [], a => (a, 0)
  | r :: rs, a =>
    let q := countMeter T s e rs (a + (T.getD r default).count s e)
    (q.1, 2 + q.2)

private theorem countMeter_eq (T : Index) (s e : Nat) (rs : List Nat) (a : Nat) :
    countMeter T s e rs a =
      (rs.foldl (fun a r => a + (T.getD r default).count s e) a, 2 * rs.length) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => simp only [countMeter, ih, List.foldl_cons, List.length_cons]; congr 1; omega

/-- `iterationWorkIdx` with its steps: the volume list (`maxLevels` again for the default volume),
the index, and per volume its numbering, product, sum and `Index.count`. -/
def budgetMeter (g : Layout) (o : Marker.Progression) (poc : Array Marker.PocEntry) : Nat × Nat :=
  let T := indexMeter g
  let counts := (volumes g o poc).zipIdx.map fun (v, j) =>
    let q := countMeter T.1 v.compStart (v.ce g)
      (List.range' v.resStart (min v.resEnd T.1.size - v.resStart)) 0
    ((j + 1) * v.le g * q.1, 4 + q.2)
  ((counts.map Prod.fst).foldl (· + ·) 0,
    1 + 2 * poc.size + 3 * g.numComps + T.2 + (counts.map Prod.snd).sum)

private theorem range_size (g : Layout) (v : Volume) :
    min v.resEnd (Index.build g).size - v.resStart = v.re g - v.resStart := by
  rw [(index_storage g).1]; rfl

/-- **The compiled packet budget** is `iterationWork`. After the index, a volume costs four units
and two per resolution, whatever its components. -/
theorem budgetMeter_work (g : Layout) (o : Marker.Progression) (poc : Array Marker.PocEntry) :
    (budgetMeter g o poc).1 = iterationWork g o poc ∧
      (budgetMeter g o poc).2 ≤ 1 + 2 * poc.size + 6 * g.numComps +
        (g.maxLevels + 1) * (5 + 5 * g.numComps) +
        ((volumes g o poc).map fun v => 4 + 2 * (v.re g - v.resStart)).sum := by
  obtain ⟨e, b⟩ := indexMeter_work g
  constructor
  · rw [iterationWork_eq_idx]
    simp only [budgetMeter, iterationWorkIdx, Index.work, Index.count, e, countMeter_eq,
      List.map_map, Function.comp_def]
  · simp only [budgetMeter, e, countMeter_eq, List.map_map, Function.comp_def, List.length_range',
      range_size]
    have z : ((volumes g o poc).zipIdx.map fun x => 4 + 2 * (x.1.re g - x.1.resStart)).sum =
        ((volumes g o poc).map fun v => 4 + 2 * (v.re g - v.resStart)).sum := by
      have h := congrArg (List.map fun v : Volume => 4 + 2 * (v.re g - v.resStart))
        (List.zipIdx_map_fst 0 (volumes g o poc))
      rw [List.map_map] at h
      exact congrArg List.sum h
    omega

/-! ## The iteration -/

/-- A result, or the error that stopped the run, with the units spent until then. -/
abbrev Run (α : Type) := Except Error α × Nat

/-- Continues a run after a success. -/
def Run.next {α β : Type} (a : Run α) (k : α → Run β) : Run β :=
  match a with
  | (.error e, n) => (.error e, n)
  | (.ok z, n) => let q := k z; (q.1, n + q.2)

/-- Charges `n` units before a run. -/
def Run.charge {α : Type} (n : Nat) (a : Run α) : Run α := (a.1, n + a.2)

private theorem next_fst {α β : Type} (a : Run α) (k : α → Run β) :
    (a.next k).1 = a.1 >>= fun z => (k z).1 := by
  obtain ⟨_ | _, _⟩ := a <;> rfl

private theorem next_snd {α β : Type} {a : Run α} {k : α → Run β} {n m : Nat} (ha : a.2 ≤ n)
    (hk : ∀ z, (k z).2 ≤ m) : (a.next k).2 ≤ n + m := by
  obtain ⟨_ | z, _⟩ := a
  · exact Nat.le_trans ha (Nat.le_add_right _ _)
  · exact Nat.add_le_add ha (hk z)

section
variable {β : Type}

/-- `List.foldlM` with a unit per element. -/
def foldMeter {α : Type} (f : β → α → Run β) : List α → β → Run β
  | [], b => (.ok b, 0)
  | x :: xs, b => Run.charge 1 ((f b x).next (foldMeter f xs))

/-- `forRange` with a unit per index. -/
def rangeMeter (s n : Nat) (f : β → Nat → Run β) (b : β) : Run β :=
  match n with
  | 0 => (.ok b, 0)
  | n + 1 => Run.charge 1 ((f b s).next (rangeMeter (s + 1) n f))

private theorem fold_fst {α : Type} (f : β → α → Run β) (h : β → α → Except Error β)
    (same : ∀ b x, (f b x).1 = h b x) (xs : List α) (b : β) :
    (foldMeter f xs b).1 = xs.foldlM h b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldMeter, Run.charge, next_fst, same, List.foldlM_cons, ih]

private theorem fold_snd {α : Type} (f : β → α → Run β) (w : α → Nat) (xs : List α)
    (le : ∀ x ∈ xs, ∀ b, (f b x).2 ≤ w x) (b : β) :
    (foldMeter f xs b).2 ≤ xs.length + (xs.map w).sum := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := next_snd (le x (by simp) b) (ih fun y hy => le y (by simp [hy]))
    simp only [foldMeter, Run.charge, List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem range_fst (f : β → Nat → Run β) (h : β → Nat → Except Error β)
    (same : ∀ b i, (f b i).1 = h b i) (s n : Nat) (b : β) :
    (rangeMeter s n f b).1 = forRange s n h b := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih => simp only [rangeMeter, forRange, Run.charge, next_fst, same, ih]

private theorem range_snd (f : β → Nat → Run β) (w : Nat) (le : ∀ b i, (f b i).2 ≤ w)
    (s n : Nat) (b : β) : (rangeMeter s n f b).2 ≤ n * (1 + w) := by
  induction n generalizing s b with
  | zero => simp [rangeMeter]
  | succ n ih =>
    have := next_snd (le b s) (ih (s + 1))
    simp only [rangeMeter, Run.charge, Nat.add_one_mul n]
    omega

/-- `Index.active` with its steps: a range cell, a step and two cells of the result per
resolution, and a copied cell per non-empty component of the slice. -/
def activeMeter (T : Index) (s e : Nat) : List Nat → List (Nat × Array (Nat × Nat)) × Nat
  | [] => ([], 0)
  | r :: rs =>
    let row := (T.getD r default).slice s e
    let q := activeMeter T s e rs
    (if row.isEmpty then q.1 else (r, row) :: q.1, 4 + row.size + q.2)

/-- The number of pairs (resolution, component) in the active resolutions. -/
def pairs (act : List (Nat × Array (Nat × Nat))) : Nat := (act.map fun a => a.2.size).sum

private theorem activeMeter_eq (T : Index) (s e : Nat) (rs : List Nat) :
    (activeMeter T s e rs).1 = (rs.filterMap fun r =>
        let row := (T.getD r default).slice s e
        if row.isEmpty then none else some (r, row)) ∧
      (activeMeter T s e rs).2 = 4 * rs.length + pairs (activeMeter T s e rs).1 := by
  induction rs with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    simp only [activeMeter, List.filterMap_cons, List.length_cons]
    by_cases h : ((T.getD r default).slice s e).isEmpty = true
    · have z : ((T.getD r default).slice s e).size = 0 := by simpa using h
      simp only [h, ↓reduceIte]
      exact ⟨ih.1, by omega⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ⟨congrArg _ ih.1, ?_⟩
      have : pairs ((r, (T.getD r default).slice s e) :: (activeMeter T s e rs).1) =
        ((T.getD r default).slice s e).size + pairs (activeMeter T s e rs).1 := rfl
      rw [this]
      omega

/-- `forRow` with a unit per component and per packet position, before the callback's own. -/
def rowRun (l r : Nat) (row : Array (Nat × Nat)) (f : β → PacketId → Run β) (b : β) : Run β :=
  foldMeter (fun b e => rangeMeter 0 e.2 (fun b k => f b ⟨l, r, e.1, k⟩) b) row.toList b

/-- `List.filter` by a counted test. -/
def filterMeter {α : Type} (keep : α → Nat × Bool) : List α → List α × Nat
  | [] => ([], 0)
  | x :: xs =>
    let t := keep x
    let q := filterMeter keep xs
    (if t.2 then x :: q.1 else q.1, 1 + t.1 + q.2)

/-- `sortedActive` with its steps: the visits and list cells of the active pairs, eight cells
per precinct reference (record, range, and the copies of two `flatMap`s), the filter, eight cells
per key and tag, the runtime merge sort and the projection. -/
def sortMeter (g : Layout) (o : Marker.Progression) (act : List (Nat × Array (Nat × Nat)))
    (keep : PrecRef → Nat × Bool) : List PrecRef × Nat :=
  let refs := activeRefs act
  let kept := filterMeter keep refs
  let s := PacketSortWork.measured (fun (a b : List Nat × PrecRef) => decide (a.1 ≤ b.1))
    (kept.1.map fun e => (posKey g o e, e))
  (s.1.map (·.2),
    act.length + 2 * pairs act + 8 * refs.length + kept.2 + 8 * kept.1.length + s.2 + kept.1.length)

/-- `forActive` with its steps. `skip` returns the number of volumes it tested. -/
def activeRun (g : Layout) (o : Marker.Progression) (le : Nat)
    (act : List (Nat × Array (Nat × Nat))) (skip : PacketId → Nat × Bool)
    (f : β → PacketId → Run β) (b : β) : Run β :=
  match o with
  | .lrcp => rangeMeter 0 le (fun b l => foldMeter (fun b a => rowRun l a.1 a.2 f b) act b) b
  | .rlcp => foldMeter (fun b a => rangeMeter 0 le (fun b l => rowRun l a.1 a.2 f b) b) act b
  | _ =>
    let t := sortMeter g o act fun e => let t := skip (e.packet (le - 1)); (t.1, !t.2)
    Run.charge t.2 (foldMeter (fun b e => rangeMeter 0 le (fun b l => f b (e.packet l)) b) t.1 b)

/-- One packet position of `forVolumesIdx`: the short-circuit search in the kept volumes, then the
callback if no volume contains the packet. -/
def stepRun (prev : Array Volume) (f : β → PacketId → Except Error β) (s : β × Bool)
    (p : PacketId) : Run (β × Bool) :=
  let t := inspectPrevious p prev.toList
  (if t.2 then pure s else do let b ← f s.1 p; pure (b, true), t.1)

/-- **`forVolumesIdx` with its steps**: per volume a visit, the scan of its resolutions, the
iteration, and the push onto the kept volumes. -/
def volumesMeter (T : Index) (g : Layout) (prev : Array Volume) :
    List Volume → (β → PacketId → Except Error β) → β → Run β
  | [], _, b => (.ok b, 0)
  | v :: vs, f, b =>
    let act := activeMeter T v.compStart (v.ce g)
      (List.range' v.resStart (min v.resEnd T.size - v.resStart))
    if act.1.isEmpty then Run.charge (1 + act.2) (volumesMeter T g prev vs f b)
    else Run.charge (1 + act.2)
      ((activeRun g v.order (v.le g) act.1 (fun p => inspectPrevious p prev.toList)
        (stepRun prev f) (b, false)).next fun s =>
          Run.charge 1 (volumesMeter T g (if s.2 then prev.push v else prev) vs f s.1))

/-! ### The meter returns the compiled result -/

private theorem search_eq (p : PacketId) (prev : Array Volume) :
    (inspectPrevious p prev.toList).2 = prev.any (·.contains p) := by
  rw [(inspectPrevious_any p prev.toList).1, Array.any_toList]

private theorem filter_eq {α : Type} (keep : α → Nat × Bool) (xs : List α) :
    (filterMeter keep xs).1 = xs.filter fun x => (keep x).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [filterMeter, List.filter_cons, ih]

private theorem row_fst (l r : Nat) (row : Array (Nat × Nat)) (f : β → PacketId → Run β)
    (b : β) : (rowRun l r row f b).1 = forRow l r row (fun b p => (f b p).1) b := by
  rw [rowRun, forRow, ← Array.foldlM_toList]
  exact fold_fst _ _ (fun b e => range_fst _ _ (fun _ _ => rfl) _ _ b) _ b

private theorem active_fst (g : Layout) (o : Marker.Progression) (le : Nat)
    (act : List (Nat × Array (Nat × Nat))) (skip : PacketId → Nat × Bool)
    (f : β → PacketId → Run β) (b : β) :
    (activeRun g o le act skip f b).1 =
      forActive g o le act (fun p => (skip p).2) (fun b p => (f b p).1) b := by
  have sorted : (sortMeter g o act fun e =>
      let t := skip (e.packet (le - 1)); (t.1, !t.2)).1 =
      sortedActive g o act fun e => !(skip (e.packet (le - 1))).2 := by
    simp only [sortMeter, sortedActive, (PacketSortWork.sort_work _ _).1, filter_eq]
  cases o with
  | lrcp => exact range_fst _ _ (fun b l => fold_fst _ _ (fun b a => row_fst ..) _ b) _ _ b
  | rlcp => exact fold_fst _ _ (fun b a => range_fst _ _ (fun b l => row_fst ..) _ _ b) _ b
  | rpcl | pcrl | cprl =>
    simp only [activeRun, Run.charge, forActive, sorted]
    exact fold_fst _ _ (fun b e => range_fst _ _ (fun _ _ => rfl) _ _ b) _ b

/-- Erasing the counter gives the compiled iteration, including the callback's first error. -/
theorem volumesMeter_result (T : Index) (g : Layout) (prev : Array Volume) (vs : List Volume)
    (f : β → PacketId → Except Error β) (b : β) :
    (volumesMeter T g prev vs f b).1 = forVolumesIdx T g prev vs f b := by
  induction vs generalizing prev b with
  | nil => rfl
  | cons v vs ih =>
    have scan : (activeMeter T v.compStart (v.ce g)
        (List.range' v.resStart (min v.resEnd T.size - v.resStart))).1 = T.active g v :=
      (activeMeter_eq ..).1
    simp only [volumesMeter, forVolumesIdx, scan]
    split
    · exact ih prev b
    · simp only [Run.charge, next_fst, active_fst, stepRun, search_eq, ih]

/-! ### Bounds -/

private theorem filter_work {α : Type} (keep : α → Nat × Bool) (t : Nat) (xs : List α)
    (le : ∀ x, (keep x).1 ≤ t) : (filterMeter keep xs).2 ≤ xs.length * (1 + t) := by
  induction xs with
  | nil => simp [filterMeter]
  | cons x xs ih =>
    have := le x
    simp only [filterMeter, List.length_cons, Nat.add_one_mul xs.length]
    omega

private theorem refs_length (act : List (Nat × Array (Nat × Nat))) :
    (activeRefs act).length = (act.map fun a => (a.2.toList.map Prod.snd).sum).sum := by
  simp only [activeRefs, List.length_flatMap, List.length_map, List.length_range]

private theorem row_snd (l r : Nat) (row : Array (Nat × Nat)) (f : β → PacketId → Run β) (t : Nat)
    (le : ∀ b p, (f b p).2 ≤ t) (b : β) :
    (rowRun l r row f b).2 ≤ row.size + (row.toList.map Prod.snd).sum * (1 + t) := by
  have := fold_snd (fun b e => rangeMeter 0 e.2 (fun b k => f b ⟨l, r, e.1, k⟩) b)
    (fun e : Nat × Nat => (1 + t) * e.2) row.toList
    (fun e _ b => by rw [Nat.mul_comm]; exact range_snd _ t (fun _ _ => le _ _) _ _ b) b
  rw [sum_mul, Nat.mul_comm, Array.length_toList] at this
  exact this

private theorem rows_sum (act : List (Nat × Array (Nat × Nat))) (t : Nat) :
    (act.map fun a => a.2.size + (a.2.toList.map Prod.snd).sum * (1 + t)).sum =
      pairs act + (activeRefs act).length * (1 + t) := by
  rw [sum_add, refs_length, Nat.mul_comm _ (1 + t), ← sum_mul]
  simp only [pairs, Nat.mul_comm (1 + t)]

private theorem sort_cost (g : Layout) (o : Marker.Progression) (xs : List PrecRef) {k : Nat}
    (h : xs.length ≤ 2 ^ k) :
    let s := PacketSortWork.measured (fun (a b : List Nat × PrecRef) => decide (a.1 ≤ b.1))
      (xs.map fun e => (posKey g o e, e))
    s.1.length = xs.length ∧ s.2 ≤ 4 * (k * xs.length) + 2 * xs.length + 1 := by
  refine ⟨by rw [(PacketSortWork.sort_work _ _).1, List.length_mergeSort, List.length_map], ?_⟩
  have := PacketSortWork.sort_levels (fun (a b : List Nat × PrecRef) => decide (a.1 ≤ b.1))
    (xs.map fun e => (posKey g o e, e)) (k := k) (by rwa [List.length_map])
  rwa [List.length_map, Nat.mul_comm _ k] at this

/-- One volume with an active resolution, `l ≥ 1` layers and `n ≤ 2^k` precincts: a constant, the
membership tests and the sort levels per packet position. -/
private theorem active_snd (g : Layout) (o : Marker.Progression) (le : Nat)
    (act : List (Nat × Array (Nat × Nat))) (skip : PacketId → Nat × Bool)
    (f : β → PacketId → Run β) (b : β) {t k : Nat} (hs : ∀ p, (skip p).1 ≤ t)
    (hf : ∀ b p, (f b p).2 ≤ t) (hl : 1 ≤ le) (h0 : 1 ≤ act.length) (h1 : act.length ≤ pairs act)
    (h2 : pairs act ≤ (activeRefs act).length) (h3 : (activeRefs act).length ≤ 2 ^ k) :
    (activeRun g o le act skip f b).2 ≤
      (26 + 2 * t + 4 * k) * (le * (activeRefs act).length) := by
  have up : (activeRefs act).length ≤ le * (activeRefs act).length := Nat.le_mul_of_pos_left _ hl
  have expand : (26 + 2 * t + 4 * k) * (le * (activeRefs act).length) =
      26 * (le * (activeRefs act).length) + 2 * (t * (le * (activeRefs act).length)) +
        4 * (k * (le * (activeRefs act).length)) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  have tn := Nat.mul_le_mul_left t up
  have kn := Nat.mul_le_mul_left k up
  have rows : act.length + (act.map fun a : Nat × Array (Nat × Nat) => le * (1 + (a.2.size +
      (a.2.toList.map Prod.snd).sum * (1 + t)))).sum ≤ act.length + le * act.length +
        le * pairs act + le * (activeRefs act).length + t * (le * (activeRefs act).length) := by
    rw [sum_mul, sum_add, sum_const, rows_sum, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_one, Nat.mul_one, ← Nat.mul_assoc le _ t, Nat.mul_comm _ t]
    omega
  have la := Nat.mul_le_mul_left le (Nat.le_trans h1 h2)
  have lp := Nat.mul_le_mul_left le h2
  have l1 : le ≤ le * act.length := Nat.le_mul_of_pos_right _ h0
  have sorting (xs : List PrecRef) (h : xs.length ≤ 2 ^ k) := sort_cost g o xs h
  rw [expand]
  cases o with
  | lrcp =>
    have h := range_snd (fun b l => foldMeter (fun b (a : Nat × Array (Nat × Nat)) =>
      rowRun l a.1 a.2 f b) act b) _ (fun b l => fold_snd _
        (fun a : Nat × Array (Nat × Nat) => a.2.size + (a.2.toList.map Prod.snd).sum * (1 + t)) _
        (fun a _ b => row_snd _ _ _ _ t hf b) b) 0 le b
    rw [rows_sum, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one,
      Nat.mul_one, ← Nat.mul_assoc le _ t, Nat.mul_comm _ t] at h
    simp only [activeRun]
    omega
  | rlcp =>
    have h := fold_snd (fun b (a : Nat × Array (Nat × Nat)) =>
      rangeMeter 0 le (fun b l => rowRun l a.1 a.2 f b) b)
      (fun a => le * (1 + (a.2.size + (a.2.toList.map Prod.snd).sum * (1 + t)))) act
      (fun a _ b => range_snd _ _ (fun b l => row_snd _ _ _ _ t hf b) _ _ b) b
    simp only [activeRun]
    omega
  | rpcl | pcrl | cprl =>
    simp only [activeRun, Run.charge, sortMeter]
    generalize hK : filterMeter (fun e : PrecRef =>
      let t := skip (e.packet (le - 1)); (t.1, !t.2)) (activeRefs act) = K
    have cost : K.2 ≤ (activeRefs act).length * (1 + t) := by
      rw [← hK]; exact filter_work _ _ _ fun e => hs _
    have size : K.1.length ≤ (activeRefs act).length := by
      rw [← hK, filter_eq]; exact List.length_filter_le _ _
    obtain ⟨len, sort⟩ := sorting K.1 (by omega)
    generalize PacketSortWork.measured _ (K.1.map _) = S at len sort ⊢
    have h := fold_snd (fun b (e : PrecRef) => rangeMeter 0 le (fun b l => f b (e.packet l)) b)
      (fun _ => le * (1 + t)) (S.1.map (·.2)) (fun e _ b => range_snd _ t (fun _ _ => hf _ _) _ _ b) b
    rw [sum_const, List.length_map, len] at h
    have m1 := Nat.mul_le_mul_right (le * (1 + t)) size
    have m2 := Nat.mul_le_mul_left k size
    have flat : (activeRefs act).length * (le * (1 + t)) =
        le * (activeRefs act).length + t * (le * (activeRefs act).length) := by
      rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc le _ t,
        Nat.mul_comm _ t]
    rw [flat] at m1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ t] at cost
    omega

/-- The charge of a volume list: `j` counts the volumes before it. -/
private theorem volumes_snd (g : Layout) (k : Nat) (f : β → PacketId → Except Error β)
    (vs : List Volume) (layers : ∀ v ∈ vs, 1 ≤ v.le g)
    (table : ∀ v ∈ vs, (precRefs g v).length ≤ 2 ^ k) (prev : Array Volume) (j : Nat)
    (hj : prev.size ≤ j) (b : β) :
    (volumesMeter (Index.build g) g prev vs f b).2 ≤
      (vs.map fun v => 2 + 4 * (v.re g - v.resStart)).sum +
        (27 + 4 * k) * ((vs.zipIdx j).map fun x =>
          (x.2 + 1) * x.1.le g * (precRefs g x.1).length).sum := by
  induction vs generalizing prev j b with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have next (prev : Array Volume) (hj : prev.size ≤ j + 1) (b : β) :=
      ih (fun v h => layers v (by simp [h])) (fun v h => table v (by simp [h])) prev (j + 1) hj b
    obtain ⟨scan, cost'⟩ := activeMeter_eq (Index.build g) v.compStart (v.ce g)
      (List.range' v.resStart (min v.resEnd (Index.build g).size - v.resStart))
    replace scan : _ = (Index.build g).active g v := scan
    have cost : (activeMeter (Index.build g) v.compStart (v.ce g) (List.range' v.resStart
        (min v.resEnd (Index.build g).size - v.resStart))).2 =
        4 * (v.re g - v.resStart) + pairs ((Index.build g).active g v) := by
      rw [cost', scan, List.length_range', range_size]
    obtain ⟨h1, h2⟩ := active_scan g v
    have perm := (activeRefs_perm g v).length_eq
    have hn := table v (by simp)
    have hl := layers v (by simp)
    change _ ≤ pairs _ at h1
    change pairs _ ≤ _ at h2
    have up : (precRefs g v).length ≤ v.le g * (precRefs g v).length :=
      Nat.le_mul_of_pos_left _ hl
    simp only [volumesMeter, scan, cost, List.zipIdx_cons, List.map_cons, List.sum_cons,
      Nat.mul_add (27 + 4 * k)]
    split
    · rename_i e
      have z : pairs ((Index.build g).active g v) = 0 := by rw [List.isEmpty_iff.1 e]; rfl
      have := next prev (by omega) b
      simp only [Run.charge, z]
      omega
    · rename_i e
      have run := active_snd g v.order (v.le g) _ (fun p => inspectPrevious p prev.toList)
        (stepRun prev f) (b, false) (t := j) (k := k)
        (fun p => Nat.le_trans (inspectPrevious_any p _).2 (by simpa using hj))
        (fun b p => Nat.le_trans (inspectPrevious_any p _).2 (by simpa using hj)) hl
        (List.length_pos_iff.2 fun z => e (by rw [z]; rfl)) h1 (by omega) (by omega)
      rw [perm] at run
      have all := next_snd (k := fun s : β × Bool => Run.charge 1
        (volumesMeter (Index.build g) g (if s.2 then prev.push v else prev) vs f s.1)) run
        (fun s => Nat.add_le_add_left (next (if s.2 then prev.push v else prev)
          (by split <;> (try rw [Array.size_push]) <;> omega) s.1) 1)
      have weight : (26 + 2 * j + 4 * k) * (v.le g * (precRefs g v).length) +
          v.le g * (precRefs g v).length ≤
          (27 + 4 * k) * ((j + 1) * v.le g * (precRefs g v).length) := by
        rw [← Nat.add_one_mul, Nat.mul_assoc (j + 1), ← Nat.mul_assoc (27 + 4 * k)]
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.mul_add_one, Nat.add_mul]
        omega
      refine Nat.le_trans (Nat.add_le_add_left all _) ?_
      omega

/-- **The compiled iteration** returns the result of `forPackets`, first error included. Every
volume costs two units and four per resolution. All other steps (active components, packet
positions, tests against earlier volumes, keys and sorting) are at most `27 + 4k` per unit of
`iterationWork`, for `iterationWork ≤ 2^k`. Volumes must have a layer (`parsed_layers`). -/
theorem traversal_work (g : Layout) (o : Marker.Progression) (poc : Array Marker.PocEntry)
    (layers : ∀ v ∈ volumes g o poc, 1 ≤ v.le g) {k : Nat} (hk : iterationWork g o poc ≤ 2 ^ k)
    (f : β → PacketId → Except Error β) (b : β) :
    let q := volumesMeter (Index.build g) g #[] (volumes g o poc) f b
    q.1 = forPackets g o poc f b ∧
      q.2 ≤ ((volumes g o poc).map fun v => 2 + 4 * (v.re g - v.resStart)).sum +
        (27 + 4 * k) * iterationWork g o poc := by
  have total : iterationWork g o poc = ((volumes g o poc).zipIdx.map
      fun x => (x.2 + 1) * x.1.le g * (precRefs g x.1).length).sum := by
    simp [iterationWork, fold_count, precRefs, List.length_flatMap, ← List.sum_eq_foldl_nat]
  refine ⟨by rw [forPackets_eq_idx]; exact volumesMeter_result .., ?_⟩
  rw [total] at hk ⊢
  refine volumes_snd g k f _ layers (fun v hv => Nat.le_trans ?_ hk) #[] 0 (Nat.le_refl _) b
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have mem : ((volumes g o poc)[j], j) ∈ (volumes g o poc).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hj])
  have one := mem_le_sum (List.mem_map.2 ⟨_, mem, rfl⟩ : _ ∈ (volumes g o poc).zipIdx.map
    fun x => (x.2 + 1) * x.1.le g * (precRefs g x.1).length)
  refine Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos j) (layers _ hv))) one

end

end JPEG2000.Spec.Resources.Compiled.PacketIndex
