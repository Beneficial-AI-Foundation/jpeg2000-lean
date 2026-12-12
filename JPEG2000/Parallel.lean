import JPEG2000.Limits

/-!
# Bounded Tier-1 dispatch (Plan.md §§3, 4, 6; T.800 B.10, Annex D)

Only independent preparation enters a worker. Two adjacent packet records share a task.
The caller joins the whole window before committing to the uniquely held destination.
Thus even a failed placement or a precision retry leaves no outstanding work.
-/

namespace JPEG2000.Parallel

variable {α β σ : Type}

/-- Effective maximum number of records in flight, including skipped records. -/
def width (L : Limits) := min 16 (min L.tier1BatchSize L.maxCodeBlocks)

/-- Launch adjacent pairs from one window in traversal order. -/
def spawnPairs (prepare : α → β) : List α → List (Task (List β))
  | [] => []
  | [x] => [Task.spawn fun _ => [prepare x]]
  | x :: y :: tail =>
    (Task.spawn fun _ => [prepare x, prepare y]) :: spawnPairs prepare tail

private def windows (w : Nat) (pos : 0 < w) (prepare : α → β)
    (commit : σ → β → Except Error σ) (xs : Subarray α) (s : σ) : Except Error σ := do
  if _h : xs.size = 0 then return s
  let jobs := spawnPairs prepare xs[*...w].toList
  let ready := jobs.flatMap (·.get)
  let s ← ready.foldlM commit s
  windows w pos prepare commit xs[w...*] s
termination_by xs.size
decreasing_by simp; omega

/-- Fold one band in packet order, running preparation on bounded windows. Small bands and
small limits use the serial array fold without allocating tasks. -/
def fold (L : Limits) (prepare : α → β) (commit : σ → β → Except Error σ)
    (xs : Array α) (s : σ) : Except Error σ :=
  if h : 4 ≤ width L ∧ 4 ≤ xs.size then
    windows (width L) (by omega) prepare commit xs[*...*] s
  else xs.foldlM (fun z x => commit z (prepare x)) s

private theorem join_pairs (f : α → β) (xs : List α) :
    (spawnPairs f xs).flatMap (·.get) = xs.map f := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: tail =>
    change f x :: f y :: (spawnPairs f tail).flatMap (·.get) = _
    rw [join_pairs]
    rfl

private theorem pair_count (f : α → β) (xs : List α) :
    (spawnPairs f xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [spawnPairs]
  | [_] => simp [spawnPairs]
  | x :: y :: tail =>
    simp only [spawnPairs, List.length_cons, pair_count f tail]
    omega

/-- Count the actual tasks and all results retained before ordered placement. A short last
window takes its true size. Even the window containing the first error pays all its readers. -/
theorem window_resources (L : Limits) (prepare : α → β) (charge : β → Nat) (cap : Nat)
    (xs : Subarray α) (bound : ∀ x ∈ xs.toList, charge (prepare x) ≤ cap) :
    let w := width L
    let jobs := spawnPairs prepare xs[*...w].toList
    let ready := jobs.flatMap (·.get)
    jobs.length = (min w xs.size + 1) / 2 ∧ ready.length = min w xs.size ∧
      (ready.map charge).sum ≤ w * cap ∧ w ≤ L.tier1BatchSize ∧ w ≤ L.maxCodeBlocks ∧ w ≤ 16 := by
  have sumBound (ys : List α) (h : ∀ x ∈ ys, charge (prepare x) ≤ cap) :
      (ys.map (fun x => charge (prepare x))).sum ≤ ys.length * cap := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h x (by simp)
      have := ih (fun a ha => h a (by simp [ha]))
      omega
  simp only [join_pairs, pair_count, Subarray.toList_mkSlice_rio, List.length_map,
    List.length_take, Subarray.length_toList, List.map_map]
  refine ⟨trivial,trivial,?_,by unfold width; omega,by unfold width; omega,by unfold width; omega⟩
  exact Nat.le_trans (sumBound _ (fun x hx => bound x (List.mem_of_mem_take hx)))
    (Nat.mul_le_mul_right cap (by simp only [List.length_take]; omega))

private theorem windows_eq (w : Nat) (pos : 0 < w) (f : α → β)
    (g : σ → β → Except Error σ) (xs : Subarray α) (s : σ) :
    windows w pos f g xs s = xs.toList.foldlM (fun z x => g z (f x)) s := by
  rw [windows]
  split
  · have hn : xs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using ‹xs.size = 0›)
    simp [hn]
  · simp only [join_pairs, List.foldlM_map, Subarray.toList_mkSlice_rio]
    conv => rhs; rw [← List.take_append_drop w xs.toList, List.foldlM_append]
    congr 1
    funext z
    simpa using windows_eq w pos f g xs[w...*] z
termination_by xs.size
decreasing_by simp; omega

/-- Ordered commit agrees with serial execution on the entire `Except`, including the
first preparation or placement error. No commutativity assumption on commit is required. -/
theorem fold_eq (L : Limits) (f : α → β) (g : σ → β → Except Error σ) (xs : Array α) (s : σ) :
    fold L f g xs s = xs.foldlM (fun z x => g z (f x)) s := by
  unfold fold
  split
  · simp [windows_eq]
  · rfl

end JPEG2000.Parallel
