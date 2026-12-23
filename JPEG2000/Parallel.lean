import JPEG2000.Limits
import JPEG2000.Tier2.Packet

/-!
# Bounded parallel dispatch (Plan.md §§3, 4 S6, 6 item 6; T.800 B.10, Annexes D, F, G)

Only independent preparation enters a worker. Two adjacent packet records share a task.
The caller joins the whole window before committing to the uniquely held destination.
Thus even a failed placement or a precision retry leaves no outstanding work.

Tile and tile-component reconstruction (task 8.3b) use the same discipline. `windowMap`
runs at most `w` independent component reconstructions at once. `pipeline` keeps the
Tier-2 producer serial, so the tile-part cursor and the cumulative pass budget advance in
codestream order, and launches each tile's reconstruction as soon as its packets are read.
Placement consumes the launched tiles in order. Both equal their serial references on the
whole `Except`, including the first error, without any commutativity assumption.

Adaptive Tier-1 window (task 8.3c). Spawning and joining a window costs about as much as
decoding several small code-blocks, so a band opens windows only when `worthSpawning` finds
at least `spawnMinBlocks` coded records carrying at least `spawnMinBytes` codeword bytes
(measured crossover, docs/performance.md). `foldWhen` takes that decision as a `Bool` and is
the serial fold on the whole `Except` either way.

Sliding windows (task 8.3d). The schedules above are the references; the compiled decoder runs
`foldSlide` over all bands of a tile-component, `pipelineSlide` over the tiles and
`windowMapCaller` over the components. They launch new work after every ordered commit instead
of joining a whole window. `foldSlide_bounds`, `slideLaunches_le` and `tilesPeak_le` bound
their read-ahead and storage.
-/

namespace JPEG2000.Parallel

variable {α β γ δ ε σ τ : Type}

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

/-! ## Adaptive Tier-1 window (task 8.3c) -/

/-- `fold` when `par` holds, otherwise the serial array fold without any task. -/
def foldWhen (par : Bool) (L : Limits) (prepare : α → β) (commit : σ → β → Except Error σ)
    (xs : Array α) (s : σ) : Except Error σ :=
  if par then fold L prepare commit xs s else xs.foldlM (fun z x => commit z (prepare x)) s

/-- The adaptive fold is the serial fold for either decision. -/
theorem foldWhen_eq (par : Bool) (L : Limits) (f : α → β) (g : σ → β → Except Error σ)
    (xs : Array α) (s : σ) : foldWhen par L f g xs s = xs.foldlM (fun z x => g z (f x)) s := by
  unfold foldWhen
  split
  · exact fold_eq L f g xs s
  · rfl

/-- When the decision is `true`, the adaptive fold is exactly the windowed `fold`, so the
window, task-count and retained-storage bounds of `window_resources` apply unchanged. -/
theorem foldWhen_true (L : Limits) (f : α → β) (g : σ → β → Except Error σ) (xs : Array α)
    (s : σ) : foldWhen true L f g xs s = fold L f g xs s := rfl

/-- When the decision is `false`, no task is created: the plain serial array fold. -/
theorem foldWhen_false (L : Limits) (f : α → β) (g : σ → β → Except Error σ) (xs : Array α)
    (s : σ) : foldWhen false L f g xs s = xs.foldlM (fun z x => g z (f x)) s := rfl

open Tier2.Packet Tier2.Geometry in
/-- A record that Tier-1 decodes: some coding pass on a non-empty rectangle. -/
def coded (cb : CodeBlock) : Bool := cb.numPasses != 0 && !rectEmpty cb.geom.rect

open Tier2.Packet in
/-- Codeword bytes of one record, the Tier-1 work estimate (about 0.2–0.8 µs per byte). -/
def codedBytes (cb : CodeBlock) : Nat := cb.segments.foldl (fun n sg => n + sg.length) 0

/-- Fewest coded records in a band for which tasks are spawned (two pair tasks). -/
def spawnMinBlocks : Nat := 4

/-- Fewest codeword bytes in a band for which tasks are spawned. Below this the band's
Tier-1 work (≲ 2–6 ms) does not repay waking workers and joining the window. -/
def spawnMinBytes : Nat := 8192

open Tier2.Packet in
/-- Add the coded records of a list and their codeword bytes to the counts `n` and `b`. -/
def bandWork : List CodeBlock → Nat → Nat → Nat × Nat
  | [], n, b => (n, b)
  | cb :: rest, n, b =>
    if coded cb then bandWork rest (n + 1) (b + codedBytes cb) else bandWork rest n b

open Tier2.Packet in
/-- The adaptive rule: open Tier-1 windows on a band only when it holds at least
`spawnMinBlocks` coded records and `spawnMinBytes` codeword bytes. -/
def worthSpawning (blocks : Array CodeBlock) : Bool :=
  let (n, b) := bandWork blocks.toList 0 0
  spawnMinBlocks ≤ n && spawnMinBytes ≤ b

open Tier2.Packet in
/-- A band below either threshold spawns nothing. -/
theorem worthSpawning_iff (blocks : Array CodeBlock) :
    worthSpawning blocks = true ↔
      spawnMinBlocks ≤ (bandWork blocks.toList 0 0).1 ∧
        spawnMinBytes ≤ (bandWork blocks.toList 0 0).2 := by
  unfold worthSpawning
  simp

/-! ## Sliding Tier-1 window (task 8.3d)

`windows` joins sixteen records before it launches the next sixteen, once per band. `slide`
keeps one queue for a whole tile-component: after each ordered commit it launches as many
records as fit again, so workers never wait for a band to end. Adjacent small records share a
task, because every finished task wakes all waiting threads of the runtime. -/

/-- Records in the next task: stop at `grain` units of weight or at `most` records. -/
def groupLen (weight : α → Nat) (grain : Nat) : Nat → List α → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: xs => if grain ≤ weight x then 1 else groupLen weight (grain - weight x) n xs + 1

/-- One launched task with the number of records it prepares. -/
abbrev Flight (β : Type) := Nat × Task (List β)

/-- Records held by the queue: running, queued, or finished and not yet committed. -/
def inFlight (q : List (Flight β)) : Nat := q.foldl (fun n j => n + j.1) 0

/-- Launch groups in order while they fit into `room` records. Returns the records not yet
launched and the extended queue. -/
def refill (weight : α → Nat) (grain most : Nat) (f : α → β) (room : Nat) (todo : List α)
    (q : List (Flight β)) : List α × List (Flight β) :=
  match todo with
  | [] => ([], q)
  | x :: rest =>
    let k := groupLen weight grain most (x :: rest)
    if _h : 0 < k ∧ k ≤ room then
      let group := (x :: rest).take k
      refill weight grain most f (room - k) ((x :: rest).drop k)
        (q ++ [(k, Task.spawn fun _ => group.map f)])
    else (x :: rest, q)
termination_by todo.length
decreasing_by simp; omega

private theorem refill_measure (weight : α → Nat) (grain most : Nat) (f : α → β) (room : Nat)
    (todo : List α) (q : List (Flight β)) :
    2 * (refill weight grain most f room todo q).1.length +
      (refill weight grain most f room todo q).2.length ≤ 2 * todo.length + q.length := by
  match todo with
  | [] => simp [refill]
  | x :: rest =>
    rw [refill]
    dsimp only
    split
    · rename_i h
      have ih := refill_measure weight grain most f
        (room - groupLen weight grain most (x :: rest))
        ((x :: rest).drop (groupLen weight grain most (x :: rest)))
        (q ++ [(groupLen weight grain most (x :: rest), Task.spawn fun _ =>
          ((x :: rest).take (groupLen weight grain most (x :: rest))).map f)])
      simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
    · exact Nat.le_refl _
termination_by todo.length
decreasing_by simp; omega

/-- Refill the window, commit the oldest group in order, repeat. If no group fits an empty
window the remaining records are folded serially, so no parameter choice can stall it. -/
def slide (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β)
    (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β)) (s : σ) : Except ε σ :=
  match _hr : refill weight grain most f (w - inFlight q) todo q with
  | (todo', []) => todo'.foldlM (fun s x => g s (f x)) s
  | (todo', (_, t) :: q') => do
    let s ← t.get.foldlM g s
    slide w weight grain most f g todo' q' s
termination_by 2 * todo.length + q.length
decreasing_by
  have := refill_measure weight grain most f (w - inFlight q) todo q
  simp only [_hr, List.length_cons] at this
  omega

/-- All results of a queue in launch order. -/
def results (q : List (Flight β)) : List β := q.flatMap (·.2.get)

private theorem refill_results (weight : α → Nat) (grain most : Nat) (f : α → β) (room : Nat)
    (todo : List α) (q : List (Flight β)) :
    results (refill weight grain most f room todo q).2 ++
      (refill weight grain most f room todo q).1.map f = results q ++ todo.map f := by
  match todo with
  | [] => simp [refill]
  | x :: rest =>
    rw [refill]
    dsimp only
    split
    · rename_i h
      rw [refill_results]
      simp only [results, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      refine congrArg _ ?_
      change List.map f _ ++ List.map f _ = _
      rw [← List.map_append, List.take_append_drop]
    · rfl
termination_by todo.length
decreasing_by simp; omega

/-- The sliding window commits exactly the serial sequence of results, for every window,
weight and grouping, and returns its state or first error. -/
theorem slide_eq (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β)
    (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β)) (s : σ) :
    slide w weight grain most f g todo q s = (results q ++ todo.map f).foldlM g s := by
  rw [slide, ← refill_results weight grain most f (w - inFlight q) todo q]
  split
  · rename_i todo' hr
    simp [hr, results, List.foldlM_map]
  · rename_i todo' n t q' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := refill_measure weight grain most f (w - inFlight q) todo q
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, results, List.flatMap_cons, List.append_assoc, List.foldlM_append]
    refine congrArg _ (funext fun s => ?_)
    have ih := slide_eq w weight grain most f g todo' q' s
    simpa only [results, List.foldlM_append] using ih
termination_by 2 * todo.length + q.length

/-- Queue invariant: each count is the group's true size, at least one, and together the
groups hold at most `w` records. -/
def Fits (w : Nat) (q : List (Flight β)) : Prop :=
  (∀ j ∈ q, j.1 = j.2.get.length ∧ 1 ≤ j.1) ∧ inFlight q ≤ w

private theorem foldl_add (q : List (Flight β)) (n : Nat) :
    q.foldl (fun n j => n + j.1) n = n + inFlight q := by
  unfold inFlight
  induction q generalizing n with
  | nil => simp
  | cons j q ih => simp only [List.foldl_cons]; rw [ih, ih (0 + j.1)]; omega

private theorem inFlight_cons (j : Flight β) (q : List (Flight β)) :
    inFlight (j :: q) = j.1 + inFlight q := by
  rw [inFlight, List.foldl_cons, foldl_add]; omega

private theorem inFlight_snoc (j : Flight β) (q : List (Flight β)) :
    inFlight (q ++ [j]) = inFlight q + j.1 := by simp [inFlight]

/-- Under the invariant the queue holds exactly `inFlight` results. -/
theorem Fits.results_length {w : Nat} {q : List (Flight β)} (h : Fits w q) :
    (results q).length = inFlight q := by
  replace h := h.1
  induction q with
  | nil => rfl
  | cons j q ih =>
    rw [inFlight_cons, results, List.flatMap_cons, List.length_append, (h j (by simp)).1]
    exact congrArg _ (ih fun j hj => h j (by simp [hj]))

private theorem groupLen_le (weight : α → Nat) (grain most : Nat) (xs : List α) :
    groupLen weight grain most xs ≤ xs.length := by
  induction most generalizing grain xs with
  | zero => simp [groupLen]
  | succ n ih =>
    cases xs with
    | nil => simp [groupLen]
    | cons x xs =>
      simp only [groupLen, List.length_cons]
      split
      · omega
      · exact Nat.succ_le_succ (ih _ xs)

/-- Launching keeps the window: never more than `w` records run, wait or are retained. -/
theorem refill_fits (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β) (room : Nat)
    (todo : List α) (q : List (Flight β)) (h : Fits w q) (hr : inFlight q + room ≤ w) :
    Fits w (refill weight grain most f room todo q).2 := by
  match todo with
  | [] => simpa [refill] using h
  | x :: rest =>
    rw [refill]
    dsimp only
    split
    · rename_i hk
      refine refill_fits w weight grain most f _ _ _ ⟨?_, ?_⟩ ?_
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact h.1 j hj
        · obtain rfl := List.mem_singleton.mp hj
          have := groupLen_le weight grain most (x :: rest)
          refine ⟨?_, hk.1⟩
          show _ = (List.map f _).length
          rw [List.length_map, List.length_take]
          omega
      all_goals rw [inFlight_snoc]; dsimp only; omega
    · exact h
termination_by todo.length
decreasing_by simp; omega

/-- Commits of the serial fold: every result up to and including the first error. -/
def commits (g : σ → β → Except ε σ) : List β → σ → Nat
  | [], _ => 0
  | y :: ys, s => match g s y with
    | .error _ => 1
    | .ok s => commits g ys s + 1

private theorem commits_append (g : σ → β → Except ε σ) (xs ys : List β) (s : σ) :
    commits g (xs ++ ys) s = match xs.foldlM g s with
      | .error _ => commits g xs s
      | .ok s' => xs.length + commits g ys s' := by
  induction xs generalizing s with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.cons_append, commits, List.foldlM_cons]
    cases g s x with
    | error e => rfl
    | ok s' =>
      simp only [bind, Except.bind]
      rw [ih]
      cases xs.foldlM g s' <;> simp <;> omega

private theorem commits_pos (g : σ → β → Except ε σ) (xs : List β) (s : σ) (e : ε)
    (h : xs.foldlM g s = .error e) : 1 ≤ commits g xs s := by
  match xs with
  | [] => cases h
  | x :: xs => simp only [commits]; split <;> omega

/-- Records prepared by `slide` from a given state on, the queue included: when a group fails,
the whole queue has been launched already. -/
def slideReads (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β)
    (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β)) (s : σ) : Nat :=
  match _hr : refill weight grain most f (w - inFlight q) todo q with
  | (todo', []) => commits g (todo'.map f) s
  | (todo', (n, t) :: q') => match t.get.foldlM g s with
    | .error _ => n + inFlight q'
    | .ok s => n + slideReads w weight grain most f g todo' q' s
termination_by 2 * todo.length + q.length
decreasing_by
  have := refill_measure weight grain most f (w - inFlight q) todo q
  simp only [_hr, List.length_cons] at this
  omega

/-- Read-ahead bound: at most `w - 1` records are prepared beyond those the serial fold
prepares up to its first error. -/
theorem slideReads_le (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β)
    (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β)) (s : σ) (h : Fits w q) :
    slideReads w weight grain most f g todo q s ≤ commits g (results q ++ todo.map f) s + (w - 1) := by
  have fits := refill_fits w weight grain most f (w - inFlight q) todo q h (by have := h.2; omega)
  rw [slideReads, ← refill_results weight grain most f (w - inFlight q) todo q]
  split
  · rename_i todo' hr
    simp [hr, results]
  · rename_i todo' n t q' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := refill_measure weight grain most f (w - inFlight q) todo q
      simp only [hr, List.length_cons] at this
      omega
    rw [hr] at fits
    have tot := fits.2
    have hn := fits.1 (n, t) (by simp)
    rw [inFlight_cons] at tot
    dsimp only at tot hn
    simp only [hr, results, List.flatMap_cons, List.append_assoc]
    rw [commits_append]
    cases hf : t.get.foldlM g s with
    | error e => have := commits_pos g _ s e hf; dsimp only; omega
    | ok s' =>
      have ih := slideReads_le w weight grain most f g todo' q' s'
        ⟨fun j hj => fits.1 j (by simp [hj]), by omega⟩
      simp only [results] at ih
      rw [hn.1]
      exact Nat.le_trans (Nat.add_le_add_left ih _) (Nat.le_of_eq (Nat.add_assoc ..).symm)
termination_by 2 * todo.length + q.length

/-- Largest total charge of the results held at once over a whole run of `slide`, taken with
every launched record finished, just before each ordered commit. -/
def slidePeak (charge : β → Nat) (w : Nat) (weight : α → Nat) (grain most : Nat) (f : α → β)
    (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β)) (s : σ) : Nat :=
  match _hr : refill weight grain most f (w - inFlight q) todo q with
  | (todo', []) => ((todo'.map fun x => charge (f x)).max?).getD 0
  | (todo', (n, t) :: q') =>
    let held := ((results ((n, t) :: q')).map charge).sum
    match t.get.foldlM g s with
    | .error _ => held
    | .ok s => max held (slidePeak charge w weight grain most f g todo' q' s)
termination_by 2 * todo.length + q.length
decreasing_by
  have := refill_measure weight grain most f (w - inFlight q) todo q
  simp only [_hr, List.length_cons] at this
  omega

private theorem sum_cap (charge : β → Nat) (cap : Nat) (ys : List β) (h : ∀ y ∈ ys, charge y ≤ cap) :
    (ys.map charge).sum ≤ ys.length * cap := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h y (by simp)
    have := ih fun a ha => h a (by simp [ha])
    omega

/-- Storage bound: with every result charged at most `cap`, a run never holds more than
`w * cap` before ordered placement. With `charge := fun _ => 1` this bounds the records. -/
theorem slidePeak_le (charge : β → Nat) (cap w : Nat) (pos : 0 < w) (weight : α → Nat)
    (grain most : Nat) (f : α → β) (g : σ → β → Except ε σ) (todo : List α) (q : List (Flight β))
    (s : σ) (h : Fits w q) (bound : ∀ y ∈ results q ++ todo.map f, charge y ≤ cap) :
    slidePeak charge w weight grain most f g todo q s ≤ w * cap := by
  have fits := refill_fits w weight grain most f (w - inFlight q) todo q h (by have := h.2; omega)
  rw [slidePeak]
  rw [← refill_results weight grain most f (w - inFlight q) todo q] at bound
  split
  · rename_i todo' hr
    simp only [hr] at bound
    have one : cap ≤ w * cap := Nat.le_mul_of_pos_left cap pos
    cases hm : (todo'.map fun x => charge (f x)).max? with
    | none => simp
    | some m =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.max?_mem hm)
      exact Nat.le_trans (bound _ (by simp; exact Or.inr ⟨x, hx, rfl⟩)) one
  · rename_i todo' n t q' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := refill_measure weight grain most f (w - inFlight q) todo q
      simp only [hr, List.length_cons] at this
      omega
    rw [hr] at fits
    simp only [hr] at bound
    have held : ((results ((n, t) :: q')).map charge).sum ≤ w * cap :=
      Nat.le_trans (sum_cap charge cap _ fun y hy => bound y (List.mem_append_left _ hy))
        (Nat.mul_le_mul_right cap (by rw [fits.results_length]; exact fits.2))
    have tot := fits.2
    rw [inFlight_cons] at tot
    dsimp only at tot ⊢
    split
    · exact held
    · refine Nat.max_le.mpr ⟨held, ?_⟩
      refine slidePeak_le charge cap w pos weight grain most f g todo' q' _
        ⟨fun j hj => fits.1 j (by simp [hj]), by omega⟩ fun y hy => bound y ?_
      simp only [results, List.flatMap_cons, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hy
termination_by 2 * todo.length + q.length

/-- Records per task at most, so that a full window holds several tasks. -/
def groupMost (L : Limits) : Nat := min 8 (width L / 2)

/-- A task takes no further record once it holds this many codeword bytes. -/
def groupBytes : Nat := 2048

/-- Fewest codeword bytes in a tile-component for which tasks are spawned (about 1 ms). -/
def slideMinBytes : Nat := 4096

/-- Fewest codeword bytes per record on average. Smaller records cost more in thread
switches and shared reference counts than the other processors save. -/
def slideMinMean : Nat := 256

/-- Whether `n` coded records with `bytes` codeword bytes in all open a sliding window. -/
def worthSliding (L : Limits) (n bytes : Nat) : Bool :=
  4 ≤ width L && 2 ≤ n && slideMinBytes ≤ bytes && slideMinMean * n ≤ bytes

/-- Ordered fold of a tile-component's coded records: the sliding window when it is worth it,
otherwise the serial fold without tasks. -/
def foldSlide (L : Limits) (weight : α → Nat) (f : α → β) (g : σ → β → Except ε σ)
    (xs : List α) (s : σ) : Except ε σ :=
  if worthSliding L xs.length (xs.foldl (fun n x => n + weight x) 0) then
    slide (width L) weight groupBytes (groupMost L) f g xs [] s
  else xs.foldlM (fun s x => g s (f x)) s

/-- `foldSlide` is the serial fold on the whole `Except`, for either decision. -/
theorem foldSlide_eq (L : Limits) (weight : α → Nat) (f : α → β) (g : σ → β → Except ε σ)
    (xs : List α) (s : σ) :
    foldSlide L weight f g xs s = xs.foldlM (fun s x => g s (f x)) s := by
  unfold foldSlide
  split
  · rw [slide_eq]; simp [results, List.foldlM_map]
  · rfl

/-- Bounds of one tile-component's Tier-1 window (for the public resource totals, 8.2h3): at
most fifteen records prepared past the first error, and at most sixteen results, costing at
most `16 * cap`, held before ordered placement. The window respects both limits. -/
theorem foldSlide_bounds (L : Limits) (weight : α → Nat) (f : α → β) (g : σ → β → Except ε σ)
    (xs : List α) (s : σ) (charge : β → Nat) (cap : Nat) (bound : ∀ x ∈ xs, charge (f x) ≤ cap)
    (pos : 0 < width L) :
    let w := width L
    slideReads w weight groupBytes (groupMost L) f g xs [] s ≤ commits g (xs.map f) s + 15 ∧
      slidePeak (fun _ => 1) w weight groupBytes (groupMost L) f g xs [] s ≤ 16 ∧
      slidePeak charge w weight groupBytes (groupMost L) f g xs [] s ≤ 16 * cap ∧
      w ≤ L.tier1BatchSize ∧ w ≤ L.maxCodeBlocks ∧ w ≤ 16 := by
  intro w
  have hw : w ≤ 16 ∧ w ≤ L.tier1BatchSize ∧ w ≤ L.maxCodeBlocks := by
    show width L ≤ 16 ∧ width L ≤ _ ∧ width L ≤ _
    unfold width; omega
  have start : Fits w ([] : List (Flight β)) := ⟨by simp, by simp [inFlight]⟩
  have reads := slideReads_le w weight groupBytes (groupMost L) f g xs [] s start
  have count := slidePeak_le (fun _ => 1) 1 w pos weight groupBytes (groupMost L) f g xs [] s start
    (fun _ _ => Nat.le_refl _)
  have store := slidePeak_le charge cap w pos weight groupBytes (groupMost L) f g xs [] s start
    (by simpa [results] using bound)
  simp only [results, List.flatMap_nil, List.nil_append] at reads
  exact ⟨by omega, by omega, Nat.le_trans store (Nat.mul_le_mul_right cap hw.1), hw.2.1, hw.2.2, hw.1⟩

/-! ## Tile and tile-component reconstruction windows (task 8.3b) -/


/-- Tiles, and tile-components of one tile, reconstructed concurrently. A Tier-1 batch below
four keeps the whole decoder serial, as documented for `Limits.tier1BatchSize`. -/
def transformWidth (L : Limits) : Nat := if L.tier1BatchSize < 4 then 1 else 4

/-- Fewest samples, counted over all components, for which a tile gets a task of its own.
Creating and joining a task takes about 10 µs of processor time (task 9.16); a tile of 256 coded
samples takes several times that. -/
def tileTaskSamples : Nat := 256

/-- Fewest samples per component for a tile to get a task of its own. With fewer, almost all the
work is small objects, whose reference counts cost more once a task shares them between threads. -/
def tileTaskMean : Nat := 16

/-- Whether tiles of `comps` components with `samples` samples in all are worth one task each. -/
def worthTileTask (samples comps : Nat) : Bool :=
  max tileTaskSamples (comps * tileTaskMean) ≤ samples

/-- Fewest samples per component for which the components of a tile get tasks of their own. It is
higher than `tileTaskSamples` because small tiles already run side by side. -/
def compTaskSamples : Nat := 1024

/-- Spawn one task per item of a window of at most `w` items, join the whole window in order,
then start the next window. The first error in list order ends the traversal. -/
def windowMap (w : Nat) (pos : 0 < w) (f : α → Except ε β) (xs : List α) (acc : Array β) :
    Except ε (Array β) :=
  match xs with
  | [] => pure acc
  | x :: rest => do
    let jobs := ((x :: rest).take w).map fun y => Task.spawn fun _ => f y
    let acc ← jobs.foldlM (fun a t => a.push <$> t.get) acc
    windowMap w pos f ((x :: rest).drop w) acc
termination_by xs.length
decreasing_by simp; omega

/-- At most four reconstructions per window, and at least one. -/
theorem transformWidth_le (L : Limits) : 1 ≤ transformWidth L ∧ transformWidth L ≤ 4 := by
  unfold transformWidth; split <;> omega

private theorem push_fold (f : α → Except ε β) (xs : List α) (acc : Array β) :
    xs.foldlM (fun a y => a.push <$> f y) acc = (fun r => acc ++ r.toArray) <$> xs.mapM f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.mapM_cons]
    cases f x with
    | error e => rfl
    | ok b =>
      show xs.foldlM _ (acc.push b) = _
      rw [ih]
      cases xs.mapM f <;> simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

/-- The windowed map returns the serial `mapM` result or its first error. -/
theorem windowMap_eq (w : Nat) (pos : 0 < w) (f : α → Except ε β) (xs : List α) (acc : Array β) :
    windowMap w pos f xs acc = (fun r => acc ++ r.toArray) <$> xs.mapM f := by
  match xs with
  | [] => simp [windowMap]
  | x :: rest =>
    rw [windowMap, List.foldlM_map]
    change (List.foldlM (fun a y => a.push <$> f y) acc _ >>= _) = _
    rw [push_fold]
    conv => rhs; rw [← List.take_append_drop w (x :: rest), List.mapM_append]
    cases ((x :: rest).take w).mapM f with
    | error e => rfl
    | ok r =>
      show windowMap w pos f _ (acc ++ r.toArray) = _
      rw [windowMap_eq w pos f ((x :: rest).drop w)]
      cases ((x :: rest).drop w).mapM f <;>
        simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure, Array.append_assoc]
termination_by xs.length
decreasing_by simp; omega

/-! ### First item of a window on the calling thread (task 8.3d)

The caller would only wait for the first item, so it computes it itself: one task and one
blocked thread fewer per window, and none at all for a single item. -/

/-- Compute `x` here while `jobs` run, then join them in order. It stays out of line so that
the jobs, an argument, are launched before `f x` starts. -/
@[noinline] def joinAfter (f : α → Except ε β) (x : α) (jobs : List (Task (Except ε β)))
    (acc : Array β) : Except ε (Array β) := do
  let y ← f x
  jobs.foldlM (fun a t => a.push <$> t.get) (acc.push y)

/-- `windowMap` with the first item of each window on the calling thread. -/
def windowMapCaller (w : Nat) (pos : 0 < w) (f : α → Except ε β) (xs : List α) (acc : Array β) :
    Except ε (Array β) :=
  match xs with
  | [] => pure acc
  | x :: rest => do
    let acc ← joinAfter f x ((rest.take (w - 1)).map fun y => Task.spawn fun _ => f y) acc
    windowMapCaller w pos f (rest.drop (w - 1)) acc
termination_by xs.length
decreasing_by simp; omega

/-- The compiled decoder computes the first item of a window itself. The windows hold the
same items, so `windowCalls_le` and `windowMap_window` bound both schedules. -/
@[csimp] theorem windowMap_eq_caller : @windowMap = @windowMapCaller := by
  funext α β ε w pos f xs acc
  rw [windowMap_eq]
  induction hn : xs.length using Nat.strongRecOn generalizing xs acc with
  | _ n ih =>
    match xs with
    | [] => simp [windowMapCaller]
    | x :: rest =>
      rw [windowMapCaller]
      have ih' := fun a => ih _ (by simp at hn ⊢; omega) (rest.drop (w - 1)) a rfl
      simp only [joinAfter, List.foldlM_map, List.mapM_cons]
      conv => lhs; rw [← List.take_append_drop (w - 1) rest, List.mapM_append]
      cases f x with
      | error e => rfl
      | ok y =>
        show _ = (List.foldlM (fun a y => a.push <$> f y) (acc.push y) _ >>= _)
        rw [push_fold]
        cases (rest.take (w - 1)).mapM f with
        | error e => rfl
        | ok r =>
          show _ = windowMapCaller w pos f _ (acc.push y ++ r.toArray)
          rw [← ih']
          cases (rest.drop (w - 1)).mapM f <;>
            simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

/-- Tasks of one caller-first window: one fewer than its items. -/
theorem callerWindow_tasks (w : Nat) (pos : 0 < w) (f : α → Except ε β) (x : α) (rest : List α) :
    ((rest.take (w - 1)).map fun y => Task.spawn fun _ => f y).length + 1 =
      ((x :: rest).take w).length := by
  simp only [List.length_map, List.length_take, List.length_cons]; omega

/-- Map independent pure jobs with `transformWidth L` tasks in flight; serial below two. -/
def mapList (L : Limits) (f : α → Except ε β) (xs : List α) : Except ε (Array β) :=
  if h : 2 ≤ transformWidth L then windowMap (transformWidth L) (by omega) f xs #[]
  else List.toArray <$> xs.mapM f

/-- `mapList` is the serial list traversal for every width. -/
theorem mapList_eq (L : Limits) (f : α → Except ε β) (xs : List α) :
    mapList L f xs = List.toArray <$> xs.mapM f := by
  unfold mapList
  split
  · rw [windowMap_eq]; simp
  · rfl


private theorem map_drop (as : Array α) (f : Fin as.size → Except ε β) (i j : Nat)
    (inv : i + j = as.size) (bs : Array β) :
    Array.mapFinIdxM.map as (fun k _ h => f ⟨k, h⟩) i j inv bs =
      (fun r => bs ++ r.toArray) <$> ((List.finRange as.size).drop j).mapM f := by
  induction i generalizing j bs with
  | zero =>
    have : (List.finRange as.size).drop j = [] := by simp; omega
    simp [Array.mapFinIdxM.map, this]
  | succ i ih =>
    have lt : j < (List.finRange as.size).length := by simp; omega
    rw [List.drop_eq_getElem_cons lt, List.mapM_cons]
    simp only [Array.mapFinIdxM.map, List.getElem_finRange, Fin.cast_mk]
    cases f ⟨j, by omega⟩ with
    | error e => rfl
    | ok b =>
      show Array.mapFinIdxM.map as _ i (j + 1) _ (bs.push b) = _
      rw [ih]
      cases ((List.finRange as.size).drop (j + 1)).mapM f <;>
        simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

/-- `mapFinIdxM` over positions agrees with a list traversal of `Fin` indices. -/
theorem mapFinIdxM_eq (as : Array α) (n : Nat) (hn : as.size = n) (f : Fin n → Except ε β) :
    as.mapFinIdxM (fun i _ h => f ⟨i, hn ▸ h⟩) = List.toArray <$> (List.finRange n).mapM f := by
  subst hn
  unfold Array.mapFinIdxM
  rw [map_drop]
  simp


/-- Serial reference: each item is produced, then consumed, before the next item. -/
def interleave (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ) :
    List α → σ → τ → Except ε (σ × τ)
  | [], a, b => pure (a, b)
  | x :: xs, a, b => do
    let (y, a') ← prod a x
    let b' ← cons b y
    interleave prod cons xs a' b'

/-- Run the producer over a window, launching each product, and stop at its first error. -/
def produce (prod : σ → α → Except ε (β × σ)) (launch : β → δ) :
    List α → σ → List δ × σ × Option ε
  | [], a => ([], a, none)
  | x :: xs, a =>
    match prod a x with
    | .error e => ([], a, some e)
    | .ok (y, a') =>
      let d := launch y
      let r := produce prod launch xs a'
      (d :: r.1, r.2)

/-- Produce at most `w` items, then consume all launched items in order, then continue. -/
def pipeline (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (xs : List α) (a : σ) (b : τ) : Except ε (σ × τ) :=
  match xs with
  | [] => pure (a, b)
  | x :: rest =>
    let r := produce prod launch ((x :: rest).take w) a
    do
      let b' ← r.1.foldlM consume b
      match r.2.2 with
      | some e => throw e
      | none => pipeline w pos prod launch consume ((x :: rest).drop w) r.2.1 b'
termination_by xs.length
decreasing_by simp; omega

private theorem interleave_append (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ)
    (xs ys : List α) (a : σ) (b : τ) :
    interleave prod cons (xs ++ ys) a b =
      interleave prod cons xs a b >>= fun (a', b') => interleave prod cons ys a' b' := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, interleave]
    cases prod a x with
    | error e => rfl
    | ok p =>
      obtain ⟨y, a'⟩ := p
      simp only [bind, Except.bind]
      cases cons b y with
      | error e => rfl
      | ok b' => exact ih a' b'

private theorem produce_spec (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    interleave prod cons xs a b =
      (let r := produce prod launch xs a
      do
        let b' ← r.1.foldlM consume b
        match r.2.2 with
        | some e => throw e
        | none => pure (r.2.1, b')) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [interleave, produce]
    cases prod a x with
    | error e => rfl
    | ok p =>
      obtain ⟨y, a'⟩ := p
      simp only [List.foldlM_cons, hc, bind, Except.bind]
      cases cons b y with
      | error e => rfl
      | ok b' => exact ih a' b'

/-- Windowed launching with ordered consumption equals the serial interleaving, including
its first error, whenever consuming a launched item is consuming the item itself. -/
theorem pipeline_eq (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    pipeline w pos prod launch consume xs a b = interleave prod cons xs a b := by
  match xs with
  | [] => rw [pipeline]; rfl
  | x :: rest =>
    rw [pipeline, ← List.take_append_drop w (x :: rest), interleave_append,
      produce_spec prod launch consume cons hc]
    simp only [List.take_append_drop]
    cases (((produce prod launch ((x :: rest).take w) a).1).foldlM consume b) with
    | error e => rfl
    | ok b' =>
      show (match (produce prod launch ((x :: rest).take w) a).2.2 with
        | some e => throw e
        | none => _) = (match (produce prod launch ((x :: rest).take w) a).2.2 with
        | some e => throw e
        | none => pure _) >>= _
      cases (produce prod launch ((x :: rest).take w) a).2.2 with
      | some e => rfl
      | none => exact pipeline_eq w pos prod launch consume cons hc _ _ b'
termination_by xs.length
decreasing_by simp; omega

/-! ### Sliding tile window (task 8.3d)

`pipeline` reads the next four tiles only after it has placed the previous four. `slideTiles`
reads one more tile after each ordered placement. A producer error waits until every tile read
before it has been placed, as in the serial loop. -/

/-- Run the producer until `room` more items are launched, stopping at its first error. -/
def fill (prod : σ → α → Except ε (β × σ)) (launch : β → δ) :
    Nat → List α → σ → List δ → List α × σ × List δ × Option ε
  | 0, todo, a, q => (todo, a, q, none)
  | _ + 1, [], a, q => ([], a, q, none)
  | n + 1, x :: xs, a, q => match prod a x with
    | .error e => ([], a, q, some e)
    | .ok (y, a') => fill prod launch n xs a' (q ++ [launch y])

private theorem fill_measure (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) :
    2 * (fill prod launch n todo a q).1.length + (fill prod launch n todo a q).2.2.1.length ≤
      2 * todo.length + q.length := by
  fun_induction fill prod launch n todo a q <;> simp_all <;> omega

/-- `fill`, unless the producer has failed already. -/
def topUp (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (todo : List α) (a : σ)
    (q : List δ) (e : Option ε) : List α × σ × List δ × Option ε :=
  match e with
  | none => fill prod launch (w - q.length) todo a q
  | some e => ([], a, q, some e)

private theorem topUp_measure (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (todo : List α) (a : σ) (q : List δ) (e : Option ε) :
    2 * (topUp w prod launch todo a q e).1.length + (topUp w prod launch todo a q e).2.2.1.length ≤
      2 * todo.length + q.length := by
  unfold topUp
  split
  · exact fill_measure ..
  · simp

/-- Top the window up, consume the oldest item, repeat. -/
def slideTiles (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) :
    Except ε (σ × τ) :=
  match _hr : topUp w prod launch todo a q e with
  | (_, _, [], some e) => throw e
  | (_, a', [], none) => pure (a', b)
  | (todo', a', d :: q', e') => do
    let b ← consume b d
    slideTiles w prod launch consume todo' a' q' e' b
termination_by 2 * todo.length + q.length
decreasing_by
  have := topUp_measure w prod launch todo a q e
  simp only [_hr, List.length_cons] at this
  omega

/-- What remains to be done from a state, serially: the launched items, then the producer's
error if it has failed, else the interleaving of the items not yet read. -/
private def remaining (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) :
    Except ε (σ × τ) :=
  q.foldlM consume b >>= fun b => match e with
    | some e => throw e
    | none => interleave prod cons todo a b

private theorem fill_remaining (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (n : Nat) (todo : List α) (a : σ) (q : List δ)
    (b : τ) :
    let r := fill prod launch n todo a q
    remaining prod consume cons r.1 r.2.1 r.2.2.1 r.2.2.2 b =
      remaining prod consume cons todo a q none b := by
  fun_induction fill prod launch n todo a q with
  | case1 => rfl
  | case2 => rfl
  | case3 n x xs a q e h => simp only [remaining, interleave, h]; rfl
  | case4 n x xs a q y a' h ih =>
    dsimp only at ih ⊢
    rw [ih]
    simp only [remaining, interleave, h, List.foldlM_append, bind_assoc, List.foldlM_cons,
      List.foldlM_nil, hc, bind_pure]
    rfl

private theorem fill_stops (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) (pos : 0 < n)
    (h : (fill prod launch n todo a q).2.2.1 = []) : (fill prod launch n todo a q).1 = [] := by
  have grow : ∀ n todo a q, (fill prod launch n todo a q).2.2.1 = [] → q = [] := by
    intro n todo a q h
    fun_induction fill prod launch n todo a q <;> simp_all
  match n, todo with
  | n + 1, [] => rfl
  | n + 1, x :: xs =>
    simp only [fill] at h ⊢
    split at h
    · rfl
    · have := grow _ _ _ _ h; simp at this

private theorem slideTiles_remaining (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (todo : List α) (a : σ) (q : List δ)
    (e : Option ε) (b : τ) :
    slideTiles w prod launch consume todo a q e b = remaining prod consume cons todo a q e b := by
  have same : (let r := topUp w prod launch todo a q e
      remaining prod consume cons r.1 r.2.1 r.2.2.1 r.2.2.2 b) =
      remaining prod consume cons todo a q e b := by
    cases e with
    | none => exact fill_remaining prod launch consume cons hc _ todo a q b
    | some e => rfl
  have stop : (topUp w prod launch todo a q e).2.2.1 = [] → (topUp w prod launch todo a q e).1 = [] := by
    cases e with
    | none =>
      intro h
      by_cases hq : q = []
      · subst hq; exact fill_stops prod launch _ todo a [] (by simpa using pos) h
      · have grow : ∀ n todo a q, (fill prod launch n todo a q).2.2.1 = [] → q = [] := by
          intro n todo a q h
          fun_induction fill prod launch n todo a q <;> simp_all
        exact absurd (grow _ _ _ _ h) hq
    | some e => intro _; rfl
  rw [slideTiles, ← same]
  split
  · rename_i hr; simp only [hr]; rfl
  · rename_i hr
    rw [hr] at stop
    have := stop rfl
    dsimp only at this
    subst this
    simp only [hr]; rfl
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, remaining, List.foldlM_cons, bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    rw [slideTiles_remaining w pos prod launch consume cons hc todo' a' q' e' b]
    rfl
termination_by 2 * todo.length + q.length

/-- The sliding window equals the serial interleaving, including its first error. -/
theorem slideTiles_eq (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    slideTiles w prod launch consume xs a [] none b = interleave prod cons xs a b := by
  rw [slideTiles_remaining w pos prod launch consume cons hc]; rfl

/-- `slideTiles` from the empty window, with the arguments of `pipeline`. -/
def pipelineSlide (w : Nat) (_pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (xs : List α) (a : σ) (b : τ) : Except ε (σ × τ) :=
  slideTiles w prod launch consume xs a [] none b

/-- The compiled decoder slides the tile window; the result is that of `pipeline`. -/
@[csimp] theorem pipeline_eq_slide : @pipeline = @pipelineSlide := by
  funext σ τ α β δ ε w pos prod launch consume xs a b
  rw [pipelineSlide, slideTiles_eq w pos prod launch consume (fun b y => consume b (launch y))
    (fun _ _ => rfl), pipeline_eq w pos prod launch consume (fun b y => consume b (launch y))
    (fun _ _ => rfl)]

/-- A `for` loop whose state encodes a producer and a consumer state, and whose body
produces then consumes one item, is the serial interleaving. -/
theorem forIn_interleave {S : Type} (prod : σ → α → Except ε (β × σ))
    (cons : τ → β → Except ε τ) (enc : σ → τ → S) (body : α → S → Except ε (ForInStep S))
    (hstep : ∀ x a b, body x (enc a b) = (do
      let (y, a') ← prod a x
      let b' ← cons b y
      pure (.yield (enc a' b'))))
    (xs : List α) (a : σ) (b : τ) :
    forIn xs (enc a b) body = (fun r => enc r.1 r.2) <$> interleave prod cons xs a b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, hstep, interleave]
    cases prod a x with
    | error e => rfl
    | ok p =>
      obtain ⟨y, a'⟩ := p
      simp only [bind, Except.bind]
      cases cons b y with
      | error e => rfl
      | ok b' => exact ih a' b'


/-! ## Speculation and storage bounds of the reconstruction windows (task 8.3b) -/

/-- Calls of `f` made by the serial `mapM`: every item up to and including the first error. -/
def serialCalls (f : α → Except ε β) : List α → Nat
  | [] => 0
  | x :: xs => match f x with
    | .error _ => 1
    | .ok _ => serialCalls f xs + 1

/-- Calls of `f` made by `windowMap`: every item of each window it reaches. -/
def windowCalls (w : Nat) (pos : 0 < w) (f : α → Except ε β) (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => match ((x :: rest).take w).mapM f with
    | .error _ => ((x :: rest).take w).length
    | .ok _ => ((x :: rest).take w).length + windowCalls w pos f ((x :: rest).drop w)
termination_by xs.length
decreasing_by simp; omega

private theorem serialCalls_append (f : α → Except ε β) (xs ys : List α) :
    serialCalls f (xs ++ ys) = match xs.mapM f with
      | .error _ => serialCalls f xs
      | .ok _ => xs.length + serialCalls f ys := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.cons_append, serialCalls, List.mapM_cons]
    cases hf : f x with
    | error e => simp [bind, Except.bind]
    | ok b =>
      simp only [bind, Except.bind, pure, Except.pure]
      rw [ih]
      cases xs.mapM f <;> simp <;> omega

private theorem serialCalls_pos (f : α → Except ε β) (xs : List α) (e : ε)
    (h : xs.mapM f = .error e) : 1 ≤ serialCalls f xs := by
  match xs with
  | [] => simp at h; cases h
  | x :: xs =>
    simp only [serialCalls]
    split <;> omega

/-- Speculative component work: the windowed map evaluates at most `w - 1` items beyond
those the serial traversal evaluates (the first error included), and never more items
than the input holds. -/
theorem windowCalls_le (w : Nat) (pos : 0 < w) (f : α → Except ε β) (xs : List α) :
    windowCalls w pos f xs ≤ serialCalls f xs + (w - 1) ∧ windowCalls w pos f xs ≤ xs.length := by
  match xs with
  | [] => simp [windowCalls, serialCalls]
  | x :: rest =>
    rw [windowCalls]
    have split := serialCalls_append f ((x :: rest).take w) ((x :: rest).drop w)
    rw [List.take_append_drop] at split
    have tl : ((x :: rest).take w).length ≤ w := List.length_take_le _ _
    have tl' := List.length_take_le' w (x :: rest)
    cases hm : ((x :: rest).take w).mapM f with
    | error e =>
      rw [hm] at split
      have := serialCalls_pos f _ e hm
      simp only at split ⊢
      omega
    | ok r =>
      rw [hm] at split
      simp only at split ⊢
      have ih := windowCalls_le w pos f ((x :: rest).drop w)
      have dl : ((x :: rest).drop w).length + ((x :: rest).take w).length = (x :: rest).length := by
        simp; omega
      omega
termination_by xs.length
decreasing_by simp; omega

/-- One component window: the actual tasks number `min w n`, and the results held before
ordered placement cost at most `w * cap` when each costs at most `cap`. -/
theorem windowMap_window (w : Nat) (f : α → Except ε β) (charge : Except ε β → Nat) (cap : Nat)
    (xs : List α) (bound : ∀ x ∈ xs, charge (f x) ≤ cap) :
    let jobs := (xs.take w).map fun y => Task.spawn fun _ => f y
    jobs.length = min w xs.length ∧ ((jobs.map (·.get)).map charge).sum ≤ w * cap := by
  have sumBound (ys : List α) (h : ∀ x ∈ ys, charge (f x) ≤ cap) :
      (ys.map (fun x => charge (f x))).sum ≤ ys.length * cap := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h x (by simp)
      have := ih (fun a ha => h a (by simp [ha]))
      omega
  refine ⟨by simp, ?_⟩
  simp only [List.map_map]
  exact Nat.le_trans (sumBound _ (fun x hx => bound x (List.mem_of_mem_take hx)))
    (Nat.mul_le_mul_right cap (List.length_take_le _ _))

/-- Items whose product the serial interleaving reaches, i.e. tiles whose packets are read
and whose reconstruction starts, up to the first producer or consumer error. -/
def serialLaunches (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ) :
    List α → σ → τ → Nat
  | [], _, _ => 0
  | x :: xs, a, b => match prod a x with
    | .error _ => 0
    | .ok (y, a') => match cons b y with
      | .error _ => 1
      | .ok b' => serialLaunches prod cons xs a' b' + 1

/-- Items launched by `pipeline`: every successful product of each window it reaches. -/
def pipelineLaunches (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (xs : List α) (a : σ) (b : τ) : Nat :=
  match xs with
  | [] => 0
  | x :: rest =>
    let r := produce prod launch ((x :: rest).take w) a
    match r.1.foldlM consume b, r.2.2 with
    | .ok b', none => r.1.length + pipelineLaunches w pos prod launch consume ((x :: rest).drop w) r.2.1 b'
    | _, _ => r.1.length
termination_by xs.length
decreasing_by simp; omega

private theorem produce_length (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (xs : List α)
    (a : σ) : (produce prod launch xs a).1.length ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [produce]
  | cons x xs ih =>
    simp only [produce]
    split
    · simp
    · simp only [List.length_cons]; have := ih ‹_›; omega

/-- Tiles read ahead: one window holds at most `min w n` launched reconstructions, whose
retained results cost at most `w * cap` when each costs at most `cap`. -/
theorem produce_window (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (charge : δ → Nat) (cap : Nat) (bound : ∀ y, charge (launch y) ≤ cap) (xs : List α) (a : σ) :
    let r := produce prod launch (xs.take w) a
    r.1.length ≤ min w xs.length ∧ (r.1.map charge).sum ≤ w * cap := by
  have each (ys : List α) (a : σ) :
      ((produce prod launch ys a).1.map charge).sum ≤ ys.length * cap := by
    induction ys generalizing a with
    | nil => simp [produce]
    | cons x ys ih =>
      simp only [produce]
      split
      · simp
      · next y a' _ =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := bound y
        have := ih a'
        omega
  have hl := produce_length prod launch (xs.take w) a
  refine ⟨by simp at hl ⊢; omega, ?_⟩
  exact Nat.le_trans (each _ a) (Nat.mul_le_mul_right cap (List.length_take_le _ _))

private theorem launches_append (prod : σ → α → Except ε (β × σ)) (cons : τ → β → Except ε τ)
    (xs ys : List α) (a a' : σ) (b b' : τ) (h : interleave prod cons xs a b = .ok (a', b')) :
    serialLaunches prod cons (xs ++ ys) a b = xs.length + serialLaunches prod cons ys a' b' := by
  induction xs generalizing a b with
  | nil => cases h; simp
  | cons x xs ih =>
    simp only [interleave] at h
    simp only [List.cons_append, serialLaunches, List.length_cons]
    cases hp : prod a x with
    | error e => rw [hp] at h; cases h
    | ok p =>
      obtain ⟨y, a₁⟩ := p
      rw [hp] at h
      simp only [bind, Except.bind] at h
      cases hc : cons b y with
      | error e => rw [hc] at h; cases h
      | ok b₁ =>
        rw [hc] at h
        simp only [hc] at h ⊢
        rw [ih a₁ b₁ h]
        omega

private theorem launch_pos (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (cons : τ → β → Except ε τ) (xs : List α) (a : σ) (b : τ)
    (h : (produce prod launch (xs.take w) a).1 ≠ []) : 1 ≤ serialLaunches prod cons xs a b := by
  match xs, w, pos with
  | [], _, _ => simp [produce] at h
  | x :: rest, w + 1, _ =>
    simp only [List.take_succ_cons, produce] at h
    simp only [serialLaunches]
    split at h
    · simp at h
    · split <;> omega

/-- Speculative tile work: the pipeline launches at most `w - 1` reconstructions beyond
those the serial loop starts before its first error, and never more than the grid holds. -/
theorem pipelineLaunches_le (w : Nat) (pos : 0 < w) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    pipelineLaunches w pos prod launch consume xs a b ≤ serialLaunches prod cons xs a b + (w - 1) := by
  match xs with
  | [] => simp [pipelineLaunches, serialLaunches]
  | x :: rest =>
    rw [pipelineLaunches]
    have hl := produce_length prod launch ((x :: rest).take w) a
    have tl : ((x :: rest).take w).length ≤ w := List.length_take_le _ _
    have spec := produce_spec prod launch consume cons hc ((x :: rest).take w) a b
    generalize hr : produce prod launch ((x :: rest).take w) a = r at spec hl
    obtain ⟨ds, a', e?⟩ := r
    simp only at spec hl ⊢
    have stop : ds.length ≤ serialLaunches prod cons (x :: rest) a b + (w - 1) := by
      by_cases hd : ds = []
      · simp [hd]
      · have := launch_pos w pos prod launch cons (x :: rest) a b (by rw [hr]; exact hd)
        omega
    cases hf : ds.foldlM consume b with
    | error e => simpa using stop
    | ok b' =>
      cases e? with
      | some e => simpa using stop
      | none =>
        simp only
        rw [hf] at spec
        have app := launches_append prod cons ((x :: rest).take w) ((x :: rest).drop w) a a' b b' spec
        rw [List.take_append_drop] at app
        have ih := pipelineLaunches_le w pos prod launch consume cons hc ((x :: rest).drop w) a' b'
        omega
termination_by xs.length
decreasing_by simp; omega

/-! ## Speculation and storage bounds of the sliding tile window (task 8.3d) -/

/-- Items launched by `slideTiles` from a state on, the queue included. -/
def slideLaunches (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) : Nat :=
  match _hr : topUp w prod launch todo a q e with
  | (_, _, [], _) => 0
  | (todo', a', d :: q', e') => match consume b d with
    | .error _ => q'.length + 1
    | .ok b => slideLaunches w prod launch consume todo' a' q' e' b + 1
termination_by 2 * todo.length + q.length
decreasing_by
  have := topUp_measure w prod launch todo a q e
  simp only [_hr, List.length_cons] at this
  omega

/-- Launches of the serial loop from a state on: the queue up to its first consumer error,
then `serialLaunches` unless the producer has failed. -/
private def restLaunches (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (todo : List α) (a : σ) (e : Option ε) : List δ → τ → Nat
  | [], b => match e with
    | some _ => 0
    | none => serialLaunches prod cons todo a b
  | d :: q, b => match consume b d with
    | .error _ => 1
    | .ok b => restLaunches prod consume cons todo a e q b + 1

private theorem rest_error (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (x : α) (xs : List α) (a : σ) (e : ε) (h : prod a x = .error e)
    (q : List δ) (b : τ) : restLaunches prod consume cons [] a (some e) q b =
      restLaunches prod consume cons (x :: xs) a none q b := by
  induction q generalizing b with
  | nil => simp [restLaunches, serialLaunches, h]
  | cons d q ih => simp only [restLaunches, ih]

private theorem rest_failed (prod : σ → α → Except ε (β × σ)) (consume : τ → δ → Except ε τ)
    (cons : τ → β → Except ε τ) (todo : List α) (a : σ) (e : ε) (q : List δ) (b : τ) :
    restLaunches prod consume cons [] a (some e) q b =
      restLaunches prod consume cons todo a (some e) q b := by
  induction q generalizing b with
  | nil => rfl
  | cons d q ih => simp only [restLaunches, ih]

private theorem rest_snoc (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (x : α) (xs : List α) (a a' : σ) (y : β)
    (h : prod a x = .ok (y, a')) (q : List δ) (b : τ) :
    restLaunches prod consume cons xs a' none (q ++ [launch y]) b =
      restLaunches prod consume cons (x :: xs) a none q b := by
  induction q generalizing b with
  | nil => simp only [List.nil_append, restLaunches, serialLaunches, h, hc]
  | cons d q ih => simp only [List.cons_append, restLaunches, ih]

private theorem fill_rest (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (n : Nat) (todo : List α) (a : σ) (q : List δ)
    (b : τ) :
    let r := fill prod launch n todo a q
    restLaunches prod consume cons r.1 r.2.1 r.2.2.2 r.2.2.1 b =
      restLaunches prod consume cons todo a none q b := by
  fun_induction fill prod launch n todo a q with
  | case1 => rfl
  | case2 => rfl
  | case3 n x xs a q e h => exact rest_error prod consume cons x xs a e h q b
  | case4 n x xs a q y a' h ih =>
    exact Eq.trans ih (rest_snoc prod launch consume cons hc x xs a a' y h q b)

private theorem fill_length (prod : σ → α → Except ε (β × σ)) (launch : β → δ) (n : Nat)
    (todo : List α) (a : σ) (q : List δ) :
    (fill prod launch n todo a q).2.2.1.length ≤ q.length + n := by
  fun_induction fill prod launch n todo a q <;> simp_all <;> omega

private theorem topUp_length (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (todo : List α) (a : σ) (q : List δ) (e : Option ε) (h : q.length ≤ w) :
    (topUp w prod launch todo a q e).2.2.1.length ≤ w := by
  unfold topUp
  split
  · have := fill_length prod launch (w - q.length) todo a q; omega
  · exact h

private theorem slideLaunches_rest (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (todo : List α) (a : σ) (q : List δ)
    (e : Option ε) (b : τ) (h : q.length ≤ w) :
    slideLaunches w prod launch consume todo a q e b ≤
      restLaunches prod consume cons todo a e q b + (w - 1) := by
  have same : (let r := topUp w prod launch todo a q e
      restLaunches prod consume cons r.1 r.2.1 r.2.2.2 r.2.2.1 b) =
      restLaunches prod consume cons todo a e q b := by
    cases e with
    | none => exact fill_rest prod launch consume cons hc _ todo a q b
    | some e => exact rest_failed prod consume cons todo a e q b
  have len := topUp_length w prod launch todo a q e h
  rw [slideLaunches, ← same]
  split
  · omega
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr, List.length_cons] at len
    simp only [hr, restLaunches]
    cases consume b d with
    | error e => dsimp only; omega
    | ok b =>
      have := slideLaunches_rest w prod launch consume cons hc todo' a' q' e' b (by omega)
      dsimp only
      omega
termination_by 2 * todo.length + q.length

/-- Read-ahead bound of the sliding tile window: at most `w - 1` items are launched beyond
those the serial loop starts before its first error. -/
theorem slideLaunches_le (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (cons : τ → β → Except ε τ)
    (hc : ∀ b y, consume b (launch y) = cons b y) (xs : List α) (a : σ) (b : τ) :
    slideLaunches w prod launch consume xs a [] none b ≤ serialLaunches prod cons xs a b + (w - 1) :=
  slideLaunches_rest w prod launch consume cons hc xs a [] none b (Nat.zero_le _)

/-- Largest total charge of the launched items held at once over a run of `slideTiles`. -/
def tilesPeak (charge : δ → Nat) (w : Nat) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (consume : τ → δ → Except ε τ) (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) : Nat :=
  match _hr : topUp w prod launch todo a q e with
  | (_, _, [], _) => 0
  | (todo', a', d :: q', e') =>
    let held := ((d :: q').map charge).sum
    match consume b d with
    | .error _ => held
    | .ok b => max held (tilesPeak charge w prod launch consume todo' a' q' e' b)
termination_by 2 * todo.length + q.length
decreasing_by
  have := topUp_measure w prod launch todo a q e
  simp only [_hr, List.length_cons] at this
  omega

private theorem fill_all (P : δ → Prop) (prod : σ → α → Except ε (β × σ)) (launch : β → δ)
    (hl : ∀ y, P (launch y)) (n : Nat) (todo : List α) (a : σ) (q : List δ) (h : ∀ d ∈ q, P d) :
    ∀ d ∈ (fill prod launch n todo a q).2.2.1, P d := by
  fun_induction fill prod launch n todo a q with
  | case1 => exact h
  | case2 => exact h
  | case3 => exact h
  | case4 n x xs a q y a' hp ih =>
    refine ih fun d hd => ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact h d hd
    · obtain rfl := List.mem_singleton.mp hd; exact hl y

/-- Storage bound of the sliding tile window: at most `w * cap` is held at any time when each
launched item costs at most `cap`. With `charge := fun _ => 1` this bounds the tiles in flight. -/
theorem tilesPeak_le (charge : δ → Nat) (cap w : Nat) (prod : σ → α → Except ε (β × σ))
    (launch : β → δ) (consume : τ → δ → Except ε τ) (bound : ∀ y, charge (launch y) ≤ cap)
    (todo : List α) (a : σ) (q : List δ) (e : Option ε) (b : τ) (h : q.length ≤ w)
    (hq : ∀ d ∈ q, charge d ≤ cap) :
    tilesPeak charge w prod launch consume todo a q e b ≤ w * cap := by
  have len := topUp_length w prod launch todo a q e h
  have all : ∀ d ∈ (topUp w prod launch todo a q e).2.2.1, charge d ≤ cap := by
    unfold topUp
    split
    · exact fill_all (charge · ≤ cap) prod launch bound _ _ _ _ hq
    · exact hq
  rw [tilesPeak]
  split
  · exact Nat.zero_le _
  · rename_i todo' a' d q' e' hr
    have lt : 2 * todo'.length + q'.length < 2 * todo.length + q.length := by
      have := topUp_measure w prod launch todo a q e
      simp only [hr, List.length_cons] at this
      omega
    simp only [hr] at len all
    have held := Nat.le_trans (sum_cap charge cap _ all) (Nat.mul_le_mul_right cap len)
    dsimp only
    split
    · exact held
    · refine Nat.max_le.mpr ⟨held, ?_⟩
      exact tilesPeak_le charge cap w prod launch consume bound todo' a' q' e' _
        (by simp only [List.length_cons] at len; omega) fun d hd => all d (by simp [hd])
termination_by 2 * todo.length + q.length

end JPEG2000.Parallel
