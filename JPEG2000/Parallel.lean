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

/-! ## Tile and tile-component reconstruction windows (task 8.3b) -/


/-- Tiles, and tile-components of one tile, reconstructed concurrently. A Tier-1 batch below
four keeps the whole decoder serial, as documented for `Limits.tier1BatchSize`. -/
def transformWidth (L : Limits) : Nat := if L.tier1BatchSize < 4 then 1 else 4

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

/-- Map independent pure jobs with `transformWidth L` tasks in flight; serial below two. -/
def mapList (L : Limits) (f : α → Except ε β) (xs : List α) : Except ε (Array β) :=
  if h : 2 ≤ transformWidth L then windowMap (transformWidth L) (by omega) f xs #[]
  else List.toArray <$> xs.mapM f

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

end JPEG2000.Parallel
