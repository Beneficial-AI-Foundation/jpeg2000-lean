import JPEG2000.ProgressionIndex

/-!
# Long `POC` lists: volumes that add no packet cost nothing
(Plan.md §3 rule 3, §8.7, §5.2 "Tier-2"; T.800 A.6.6, B.9, B.12.1.1–B.12.1.5, B.12.2)

Task 9.21. `Limits.maxPackets` bounds the volumes of one tile (`Progression.iterationWork`), not of
the image, and a main-header `POC` list applies to every tile. A list of 4096 entries that repeat one
volume was therefore replayed for each of up to 65535 tiles.

All volumes start at layer 0. So at a resolution `r` of a component `i` (a *cell*) the volumes
`0 … j - 1` have sent exactly the layers below one bound, `reach`, and volume `j` sends the layers
from there to its own end, or nothing. This depends on the main header alone. A `Track` holds, for a
cell, the volumes that send something with their first new layer, and the factor of the cell in
`iterationWork`. A `Plan` holds the tracks of all cells and is built once for the image. A tile then

* finds its cells with precincts (`cells`), as it did before;
* gets its packet budget as one product per cell (`trackWork`); and
* sorts the new layers of its cells by volume and sends them (`forSegs`). Every volume it visits
  sends a packet, and no packet is tested against earlier volumes.

`Plan.route` chooses the method. Lists of up to `smallPoc` entries keep the index of task 9.8. A tile
with its own `POC` list, which the plan does not fit, evaluates its tracks itself if that is cheap,
and a tile with another number of layers uses the plan with a new budget.

`Plan.route_work` and `Plan.route_forPackets` prove the budget and the iteration equal to
`iterationWork` and `forPackets`, for every plan, layout, order, `POC` list and callback, including
the first error of the callback.
-/

namespace JPEG2000.Progression

open JPEG2000 JPEG2000.Header JPEG2000.Marker JPEG2000.TilePart JPEG2000.Tier2.Geometry

/-- What a `POC` list does at one resolution of one component. -/
structure Track where
  /-- `Σ (j + 1) · min(LYEpoc, L)` over the volumes `j` with this resolution and component. -/
  weight : Nat
  /-- The volumes `j` that reach a new layer here, ascending, each as `j · 2^16 + l` with `l` its
  first new layer. `L` does not count here: `trackSegs` leaves out what starts at `L` or above. -/
  adds : Array Nat
  deriving Inhabited

/-- Whether a `POC` entry has resolution `r` of component `i`. -/
@[inline] def inBox (csiz : Nat) (e : PocEntry) (r i : Nat) : Bool :=
  e.resStart.toNat ≤ r && r < e.resEnd.toNat && e.compStart.toNat ≤ i && i < e.compEnd csiz

/-- The entries `j … j + n - 1` of a `POC` list at resolution `r` of component `i`, after volumes
that reached layer `m`. -/
def trackLoop (csiz layers : Nat) (poc : Array PocEntry) (r i : Nat) :
    (n j m w : Nat) → Array Nat → Track
  | 0, _, _, w, adds => ⟨w, adds⟩
  | n + 1, j, m, w, adds =>
    let e := poc.getD j default
    if inBox csiz e r i then
      let le := e.layerEnd.toNat
      let w := w + (j + 1) * min le layers
      if m < le then trackLoop csiz layers poc r i n (j + 1) le w (adds.push (j * 65536 + m))
      else trackLoop csiz layers poc r i n (j + 1) m w adds
    else trackLoop csiz layers poc r i n (j + 1) m w adds

/-- One pass over a `POC` list for resolution `r` of component `i`. -/
def track (csiz layers : Nat) (poc : Array PocEntry) (r i : Nat) : Track :=
  trackLoop csiz layers poc r i poc.size 0 0 0 #[]

/-- The tracks of one `POC` list, evaluated once for the image. The field `ok` makes every plan
safe to use: the key decides whether it is used, never what comes out. -/
structure Plan where
  /-- The list. -/
  poc : Array PocEntry
  /-- `Csiz`. -/
  csiz : Nat
  /-- Number of layers. -/
  layers : Nat
  /-- The track of resolution `r` of component `i` at `[r][i]`. -/
  table : Array (Array Track)
  /-- Every entry is the track of the list. -/
  ok : ∀ (r i : Nat) (t : Track), table[r]?.bind (·[i]?) = some t → t = track csiz layers poc r i

/-- The plan without a table. -/
def Plan.none : Plan := ⟨#[], 0, 0, #[], by simp⟩

instance : Inhabited Plan := ⟨Plan.none⟩

/-- Evaluates all tracks for the resolutions `0 … levels`. -/
def Plan.make (poc : Array PocEntry) (csiz layers levels : Nat) : Plan :=
  ⟨poc, csiz, layers,
    (Array.range (levels + 1)).map fun r => (Array.range csiz).map fun i => track csiz layers poc r i,
    by
      intro r i t h
      by_cases hr : r < levels + 1 <;> by_cases hi : i < csiz <;> simp_all⟩

/-- Lists of at most this many entries use the index of task 9.8 alone. -/
def smallPoc : Nat := 8

/-- The plan of the main header. It is built only for long lists, when its size is in proportion
to the number of tiles. -/
def Plan.ofHeader (h : Header) : Plan :=
  let c := h.defaults
  if c.poc.size ≤ smallPoc then .none
  else
    let levels := c.comps.foldl (fun a p => max a p.levels) 0
    if c.poc.size * (c.comps.size * (levels + 1)) ≤ min (1 <<< 23) (numTiles h.siz <<< 16) then
      .make c.poc c.comps.size c.layers levels
    else .none

/-- Whether the plan is for this list. A tile without its own `POC` shares the object of the main
header, so that the comparison is one of pointers. -/
def Plan.fits (P : Plan) (csiz : Nat) (poc : Array PocEntry) : Bool :=
  P.csiz == csiz && withPtrEq P.poc poc (fun _ => decide (P.poc = poc)) (fun h => by simp [h])

/-- A resolution of a component with precincts in the tile. -/
structure Cell where
  /-- Resolution level. -/
  res : Nat
  /-- Component index. -/
  comp : Nat
  /-- Number of precincts, not 0. -/
  count : Nat

/-- The cells of a tile, resolutions first. -/
def cells (g : Layout) : List Cell :=
  (List.range (g.maxLevels + 1)).flatMap fun r =>
    (List.range g.numComps).filterMap fun i =>
      let k := g.numPrecincts i r
      if k = 0 then none else some ⟨r, i, k⟩

/-- New layers of one resolution of one component in one volume. -/
structure Seg where
  /-- Index of the volume. -/
  vol : Nat
  /-- First new layer. -/
  first : Nat
  /-- The resolution and component. -/
  cell : Cell

/-- Runs of equal keys. -/
def group (key : Seg → Nat) (xs : List Seg) : List (Nat × List Seg) :=
  xs.foldr (fun s gs => match gs with
    | (k, ys) :: rest => if key s = k then (k, s :: ys) :: rest else (key s, [s]) :: gs
    | [] => [(key s, [s])]) []

section
variable {m : Type → Type} [Monad m] {β : Type}

/-- The packets of segments of one volume, layers outermost. `le` is the clamped layer end. -/
@[specialize] def emitLayers (le : Nat) (xs : List Seg) (f : β → PacketId → m β) (b : β) : m β :=
  let lo := xs.foldl (fun a s => min a s.first) le
  forRange lo (le - lo) (fun b l => xs.foldlM (fun b s =>
    if s.first ≤ l then forRange 0 s.cell.count (fun b k => f b ⟨l, s.cell.res, s.cell.comp, k⟩) b
    else pure b) b) b

/-- The precincts of segments of one volume in a position-driven order, each with its first new
layer. -/
def segPrecincts (g : Layout) (o : Progression) (xs : List Seg) : List (PrecRef × Nat) :=
  ((xs.flatMap fun s => (List.range s.cell.count).map fun k =>
      let e : PrecRef := ⟨s.cell.comp, s.cell.res, k⟩
      (posKey g o e, e, s.first)).mergeSort (fun a b => decide (a.1 ≤ b.1))).map (·.2)

/-- The packets of the segments of one volume in its order. -/
@[specialize] def emitVolume (g : Layout) (o : Progression) (le : Nat) (xs : List Seg)
    (f : β → PacketId → m β) (b : β) : m β :=
  match o with
  | .lrcp => emitLayers le xs f b
  | .rlcp => (group (·.cell.res) xs).foldlM (fun b a => emitLayers le a.2 f b) b
  | _ => (segPrecincts g o xs).foldlM
      (fun b e => forRange e.2 (le - e.2) (fun b l => f b (e.1.packet l)) b) b

/-- The packets of all segments, volume by volume. -/
@[specialize] def forSegs (g : Layout) (poc : Array PocEntry) (xs : List Seg)
    (f : β → PacketId → m β) (b : β) : m β :=
  (group (·.vol) (xs.mergeSort fun a b => decide (a.vol ≤ b.vol))).foldlM (fun b a =>
    let e := poc.getD a.1 default
    emitVolume g e.order (min e.layerEnd.toNat g.layers) a.2 f b) b
end

/-- The tracks of the cells of a tile, from a plan. -/
def Plan.tracks (P : Plan) (cs : List Cell) : List (Cell × Track) :=
  cs.map fun c => (c, (P.table[c.res]?.bind (·[c.comp]?)).getD
    (track P.csiz P.layers P.poc c.res c.comp))

/-- `iterationWork` from the tracks. -/
def trackWork (ts : List (Cell × Track)) : Nat :=
  ts.foldl (fun a t => a + t.1.count * t.2.weight) 0

/-- The new layers of all volumes, cell by cell. -/
def trackSegs (layers : Nat) (ts : List (Cell × Track)) : List Seg :=
  ts.flatMap fun t => t.2.adds.toList.filterMap fun a =>
    if a % 65536 < layers then some ⟨a / 65536, a % 65536, t.1⟩ else none

/-- How the packets of a tile are found. -/
inductive Route where
  /-- By the index of task 9.8. -/
  | index (T : Index) (vs : List Volume)
  /-- By tracks, with the packet budget. -/
  | tracks (work : Nat) (ts : List (Cell × Track))

/-- The route of a tile. Without a plan the tracks cost one step per entry and cell. A plan for
another number of layers still has the right volumes, but the budget must be computed anew. -/
def Plan.route (P : Plan) (g : Layout) (order : Progression) (poc : Array PocEntry) : Route :=
  if poc.size ≤ smallPoc then .index (Index.build g) (volumes g order poc)
  else
    let cs := cells g
    let n := cs.length
    let fits := P.fits g.numComps poc
    if fits && P.layers == g.layers then
      let ts := P.tracks cs
      .tracks (trackWork ts) ts
    else if fits && 16 < n then .tracks (iterationWorkIdx g order poc) (P.tracks cs)
    else if n ≤ 64 || poc.size * n ≤ 65536 then
      let ts := cs.map fun c => (c, track g.numComps g.layers poc c.res c.comp)
      .tracks (trackWork ts) ts
    else .index (Index.build g) (volumes g order poc)

/-- The packet budget. -/
def Route.work (g : Layout) : Route → Nat
  | .index T vs => T.work g vs
  | .tracks w _ => w

/-- The packet iteration. -/
@[specialize] def Route.forPackets {m : Type → Type} [Monad m] {β : Type} (g : Layout)
    (poc : Array PocEntry) (f : β → PacketId → m β) (b : β) : Route → m β
  | .index T vs => forVolumesIdx T g #[] vs f b
  | .tracks _ ts => forSegs g poc (trackSegs g.layers ts) f b

/-! ## Tracks -/

/-- The layers that the volumes `0 … j - 1` reach at resolution `r` of component `i`. -/
def reach (csiz : Nat) (poc : Array PocEntry) (r i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let e := poc.getD j default
    if inBox csiz e r i then max (reach csiz poc r i j) e.layerEnd.toNat
    else reach csiz poc r i j

/-- What volume `j` adds to a track. -/
def addAt (csiz : Nat) (poc : Array PocEntry) (r i j : Nat) : Option Nat :=
  let e := poc.getD j default
  if inBox csiz e r i ∧ reach csiz poc r i j < e.layerEnd.toNat then
    some (j * 65536 + reach csiz poc r i j) else none

/-- What volume `j` adds to a weight. -/
def weightAt (csiz layers : Nat) (poc : Array PocEntry) (r i j : Nat) : Nat :=
  let e := poc.getD j default
  if inBox csiz e r i then (j + 1) * min e.layerEnd.toNat layers else 0

private theorem trackLoop_spec (csiz layers : Nat) (poc : Array PocEntry) (r i n j w : Nat)
    (adds : Array Nat) :
    let t := trackLoop csiz layers poc r i n j (reach csiz poc r i j) w adds
    t.weight = w + ((List.range' j n).map (weightAt csiz layers poc r i)).sum ∧
    t.adds.toList = adds.toList ++ (List.range' j n).filterMap (addAt csiz poc r i) := by
  induction n generalizing j w adds with
  | zero => simp [trackLoop]
  | succ n ih =>
    simp only [trackLoop, List.range'_succ, List.map_cons, List.sum_cons]
    have step := ih (j + 1)
    simp only [reach] at step
    by_cases b : inBox csiz (poc.getD j default) r i
    · by_cases m : reach csiz poc r i j < (poc.getD j default).layerEnd.toNat
      · simp only [b, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt m)] at step
        have a : addAt csiz poc r i j = some (j * 65536 + reach csiz poc r i j) := by
          simp only [addAt, b, m, and_self, ↓reduceIte]
        simp only [b, m, ↓reduceIte, step, weightAt, List.filterMap_cons_some a]
        constructor
        · omega
        · simp
      · simp only [b, ↓reduceIte, Nat.max_eq_left (Nat.le_of_not_lt m)] at step
        have a : addAt csiz poc r i j = none := by simp only [addAt, m, and_false, ↓reduceIte]
        simp only [b, m, ↓reduceIte, step, weightAt, List.filterMap_cons_none a]
        exact ⟨by omega, trivial⟩
    · simp only [b, Bool.false_eq_true, ↓reduceIte] at step
      have a : addAt csiz poc r i j = none := by
        simp only [addAt, b, Bool.false_eq_true, false_and, ↓reduceIte]
      simp only [b, Bool.false_eq_true, ↓reduceIte, step, weightAt, List.filterMap_cons_none a]
      exact ⟨by omega, trivial⟩

private theorem track_weight (csiz layers : Nat) (poc : Array PocEntry) (r i : Nat) :
    (track csiz layers poc r i).weight =
      ((List.range poc.size).map (weightAt csiz layers poc r i)).sum := by
  have := (trackLoop_spec csiz layers poc r i poc.size 0 0 #[]).1
  simpa [track, reach, List.range_eq_range'] using this

private theorem track_adds (csiz layers : Nat) (poc : Array PocEntry) (r i : Nat) :
    (track csiz layers poc r i).adds.toList =
      (List.range poc.size).filterMap (addAt csiz poc r i) := by
  have := (trackLoop_spec csiz layers poc r i poc.size 0 0 #[]).2
  simpa [track, reach, List.range_eq_range'] using this

private theorem reach_lt (csiz : Nat) (poc : Array PocEntry) (r i j : Nat) :
    reach csiz poc r i j < 65536 := by
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    have := (poc.getD j default).layerEnd.toNat_lt
    simp only [reach]
    split <;> omega

/-! ## Lists of cells -/

private theorem flatMap_congr' {α γ : Type} {xs : List α} {f h : α → List γ}
    (e : ∀ x ∈ xs, f x = h x) : xs.flatMap f = xs.flatMap h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, e x (by simp), ih fun y hy => e y (by simp [hy])]

private theorem flatMap_nil' {α γ : Type} {xs : List α} {f : α → List γ}
    (e : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  rw [List.flatMap_eq_nil_iff]; exact e

/-- A range cut down to a window. -/
private theorem flatMap_window {γ : Type} (X : Nat → List γ) (n s e : Nat) :
    ((List.range n).flatMap fun x => if s ≤ x ∧ x < e then X x else []) =
      (List.range' s (min e n - s)).flatMap X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    by_cases h : s ≤ n ∧ n < e
    · rw [ite_eq_left h, show min e (n + 1) - s = (min e n - s) + 1 by omega,
        List.range'_concat, List.flatMap_append, List.flatMap_singleton,
        show s + 1 * (min e n - s) = n by omega]
    · rw [ite_eq_right h, List.append_nil]
      by_cases h' : n < e
      · rw [show min e (n + 1) - s = 0 by omega, show min e n - s = 0 by omega]
      · rw [show min e (n + 1) = min e n by omega]

/-! ## Groups -/

private theorem group_cons (key : Seg → Nat) (x : Seg) (xs : List Seg)
    (sorted : (x :: xs).Pairwise fun a b => key a ≤ key b) :
    group key (x :: xs) = (key x, (x :: xs).filter (key · == key x)) ::
      group key (xs.filter (key · != key x)) := by
  induction xs generalizing x with
  | nil => simp [group]
  | cons y ys ih =>
    have hy := ih y (List.pairwise_cons.1 sorted).2
    have unfold1 : group key (x :: y :: ys) = (match group key (y :: ys) with
      | (k, zs) :: rest => if key x = k then (k, x :: zs) :: rest
          else (key x, [x]) :: group key (y :: ys)
      | [] => [(key x, [x])]) := rfl
    rw [unfold1, hy]
    by_cases h : key x = key y
    · simp [h]
    · have hx := (List.pairwise_cons.1 sorted).1
      have hy' := (List.pairwise_cons.1 (List.pairwise_cons.1 sorted).2).1
      have xy := hx y (by simp)
      have ne : ∀ z ∈ y :: ys, key z ≠ key x := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := hy' z hz; omega
      have e1 : (y :: ys).filter (key · == key x) = [] := by
        rw [List.filter_eq_nil_iff]; intro z hz; simpa using ne z hz
      have e2 : (y :: ys).filter (key · != key x) = y :: ys := by
        rw [List.filter_eq_self]; intro z hz; simpa using ne z hz
      simp only [h, ↓reduceIte]
      rw [List.filter_cons_of_pos (a := x) (by simp), e1, e2, hy]

private theorem group_flat' {α : Type} (key : Seg → Nat) (F : Nat → List Seg → List α)
    (nil' : ∀ j, F j [] = []) (len : Nat) (xs : List Seg) (hl : xs.length ≤ len)
    (sorted : xs.Pairwise fun a b => key a ≤ key b) (s n : Nat)
    (inside : ∀ x ∈ xs, s ≤ key x ∧ key x < s + n) :
    ((group key xs).flatMap fun a => F a.1 a.2) =
      (List.range' s n).flatMap fun j => F j (xs.filter (key · == j)) := by
  induction len generalizing xs s n with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp [group, nil']
  | succ len ih =>
    cases xs with
    | nil => simp [group, nil']
    | cons x xs =>
      have hx := inside x (by simp)
      have le := (List.pairwise_cons.1 sorted).1
      have sorted' := (List.pairwise_cons.1 sorted).2
      rw [group_cons key x xs sorted, List.flatMap_cons,
        ih (xs.filter (key · != key x)) (by
          have := List.length_filter_le (key · != key x) xs
          simp only [List.length_cons] at hl; omega) (sorted'.filter _) (key x + 1)
          (s + n - (key x + 1)) (by
            intro y hy
            have hy := List.mem_filter.1 hy
            have h1 := le y hy.1
            have h2 := inside y (by simp [hy.1])
            have h3 : key y ≠ key x := by simpa using hy.2
            omega)]
      have split : List.range' s n = List.range' s (key x - s) ++
          (key x :: List.range' (key x + 1) (s + n - (key x + 1))) := by
        rw [← List.range'_succ]
        have := List.range'_append_1 (s := s) (m := key x - s) (n := s + n - (key x + 1) + 1)
        rw [show s + (key x - s) = key x by omega] at this
        rw [this]; congr 1; omega
      rw [split, List.flatMap_append, List.flatMap_cons, flatMap_nil' (xs := List.range' s _),
        List.nil_append]
      · refine congrArg _ (flatMap_congr' fun j hj => ?_)
        have hj := List.mem_range'_1.1 hj
        rw [List.filter_cons_of_neg (by simp; omega), List.filter_filter]
        refine congrArg (F j) (List.filter_congr fun y _ => ?_)
        by_cases e : key y = j
        · simp [e]; omega
        · simp [e]
      · intro j hj
        have hj := List.mem_range'_1.1 hj
        have : (x :: xs).filter (key · == j) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · simp; omega
          · have := le y hy; simp; omega
        rw [this, nil']

/-- Groups of a sorted list: one per key, in ascending order, empty ones left out. -/
private theorem group_flat {α : Type} (key : Seg → Nat) (F : Nat → List Seg → List α)
    (nil' : ∀ j, F j [] = []) (xs : List Seg) (sorted : xs.Pairwise fun a b => key a ≤ key b)
    (n : Nat) (inside : ∀ x ∈ xs, key x < n) :
    ((group key xs).flatMap fun a => F a.1 a.2) =
      (List.range n).flatMap fun j => F j (xs.filter (key · == j)) := by
  rw [List.range_eq_range']
  exact group_flat' key F nil' xs.length xs (Nat.le_refl _) sorted 0 n
    fun x hx => ⟨by omega, by simpa using inside x hx⟩

private theorem sort_pairwise (xs : List Seg) :
    (xs.mergeSort fun a b => decide (a.vol ≤ b.vol)).Pairwise fun a b => a.vol ≤ b.vol := by
  have := List.pairwise_mergeSort (le := fun a b : Seg => decide (a.vol ≤ b.vol))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  exact this.imp (by simp)

/-- The sort keeps the order of the cells within a volume. -/
private theorem sort_filter (xs : List Seg) (j : Nat) :
    (xs.mergeSort fun a b => decide (a.vol ≤ b.vol)).filter (·.vol == j) =
      xs.filter (·.vol == j) := by
  symm
  have sub := List.sublist_mergeSort (le := fun a b : Seg => decide (a.vol ≤ b.vol))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (ys := xs.filter (·.vol == j)) (xs := xs) (by
      rw [List.pairwise_iff_forall_sublist]
      intro a b h
      have ha := (List.mem_filter.1 (h.subset (by simp : a ∈ [a, b]))).2
      have hb := (List.mem_filter.1 (h.subset (by simp : b ∈ [a, b]))).2
      simp only [beq_iff_eq] at ha hb
      simp [ha, hb]) List.filter_sublist
  have sub' := sub.filter (·.vol == j)
  rw [List.filter_filter] at sub'
  simp only [Bool.and_self] at sub'
  exact sub'.eq_of_length ((List.mergeSort_perm _ _).filter _).length_eq.symm

/-! ## The packet budget -/

private theorem sum_flat {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_mul {α : Type} (k : Nat) (xs : List α) (f : α → Nat) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem inBox_iff {csiz : Nat} {e : PocEntry} {r i : Nat} :
    inBox csiz e r i = true ↔ (e.resStart.toNat ≤ r ∧ r < e.resEnd.toNat) ∧
      (e.compStart.toNat ≤ i ∧ i < e.compEnd csiz) := by
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem filterMap_flat {α δ γ : Type} (h : α → Option δ) (F : δ → List γ) (xs : List α) :
    (xs.filterMap h).flatMap F =
      xs.flatMap fun i => ((h i).map F).getD [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : h x <;> simp [hx, ih]

/-- A walk over the cells of a volume, resolutions first. -/
private theorem cells_box {γ : Type} (g : Layout) (e : PocEntry) (X : Nat → Nat → Nat → List γ)
    (none' : ∀ r i, X r i 0 = []) :
    ((cells g).flatMap fun c => if inBox g.numComps e c.res c.comp then X c.res c.comp c.count
        else []) =
      (List.range' e.resStart.toNat ((Volume.ofPoc g.numComps e).re g - e.resStart.toNat)).flatMap
        fun r => (List.range' e.compStart.toNat
          ((Volume.ofPoc g.numComps e).ce g - e.compStart.toNat)).flatMap fun i =>
            X r i (g.numPrecincts i r) := by
  simp only [Volume.re, Volume.ce, Volume.ofPoc]
  rw [← flatMap_window, cells, List.flatMap_assoc]
  refine flatMap_congr' fun r _ => ?_
  rw [← flatMap_window]
  have one (i : Nat) : (((if g.numPrecincts i r = 0 then none
        else some (⟨r, i, g.numPrecincts i r⟩ : Cell)).map fun c =>
      if inBox g.numComps e c.res c.comp then X c.res c.comp c.count else []).getD []) =
      if e.resStart.toNat ≤ r ∧ r < e.resEnd.toNat then
        (if e.compStart.toNat ≤ i ∧ i < e.compEnd g.numComps then X r i (g.numPrecincts i r)
          else []) else [] := by
    by_cases z : g.numPrecincts i r = 0
    · simp [z, none']
    · simp only [z, ↓reduceIte, inBox_iff]
      by_cases a : e.resStart.toNat ≤ r ∧ r < e.resEnd.toNat <;> simp [a]
  rw [filterMap_flat]
  dsimp only
  rw [flatMap_congr' fun i _ => one i]
  by_cases a : e.resStart.toNat ≤ r ∧ r < e.resEnd.toNat
  · simp only [a, and_self, ↓reduceIte]
  · simp only [a, ↓reduceIte]
    exact flatMap_nil' fun _ _ => rfl

private theorem trackWork_eq (g : Layout) (order : Progression) (poc : Array PocEntry)
    (ne : poc.size ≠ 0) :
    trackWork ((cells g).map fun c => (c, track g.numComps g.layers poc c.res c.comp)) =
      iterationWork g order poc := by
  have h : poc.isEmpty = false := by simpa [Array.isEmpty] using ne
  have vs : (poc.toList.map (Volume.ofPoc g.numComps)).zipIdx =
      (List.range poc.size).map fun j => (Volume.ofPoc g.numComps (poc.getD j default), j) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < poc.size := by simpa using h2
    simp [Array.getD_eq_getD_getElem?, hj]
  simp only [trackWork, iterationWork, volumes, h, Bool.false_eq_true, ↓reduceIte, vs,
    foldl_sum, Nat.zero_add, List.map_map, Function.comp_def, track_weight, ← sum_mul]
  rw [← List.sum_eq_foldl_nat, sum_swap]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have box := congrArg List.sum (cells_box g (poc.getD j default)
    (fun _ _ n => if n = 0 then [] else [n]) (by simp))
  have one (n : Nat) : (if n = 0 then [] else [n]).sum = n := by by_cases h : n = 0 <;> simp [h]
  have pick (c : Prop) [Decidable c] (xs : List Nat) :
      (if c then xs else []).sum = if c then xs.sum else 0 := by split <;> rfl
  simp only [sum_flat, pick, one] at box
  rw [sum_swap]
  simp only [sum_mul]
  refine Eq.trans ?_ (congrArg (((j + 1) * Volume.le g (Volume.ofPoc g.numComps
    (poc.getD j default))) * ·) box)
  rw [← sum_mul]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  simp only [weightAt, Volume.le, Volume.ofPoc]
  split
  · exact Nat.mul_comm _ _
  · simp

/-! ## The packets -/

/-- What volume `j` adds to a cell. -/
private def segAt (g : Layout) (poc : Array PocEntry) (j : Nat) (c : Cell) : Option Seg :=
  if (inBox g.numComps (poc.getD j default) c.res c.comp ∧
      reach g.numComps poc c.res c.comp j < (poc.getD j default).layerEnd.toNat) ∧
      reach g.numComps poc c.res c.comp j < g.layers then
    some ⟨j, reach g.numComps poc c.res c.comp j, c⟩ else none

private theorem filterMap_single {α : Type} (f : Nat → Option α) (n j : Nat) (hj : j < n)
    (only : ∀ x, x ≠ j → f x = none) : (List.range n).filterMap f = (f j).toList := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append]
    by_cases h : j = n
    · subst h
      have : (List.range j).filterMap f = [] := by
        rw [List.filterMap_eq_nil_iff]; intro x hx
        exact only x (by have := List.mem_range.1 hx; omega)
      rw [this]
      cases e : f j <;> simp [e]
    · rw [ih (by omega)]
      simp [only n (by omega)]

/-- The segments of a list of tracks that belong to volume `j`, in the order of the cells. -/
private theorem trackSegs_filter (g : Layout) (poc : Array PocEntry) (t : Cell → Track)
    (cs : List Cell) (ht : ∀ c, (t c).adds.toList =
      (List.range poc.size).filterMap (addAt g.numComps poc c.res c.comp)) {j : Nat}
    (hj : j < poc.size) :
    (trackSegs g.layers (cs.map fun c => (c, t c))).filter (·.vol == j) =
      cs.filterMap (segAt g poc j) := by
  simp only [trackSegs, List.flatMap_map, List.filter_flatMap, ht, List.filterMap_filterMap,
    List.filter_filterMap]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have lt := reach_lt g.numComps poc c.res c.comp
    have at' (x : Nat) : Option.filter (·.vol == j) ((addAt g.numComps poc c.res c.comp x).bind
        fun a => if a % 65536 < g.layers then some (⟨a / 65536, a % 65536, c⟩ : Seg) else none) =
        if x = j then segAt g poc j c else none := by
      have lt := lt x
      have d : (x * 65536 + reach g.numComps poc c.res c.comp x) / 65536 = x := by omega
      have m : (x * 65536 + reach g.numComps poc c.res c.comp x) % 65536 =
        reach g.numComps poc c.res c.comp x := by omega
      by_cases p : inBox g.numComps (poc.getD x default) c.res c.comp ∧
          reach g.numComps poc c.res c.comp x < (poc.getD x default).layerEnd.toNat
      · have a : addAt g.numComps poc c.res c.comp x =
          some (x * 65536 + reach g.numComps poc c.res c.comp x) := ite_eq_left p
        simp only [a, Option.bind_some, d, m]
        by_cases q : reach g.numComps poc c.res c.comp x < g.layers
        · by_cases e : x = j
          · subst e
            have s : segAt g poc x c = some ⟨x, reach g.numComps poc c.res c.comp x, c⟩ :=
              ite_eq_left ⟨p, q⟩
            simp [q, s]
          · simp [q, e]
        · have s : segAt g poc x c = none := ite_eq_right fun h => q h.2
          by_cases e : x = j
          · subst e; simp [q, s]
          · simp [q, e]
      · have a : addAt g.numComps poc c.res c.comp x = none := ite_eq_right p
        have s : segAt g poc x c = none := ite_eq_right fun h => p h.1
        by_cases e : x = j
        · subst e; simp [a, s]
        · simp [a, e]
    rw [List.flatMap_cons, ih, filterMap_single _ _ j hj fun x hx => by rw [at' x]; simp [hx], at' j]
    cases h : segAt g poc j c <;> simp [h]

private theorem trackSegs_vol (g : Layout) (poc : Array PocEntry) (t : Cell → Track)
    (cs : List Cell) (ht : ∀ c, (t c).adds.toList =
      (List.range poc.size).filterMap (addAt g.numComps poc c.res c.comp)) :
    ∀ x ∈ trackSegs g.layers (cs.map fun c => (c, t c)), x.vol < poc.size := by
  intro x hx
  simp only [trackSegs, List.flatMap_map, List.mem_flatMap, ht, List.mem_filterMap,
    List.mem_range] at hx
  obtain ⟨c, -, a, ⟨j, hj, ha⟩, hx⟩ := hx
  have := reach_lt g.numComps poc c.res c.comp j
  by_cases p : inBox g.numComps (poc.getD j default) c.res c.comp ∧
      reach g.numComps poc c.res c.comp j < (poc.getD j default).layerEnd.toNat
  · rw [show addAt g.numComps poc c.res c.comp j = _ from ite_eq_left p, Option.some.injEq] at ha
    split at hx
    · rw [Option.some.injEq] at hx
      subst hx
      dsimp only
      omega
    · cases hx
  · rw [show addAt g.numComps poc c.res c.comp j = none from ite_eq_right p] at ha
    cases ha

/-- The packets of one segment in layer `l`. -/
private def segLayer (l : Nat) (s : Seg) : List PacketId :=
  if s.first ≤ l then (List.range' 0 s.cell.count).map fun k => ⟨l, s.cell.res, s.cell.comp, k⟩
  else []

private def layersList (le : Nat) (xs : List Seg) : List PacketId :=
  (List.range' 0 le).flatMap fun l => xs.flatMap (segLayer l)

private def volumeList (g : Layout) (o : Progression) (le : Nat) (xs : List Seg) : List PacketId :=
  match o with
  | .lrcp => layersList le xs
  | .rlcp => (group (·.cell.res) xs).flatMap fun a => layersList le a.2
  | _ => (segPrecincts g o xs).flatMap fun e => (List.range' e.2 (le - e.2)).map e.1.packet

private theorem min_fold (xs : List Seg) (le : Nat) :
    xs.foldl (fun a s => min a s.first) le ≤ le ∧
      ∀ s ∈ xs, xs.foldl (fun a s => min a s.first) le ≤ s.first := by
  induction xs generalizing le with
  | nil => simp
  | cons x xs ih =>
    have := ih (min le x.first)
    refine ⟨by simp only [List.foldl_cons]; omega, fun s hs => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · omega
    · exact this.2 s hs

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}

private theorem emitLayers_list (le : Nat) (xs : List Seg) (f : β → PacketId → m β) (b : β) :
    emitLayers le xs f b = (layersList le xs).foldlM f b := by
  obtain ⟨h1, h2⟩ := min_fold xs le
  unfold emitLayers layersList
  dsimp only
  generalize xs.foldl (fun a s => min a s.first) le = lo at h1 h2
  have split : List.range' 0 le = List.range' 0 lo ++ List.range' lo (le - lo) := by
    have := List.range'_append_1 (s := 0) (m := lo) (n := le - lo)
    rw [Nat.zero_add] at this
    rw [this]; congr 1; omega
  rw [split, List.flatMap_append, flatMap_nil' (xs := List.range' 0 lo), List.nil_append,
    forRange_foldlM, foldlM_flat]
  · refine congrArg (fun F => List.foldlM F b _) (funext fun b => funext fun l => ?_)
    rw [foldlM_flat]
    refine congrArg (fun F => List.foldlM F b _) (funext fun b => funext fun s => ?_)
    unfold segLayer
    split
    · rw [forRange_foldlM, List.foldlM_map]
    · rfl
  · intro l hl
    have := List.mem_range'_1.1 hl
    refine flatMap_nil' fun s hs => ite_eq_right ?_
    have := h2 s hs
    omega

private theorem emitVolume_list (g : Layout) (o : Progression) (le : Nat) (xs : List Seg)
    (f : β → PacketId → m β) (b : β) :
    emitVolume g o le xs f b = (volumeList g o le xs).foldlM f b := by
  unfold emitVolume volumeList
  cases o <;> simp only [emitLayers_list, foldlM_flat, forRange_foldlM, List.foldlM_map]

private theorem forSegs_list (g : Layout) (poc : Array PocEntry) (xs : List Seg)
    (inside : ∀ x ∈ xs, x.vol < poc.size) (f : β → PacketId → m β) (b : β) :
    forSegs g poc xs f b = ((List.range poc.size).flatMap fun j =>
      volumeList g (poc.getD j default).order (min (poc.getD j default).layerEnd.toNat g.layers)
        (xs.filter (·.vol == j))).foldlM f b := by
  have flat := group_flat (·.vol) (fun j ys => volumeList g (poc.getD j default).order
    (min (poc.getD j default).layerEnd.toNat g.layers) ys) (fun j => by
      unfold volumeList
      cases (poc.getD j default).order <;> simp [layersList, group, segPrecincts]) _
    (sort_pairwise xs) poc.size (fun x hx => inside x (List.mem_mergeSort.1 hx))
  simp only [sort_filter] at flat
  rw [← flat, foldlM_flat]
  simp only [forSegs, emitVolume_list]

private theorem foldlM_keep {α : Type} (q : α → Bool) (f : β → α → m β) (xs : List α) (b : β) :
    xs.foldlM (fun b x => if q x then pure b else f b x) b = (xs.filter (!q ·)).foldlM f b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => cases h : q x <;> simp [h, ih]

/-- The packets that volume `j` sends first. -/
private def fresh (g : Layout) (poc : Array PocEntry) (j : Nat) : List PacketId :=
  (packetList g (Volume.ofPoc g.numComps (poc.getD j default))).filter fun p =>
    decide (reach g.numComps poc p.res p.comp j ≤ p.layer)

omit [LawfulMonad m] in
private theorem covered (g : Layout) (poc : Array PocEntry) (p : PacketId) (j : Nat) :
    (((List.range j).map fun j => Volume.ofPoc g.numComps (poc.getD j default)).any
      (·.contains p)) = decide (p.layer < reach g.numComps poc p.res p.comp j) := by
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.any_append, ih]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, reach]
    have box : (Volume.ofPoc g.numComps (poc.getD j default)).contains p =
        (decide (p.layer < (poc.getD j default).layerEnd.toNat) &&
          inBox g.numComps (poc.getD j default) p.res p.comp) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, inBox_iff, Volume.contains, decide_eq_true_iff,
        decide_eq_true_iff]
      exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, ⟨b, c⟩, d, e⟩, fun ⟨a, ⟨b, c⟩, d, e⟩ => ⟨a, b, c, d, e⟩⟩
    rw [box]
    by_cases x : inBox g.numComps (poc.getD j default) p.res p.comp = true
    · simp only [x, Bool.and_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      omega
    · simp only [Bool.not_eq_true] at x
      simp only [x, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem forVolumes_list (g : Layout) (poc : Array PocEntry) (f : β → PacketId → m β)
    (n j : Nat) (b : β) :
    forVolumes g ((List.range j).map fun j => Volume.ofPoc g.numComps (poc.getD j default))
        ((List.range' j n).map fun j => Volume.ofPoc g.numComps (poc.getD j default)) f b =
      ((List.range' j n).flatMap (fresh g poc)).foldlM f b := by
  induction n generalizing j b with
  | zero => rfl
  | succ n ih =>
    have next : ((List.range j).map fun j => Volume.ofPoc g.numComps (poc.getD j default)) ++
        [Volume.ofPoc g.numComps (poc.getD j default)] =
        (List.range (j + 1)).map fun j => Volume.ofPoc g.numComps (poc.getD j default) := by
      simp [List.range_succ]
    simp only [List.range'_succ, List.map_cons, forVolumes, List.flatMap_cons, List.foldlM_append,
      next, ih, covered, forVolume_list, foldlM_keep]
    refine congrArg (fun xs => List.foldlM f b xs >>= _) (List.filter_congr fun p _ => ?_)
    by_cases h : reach g.numComps poc p.res p.comp j ≤ p.layer
    · simp [h]
    · simp [h]; omega

end

/-! ### One volume -/

/-- A walk over what volume `j` adds, for a `Y` that depends on the cell and its first layer. -/
private theorem segs_box {γ : Type} (g : Layout) (poc : Array PocEntry) (j : Nat)
    (Y : Nat → Nat → Nat → Nat → List γ) (none' : ∀ r i a, Y r i a 0 = [])
    (above : ∀ r i a n, min (poc.getD j default).layerEnd.toNat g.layers ≤ a → Y r i a n = []) :
    let v := Volume.ofPoc g.numComps (poc.getD j default)
    (((cells g).filterMap (segAt g poc j)).flatMap fun s =>
        Y s.cell.res s.cell.comp s.first s.cell.count) =
      (List.range' v.resStart (v.re g - v.resStart)).flatMap fun r =>
        (List.range' v.compStart (v.ce g - v.compStart)).flatMap fun i =>
          Y r i (reach g.numComps poc r i j) (g.numPrecincts i r) := by
  refine Eq.trans ?_ (cells_box g (poc.getD j default)
    (fun r i n => Y r i (reach g.numComps poc r i j) n) (fun _ _ => none' ..))
  rw [filterMap_flat]
  refine flatMap_congr' fun c _ => ?_
  unfold segAt
  by_cases b : inBox g.numComps (poc.getD j default) c.res c.comp = true
  · by_cases l : reach g.numComps poc c.res c.comp j <
        min (poc.getD j default).layerEnd.toNat g.layers
    · rw [ite_eq_left ⟨⟨b, by omega⟩, by omega⟩, ite_eq_left b]; rfl
    · rw [ite_eq_right (fun h => l (by omega)), ite_eq_left b, above _ _ _ _ (by omega)]; rfl
  · rw [ite_eq_right (fun h => b h.1.1), ite_eq_right b]; rfl

private theorem map_layer (a : Nat → Nat → Nat) (l r i n : Nat) :
    ((List.range' 0 n).map fun k => (⟨l, r, i, k⟩ : PacketId)).filter
        (fun p => decide (a p.res p.comp ≤ p.layer)) =
      if a r i ≤ l then (List.range' 0 n).map fun k => ⟨l, r, i, k⟩ else [] := by
  rw [List.filter_map]
  by_cases h : a r i ≤ l
  · simp only [Function.comp_def, h, decide_true, ↓reduceIte]
    rw [List.filter_eq_self.2 (by simp)]
  · simp [h, Function.comp_def]

private theorem cells_sorted (g : Layout) : (cells g).Pairwise fun a b => a.res ≤ b.res := by
  unfold cells
  rw [List.pairwise_flatMap]
  constructor
  · intro r _
    rw [List.pairwise_filterMap]
    refine List.pairwise_lt_range.imp fun {i i'} _ c hc c' hc' => ?_
    dsimp only at hc hc'
    split at hc <;> cases hc
    split at hc' <;> cases hc'
    exact Nat.le_refl _
  · refine List.pairwise_lt_range.imp fun {r r'} h c hc c' hc' => ?_
    simp only [List.mem_filterMap] at hc hc'
    obtain ⟨_, _, hc⟩ := hc
    obtain ⟨_, _, hc'⟩ := hc'
    split at hc <;> cases hc
    split at hc' <;> cases hc'
    exact Nat.le_of_lt h

private theorem volume_lrcp (g : Layout) (poc : Array PocEntry) (j : Nat)
    (o : (poc.getD j default).order = .lrcp) :
    volumeList g .lrcp (min (poc.getD j default).layerEnd.toNat g.layers)
      ((cells g).filterMap (segAt g poc j)) = fresh g poc j := by
  have o' : (Volume.ofPoc g.numComps (poc.getD j default)).order = .lrcp := o
  simp only [volumeList, layersList, fresh, packetList, o', List.filter_flatMap,
    map_layer fun r i => reach g.numComps poc r i j]
  refine flatMap_congr' fun l hl => ?_
  have hl := List.mem_range'_1.1 hl
  exact segs_box g poc j (fun r i a n => if a ≤ l then
      (List.range' 0 n).map fun k => (⟨l, r, i, k⟩ : PacketId) else [])
    (by simp) (fun r i a n h => ite_eq_right (by omega))

private theorem flatMap_pick {γ : Type} (W : Nat → List γ) {n r : Nat} (hr : r < n) :
    ((List.range n).flatMap fun x => if x = r then W x else []) = W r := by
  have h := flatMap_window (fun x => if x = r then W x else []) n r (r + 1)
  rw [show min (r + 1) n - r = 1 by omega] at h
  simp only [List.range'_one, List.flatMap_singleton, ↓reduceIte] at h
  refine Eq.trans (flatMap_congr' fun x _ => ?_) h
  by_cases e : x = r
  · simp [e]
  · simp [e]

private theorem volume_rlcp (g : Layout) (poc : Array PocEntry) (j : Nat)
    (o : (poc.getD j default).order = .rlcp) :
    volumeList g .rlcp (min (poc.getD j default).layerEnd.toNat g.layers)
      ((cells g).filterMap (segAt g poc j)) = fresh g poc j := by
  have o' : (Volume.ofPoc g.numComps (poc.getD j default)).order = .rlcp := o
  simp only [volumeList, fresh, packetList, o', List.filter_flatMap,
    map_layer fun r i => reach g.numComps poc r i j]
  have cell_eq (c : Cell) (s : Seg) (h : segAt g poc j c = some s) : s.cell = c := by
    unfold segAt at h
    split at h <;> cases h
    rfl
  rw [group_flat (·.cell.res) (fun _ ys => layersList _ ys) (by simp [layersList]) _ ?_
    (g.maxLevels + 1) ?_]
  · simp only [Volume.re]
    rw [← flatMap_window]
    refine flatMap_congr' fun r hr => ?_
    unfold layersList
    have each (l : Nat) (hl : l < min (poc.getD j default).layerEnd.toNat g.layers) :
        (((cells g).filterMap (segAt g poc j)).filter (·.cell.res == r)).flatMap (segLayer l) =
          if (Volume.ofPoc g.numComps (poc.getD j default)).resStart ≤ r ∧
              r < (Volume.ofPoc g.numComps (poc.getD j default)).resEnd then
            (List.range' (Volume.ofPoc g.numComps (poc.getD j default)).compStart
              ((Volume.ofPoc g.numComps (poc.getD j default)).ce g -
                (Volume.ofPoc g.numComps (poc.getD j default)).compStart)).flatMap fun i =>
              if reach g.numComps poc r i j ≤ l then
                (List.range' 0 (g.numPrecincts i r)).map fun k => (⟨l, r, i, k⟩ : PacketId)
              else []
          else [] := by
      have box := segs_box g poc j (fun r' i a n => if r' = r then (if a ≤ l then
        (List.range' 0 n).map fun k => (⟨l, r', i, k⟩ : PacketId) else []) else [])
        (by simp) (fun r' i a n h => by rw [ite_eq_right (c := a ≤ l) (by omega)]; simp)
      have pull (xs : List Seg) : (xs.filter (·.cell.res == r)).flatMap (segLayer l) =
          xs.flatMap fun s => if s.cell.res = r then segLayer l s else [] := by
        induction xs with
        | nil => rfl
        | cons x xs ih => by_cases h : x.cell.res = r <;> simp [h, ih]
      rw [pull]
      refine box.trans ?_
      have hr := List.mem_range.1 hr
      have win := flatMap_window (fun r' => (List.range'
        (Volume.ofPoc g.numComps (poc.getD j default)).compStart
        ((Volume.ofPoc g.numComps (poc.getD j default)).ce g -
          (Volume.ofPoc g.numComps (poc.getD j default)).compStart)).flatMap fun i =>
          if r' = r then (if reach g.numComps poc r' i j ≤ l then
            (List.range' 0 (g.numPrecincts i r')).map fun k => (⟨l, r', i, k⟩ : PacketId)
          else []) else []) (g.maxLevels + 1)
        (Volume.ofPoc g.numComps (poc.getD j default)).resStart
        (Volume.ofPoc g.numComps (poc.getD j default)).resEnd
      refine win.symm.trans (Eq.trans (flatMap_congr' fun r' _ => ?_) (flatMap_pick (fun r =>
        if (Volume.ofPoc g.numComps (poc.getD j default)).resStart ≤ r ∧
            r < (Volume.ofPoc g.numComps (poc.getD j default)).resEnd then
          (List.range' (Volume.ofPoc g.numComps (poc.getD j default)).compStart
            ((Volume.ofPoc g.numComps (poc.getD j default)).ce g -
              (Volume.ofPoc g.numComps (poc.getD j default)).compStart)).flatMap fun i =>
            if reach g.numComps poc r i j ≤ l then
              (List.range' 0 (g.numPrecincts i r)).map fun k => (⟨l, r, i, k⟩ : PacketId)
            else []
        else []) hr))
      by_cases e : r' = r
      · subst e; simp only [↓reduceIte]
      · simp only [e, ↓reduceIte, flatMap_nil' (fun _ _ => rfl), ite_self]
    by_cases w : (Volume.ofPoc g.numComps (poc.getD j default)).resStart ≤ r ∧
        r < (Volume.ofPoc g.numComps (poc.getD j default)).resEnd
    · rw [ite_eq_left w]
      refine flatMap_congr' fun l hl => ?_
      have hl := List.mem_range'_1.1 hl
      rw [each l (by omega), ite_eq_left w]
    · rw [ite_eq_right w]
      refine flatMap_nil' fun l hl => ?_
      have hl := List.mem_range'_1.1 hl
      rw [each l (by omega), ite_eq_right w]
  · rw [List.pairwise_filterMap]
    exact (cells_sorted g).imp fun h s hs s' hs' => by
      rw [cell_eq _ _ hs, cell_eq _ _ hs']; exact h
  · intro s hs
    obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 hs
    rw [cell_eq _ _ h]
    simp only [cells, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
    obtain ⟨r, hr, i, -, hc⟩ := hc
    split at hc <;> cases hc
    exact hr

private theorem append_perm {γ δ : Type} (ys : List γ) (f h : γ → List δ) :
    (ys.flatMap f ++ ys.flatMap h).Perm (ys.flatMap fun y => f y ++ h y) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc]
    refine (List.perm_append_comm.append_right _).trans ?_
    rw [List.append_assoc]
    exact ih.append_left _

private theorem flatMap_swap {α γ δ : Type} (xs : List α) (ys : List γ) (f : α → γ → List δ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (append_perm ys (f x) _)

/-- The precincts of the segments of a volume, sorted, are the sorted precincts of the volume that
still have a layer to send. -/
private theorem segPrecincts_eq (g : Layout) (poc : Array PocEntry) (j : Nat) :
    segPrecincts g (poc.getD j default).order ((cells g).filterMap (segAt g poc j)) =
      ((sortedPrecincts g (Volume.ofPoc g.numComps (poc.getD j default))).filter fun e =>
        decide (reach g.numComps poc e.res e.comp j <
          min (poc.getD j default).layerEnd.toNat g.layers)).map
        fun e => (e, reach g.numComps poc e.res e.comp j) := by
  let v := Volume.ofPoc g.numComps (poc.getD j default)
  let o := (poc.getD j default).order
  let keep := fun e : PrecRef => decide (reach g.numComps poc e.res e.comp j <
    min (poc.getD j default).layerEnd.toNat g.layers)
  let tag := fun e : PrecRef => (posKey g o e, e, reach g.numComps poc e.res e.comp j)
  let le := fun a b : List Nat × PrecRef × Nat => decide (a.1 ≤ b.1)
  have perm : (((cells g).filterMap (segAt g poc j)).flatMap fun s =>
      (List.range s.cell.count).map fun k =>
        let e : PrecRef := ⟨s.cell.comp, s.cell.res, k⟩
        (posKey g o e, e, s.first)).Perm (((precRefs g v).filter keep).map tag) := by
    have box := segs_box g poc j (fun r i a n =>
      if a < min (poc.getD j default).layerEnd.toNat g.layers then
        (List.range n).map fun k => (posKey g o ⟨i, r, k⟩, (⟨i, r, k⟩ : PrecRef), a) else [])
      (by simp) (fun r i a n h => ite_eq_right (by omega))
    have lhs : (((cells g).filterMap (segAt g poc j)).flatMap fun s =>
        (List.range s.cell.count).map fun k =>
          let e : PrecRef := ⟨s.cell.comp, s.cell.res, k⟩
          (posKey g o e, e, s.first)) =
        ((cells g).filterMap (segAt g poc j)).flatMap fun s =>
          if s.first < min (poc.getD j default).layerEnd.toNat g.layers then
            (List.range s.cell.count).map fun k =>
              (posKey g o ⟨s.cell.comp, s.cell.res, k⟩,
                (⟨s.cell.comp, s.cell.res, k⟩ : PrecRef), s.first) else [] := by
      refine flatMap_congr' fun s hs => ?_
      obtain ⟨c, -, h⟩ := List.mem_filterMap.1 hs
      unfold segAt at h
      split at h
      · rename_i q
        cases h
        rw [ite_eq_left (by dsimp only; omega)]
      · cases h
    have rhs : ((precRefs g v).filter keep).map tag =
        (List.range' v.compStart (v.ce g - v.compStart)).flatMap fun i =>
          (List.range' v.resStart (v.re g - v.resStart)).flatMap fun r =>
            if reach g.numComps poc r i j < min (poc.getD j default).layerEnd.toNat g.layers then
              (List.range (g.numPrecincts i r)).map fun k =>
                (posKey g o ⟨i, r, k⟩, (⟨i, r, k⟩ : PrecRef), reach g.numComps poc r i j)
            else [] := by
      simp only [precRefs, List.filter_flatMap, List.map_flatMap]
      refine flatMap_congr' fun i _ => flatMap_congr' fun r _ => ?_
      rw [List.filter_map]
      by_cases h : reach g.numComps poc r i j < min (poc.getD j default).layerEnd.toNat g.layers
      · have all : ∀ k ∈ List.range (g.numPrecincts i r),
            (keep ∘ fun k => (⟨i, r, k⟩ : PrecRef)) k = true := by
          intro k _; simpa only [Function.comp_def, keep, decide_eq_true_eq] using h
        rw [List.filter_eq_self.2 all, ite_eq_left h, List.map_map]
        rfl
      · have none' : ∀ k ∈ List.range (g.numPrecincts i r),
            ¬ (keep ∘ fun k => (⟨i, r, k⟩ : PrecRef)) k = true := by
          intro k _; simpa only [Function.comp_def, keep, decide_eq_true_eq] using h
        rw [List.filter_eq_nil_iff.2 none', ite_eq_right h]
        rfl
    rw [lhs, box, rhs]
    exact flatMap_swap _ _ _
  have total : ∀ xs : List (List Nat × PrecRef × Nat),
      (xs.mergeSort le).Pairwise fun a b => a.1 ≤ b.1 := fun xs =>
    (List.pairwise_mergeSort (le := le)
      (fun a b c h h' => by simp only [le, decide_eq_true_eq] at *; exact List.le_trans h h')
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _)
      xs).imp (by simp [le])
  have sorted : (sortedPrecincts g v).Pairwise fun a b => posKey g o a ≤ posKey g o b := by
    unfold sortedPrecincts
    rw [List.pairwise_map]
    have p := List.pairwise_mergeSort (le := fun a b : List Nat × PrecRef => decide (a.1 ≤ b.1))
      (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact List.le_trans h h')
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _)
      ((precRefs g v).map fun e => (posKey g v.order e, e))
    refine p.imp_of_mem fun {a b} ha hb h => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 ha)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 hb)
    exact of_decide_eq_true h
  have back : (sortedPrecincts g v).Perm (precRefs g v) := by
    unfold sortedPrecincts
    have := (List.mergeSort_perm ((precRefs g v).map fun e => (posKey g v.order e, e))
      (fun a b => decide (a.1 ≤ b.1))).map Prod.snd
    simpa [List.map_map, Function.comp_def] using this
  have key : (((cells g).filterMap (segAt g poc j)).flatMap fun s =>
      (List.range s.cell.count).map fun k =>
        let e : PrecRef := ⟨s.cell.comp, s.cell.res, k⟩
        (posKey g o e, e, s.first)).mergeSort le = ((sortedPrecincts g v).filter keep).map tag := by
    refine List.Perm.eq_of_pairwise ?_ (total _)
      (List.pairwise_map.2 (sorted.filter keep)) ?_
    · intro a b ha hb h h'
      have ha := perm.mem_iff.1 (List.mem_mergeSort.1 ha)
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      rw [posKey_inj (List.le_antisymm h h')]
    · exact (List.mergeSort_perm _ _).trans (perm.trans ((back.filter keep).map tag).symm)
  unfold segPrecincts
  refine (congrArg (List.map Prod.snd) key).trans ?_
  rw [List.map_map]
  rfl

private theorem volume_position (g : Layout) (poc : Array PocEntry) (j : Nat)
    (o : (poc.getD j default).order ≠ .lrcp ∧ (poc.getD j default).order ≠ .rlcp) :
    volumeList g (poc.getD j default).order (min (poc.getD j default).layerEnd.toNat g.layers)
      ((cells g).filterMap (segAt g poc j)) = fresh g poc j := by
  have one (e : PrecRef) (n : Nat) : ((List.range' 0 n).map e.packet).filter
      (fun p => decide (reach g.numComps poc p.res p.comp j ≤ p.layer)) =
      (List.range' (reach g.numComps poc e.res e.comp j)
        (n - reach g.numComps poc e.res e.comp j)).map e.packet := by
    generalize ha : reach g.numComps poc e.res e.comp j = a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range'_concat, List.map_append, List.filter_append, ih]
      by_cases h : a ≤ n
      · rw [show n + 1 - a = (n - a) + 1 by omega, List.range'_concat, List.map_append]
        simp [PrecRef.packet, ha, h, show a + (n - a) = n by omega]
      · simp [PrecRef.packet, ha, h, show n + 1 - a = 0 by omega, show n - a = 0 by omega]
  have fold (xs : List PrecRef) : (xs.flatMap fun e =>
      (List.range' (reach g.numComps poc e.res e.comp j)
        (min (poc.getD j default).layerEnd.toNat g.layers -
          reach g.numComps poc e.res e.comp j)).map e.packet) =
      ((xs.filter fun e => decide (reach g.numComps poc e.res e.comp j <
          min (poc.getD j default).layerEnd.toNat g.layers)).map
        fun e => (e, reach g.numComps poc e.res e.comp j)).flatMap fun e =>
          (List.range' e.2 (min (poc.getD j default).layerEnd.toNat g.layers - e.2)).map
            e.1.packet := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : reach g.numComps poc x.res x.comp j <
          min (poc.getD j default).layerEnd.toNat g.layers
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.flatMap_cons,
          List.flatMap_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using h), List.flatMap_cons, ih,
          show min (poc.getD j default).layerEnd.toNat g.layers -
            reach g.numComps poc x.res x.comp j = 0 by omega]
        rfl
  have run : fresh g poc j = (sortedPrecincts g
      (Volume.ofPoc g.numComps (poc.getD j default))).flatMap fun e =>
      (List.range' (reach g.numComps poc e.res e.comp j)
        (min (poc.getD j default).layerEnd.toNat g.layers -
          reach g.numComps poc e.res e.comp j)).map e.packet := by
    unfold fresh packetList
    have o' : (Volume.ofPoc g.numComps (poc.getD j default)).order =
      (poc.getD j default).order := rfl
    rw [o']
    split
    · rename_i h; exact absurd h o.1
    · rename_i h; exact absurd h o.2
    · rw [List.filter_flatMap]
      exact flatMap_congr' fun e _ => one e _
  rw [run, fold, ← segPrecincts_eq]
  unfold volumeList
  split
  · rename_i h; exact absurd h o.1
  · rename_i h; exact absurd h o.2
  · rfl

private theorem volume_eq (g : Layout) (poc : Array PocEntry) (j : Nat) :
    volumeList g (poc.getD j default).order (min (poc.getD j default).layerEnd.toNat g.layers)
      ((cells g).filterMap (segAt g poc j)) = fresh g poc j := by
  by_cases a : (poc.getD j default).order = .lrcp
  · rw [a]; exact volume_lrcp g poc j a
  · by_cases b : (poc.getD j default).order = .rlcp
    · rw [b]; exact volume_rlcp g poc j b
    · exact volume_position g poc j ⟨a, b⟩

/-- The iteration over tracks sends the packets of `forPackets` in its order. -/
private theorem forSegs_eq {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (g : Layout)
    (order : Progression) (poc : Array PocEntry) (ne : poc.size ≠ 0) (t : Cell → Track)
    (ht : ∀ c, (t c).adds.toList =
      (List.range poc.size).filterMap (addAt g.numComps poc c.res c.comp))
    (f : β → PacketId → m β) (b : β) :
    forSegs g poc (trackSegs g.layers ((cells g).map fun c => (c, t c))) f b =
      forPackets g order poc f b := by
  have h : poc.isEmpty = false := by simpa [Array.isEmpty] using ne
  have vs : poc.toList.map (Volume.ofPoc g.numComps) =
      (List.range' 0 poc.size).map fun j => Volume.ofPoc g.numComps (poc.getD j default) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < poc.size := by simpa using h2
    simp [Array.getD_eq_getD_getElem?, hj]
  have ref := forVolumes_list g poc f poc.size 0 b
  simp only [List.range_zero, List.map_nil] at ref
  rw [forSegs_list g poc _ (trackSegs_vol g poc t _ ht)]
  simp only [forPackets, volumes, h, Bool.false_eq_true, ↓reduceIte, vs, ref]
  rw [← List.range_eq_range']
  refine congrArg (List.foldlM f b) (flatMap_congr' fun j hj => ?_)
  rw [trackSegs_filter g poc t _ ht (List.mem_range.1 hj), volume_eq]

/-! ## Routes -/

private theorem fits_iff {P : Plan} {csiz : Nat} {poc : Array PocEntry}
    (h : P.fits csiz poc = true) : P.csiz = csiz ∧ P.poc = poc := by
  simpa [Plan.fits, withPtrEq] using h

private theorem tracks_eq (P : Plan) (cs : List Cell) :
    P.tracks cs = cs.map fun c => (c, track P.csiz P.layers P.poc c.res c.comp) := by
  refine List.map_congr_left fun c _ => ?_
  cases h : P.table[c.res]?.bind (·[c.comp]?) with
  | none => rfl
  | some t => rw [P.ok _ _ _ h]; rfl

/-- **Every route has the packet budget of the reference**, whatever the plan. -/
theorem Plan.route_work (P : Plan) (g : Layout) (order : Progression) (poc : Array PocEntry) :
    (P.route g order poc).work g = iterationWork g order poc := by
  unfold Plan.route
  by_cases small : poc.size ≤ smallPoc
  · rw [ite_eq_left small, iterationWork_eq_idx]; rfl
  · have ne : poc.size ≠ 0 := by omega
    rw [ite_eq_right small]
    dsimp only
    split
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨c, p⟩ := fits_iff h.1
      simp only [Route.work, tracks_eq, c, p, h.2]
      exact trackWork_eq g order poc ne
    · split
      · rw [iterationWork_eq_idx]; rfl
      · split
        · exact trackWork_eq g order poc ne
        · rw [iterationWork_eq_idx]; rfl

/-- **Every route visits the packets of the reference in its order**, whatever the plan, for every
callback of a lawful monad. In `Except Error` this includes the first error. -/
theorem Plan.route_forPackets {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (P : Plan)
    (g : Layout) (order : Progression) (poc : Array PocEntry) (f : β → PacketId → m β) (b : β) :
    (P.route g order poc).forPackets g poc f b = forPackets g order poc f b := by
  unfold Plan.route
  by_cases small : poc.size ≤ smallPoc
  · rw [ite_eq_left small, forPackets_eq_idx]; rfl
  · have ne : poc.size ≠ 0 := by omega
    rw [ite_eq_right small]
    dsimp only
    have plan (h : P.fits g.numComps poc = true) (w : Nat) :
        (Route.tracks w (P.tracks (cells g))).forPackets g poc f b = forPackets g order poc f b := by
      obtain ⟨c, p⟩ := fits_iff h
      simp only [Route.forPackets, tracks_eq, c, p]
      exact forSegs_eq g order poc ne _ (fun _ => track_adds ..) f b
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      exact plan h.1 _
    · split
      · rename_i h
        rw [Bool.and_eq_true] at h
        exact plan h.1 _
      · split
        · exact forSegs_eq g order poc ne _ (fun _ => track_adds ..) f b
        · rw [forPackets_eq_idx]; rfl

end JPEG2000.Progression
