import Spec.HeaderResolutions
import Spec.Resources.PacketLocalWork
import Spec.Resources.Compiled.Progression
import Spec.Resources.Compiled.ProgressionLayers

/-!
# Bounds on the compiled packet progression from `Limits` (Plan.md §3 rule 3, §4 S3; T.800 B.12)

`packet_stage` is the compiled counterpart of `PacketLocalWork.preflight_work` and
`parsed_setup`, for the packet stage of one tile of a parsed codestream:

* before the packet check: `indexLimit L`, one pass over the pairs (resolution, component) and two
  units per resolution of each volume. The number of components is never multiplied by the number
  of volumes;
* after it: `traversalLimit L`, four units per resolution of each volume, and `O(log maxPackets)`
  per unit of `maxPackets`. This includes the packet visits and the tests against earlier volumes,
  which `parsed_setup` leaves to `PublicPacketWork`.

`grid_index_work` adds up the index builds of the whole tile grid with the bound of
`Header.checkResolutions`. `indexLimit_le` and `default_limits` compare with the bounds of the
reference meters.
-/

namespace JPEG2000.Spec.Resources.Compiled.PacketIndex

open JPEG2000 JPEG2000.Header JPEG2000.TilePart JPEG2000.Progression
open JPEG2000.Spec.Resources.PacketLocalWork (parsed_levels setupLimit)
open JPEG2000.Spec.HeaderWF (codingOf)
open Tier2Equiv (bind_ok)

/-- Units before the packet check of a tile: volume list, index and packet budget. -/
def indexLimit (L : Limits) : Nat :=
  let r := L.maxDecompLevels + 1
  1 + 2 * L.maxPocEntries + 6 * L.maxComponents + r * (5 + 5 * L.maxComponents) +
    (L.maxPocEntries + 1) * (4 + 2 * r)

/-- Units of the packet iteration of a tile, callback excluded. -/
def traversalLimit (L : Limits) : Nat :=
  (L.maxPocEntries + 1) * (2 + 4 * (L.maxDecompLevels + 1)) +
    (27 + 4 * (L.maxPackets.log2 + 1)) * L.maxPackets

/-- Array slots of the index of a tile. -/
def slotLimit (L : Limits) : Nat := (L.maxDecompLevels + 1) * (6 + 5 * L.maxComponents)

private theorem volume_sum {L : Limits} {g : Layout} {o : Marker.Progression}
    {poc : Array Marker.PocEntry} (levels : g.maxLevels ≤ L.maxDecompLevels)
    (entries : poc.size ≤ L.maxPocEntries) (a n : Nat) :
    ((volumes g o poc).map fun v => a + n * (v.re g - v.resStart)).sum ≤
      (L.maxPocEntries + 1) * (a + n * (L.maxDecompLevels + 1)) := by
  have size : (volumes g o poc).length ≤ L.maxPocEntries + 1 := by
    unfold volumes; split <;> simp <;> omega
  refine Nat.le_trans (sum_mono _ _ (fun _ => a + n * (L.maxDecompLevels + 1)) fun v _ => ?_) ?_
  · have : v.re g ≤ g.maxLevels + 1 := Nat.min_le_right _ _
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega)) a
  · rw [sum_const]; exact Nat.mul_le_mul_right _ size

/-- `packet_stage` for any header with `HeaderFacts`. -/
theorem packet_stage_of {L : Limits} {data : ByteArray} {h : Header} {t g c}
    (facts : HeaderFacts L data h) (layout : Layout.ofHeader h t = .ok (g, c)) :
    ((budgetMeter g c.progression c.poc).1 = iterationWork g c.progression c.poc ∧
      (budgetMeter g c.progression c.poc).2 ≤ indexLimit L) ∧
    indexSlots (Index.build g) ≤ slotLimit L ∧
    (iterationWork g c.progression c.poc ≤ L.maxPackets →
      ∀ {β : Type} (f : β → PacketId → Except Error β) (b : β),
        let q := volumesMeter (Index.build g) g #[] (volumes g c.progression c.poc) f b
        q.1 = forPackets g c.progression c.poc f b ∧ q.2 ≤ traversalLimit L) := by
  have comps := (facts.layout_budget layout).1
  have levels := facts.levels layout
  have entries := (facts.progression layout).2
  refine ⟨⟨(budgetMeter_work ..).1, ?_⟩, ?_, ?_⟩
  · have work := (budgetMeter_work g c.progression c.poc).2
    have vols := volume_sum (o := c.progression) levels entries 4 2
    have index := Nat.mul_le_mul (Nat.add_le_add_right levels 1)
      (show 5 + 5 * g.numComps ≤ 5 + 5 * L.maxComponents by omega)
    unfold indexLimit
    dsimp only
    omega
  · exact Nat.le_trans (index_storage g).2.2
      (Nat.mul_le_mul (Nat.add_le_add_right levels 1) (by omega))
  · intro quota β f b
    obtain ⟨same, work⟩ := traversal_work g c.progression c.poc (facts.layers layout)
      (k := L.maxPackets.log2 + 1) (Nat.le_trans quota (Nat.le_of_lt Nat.lt_log2_self)) f b
    refine ⟨same, Nat.le_trans work (Nat.add_le_add (volume_sum levels entries 2 4) ?_)⟩
    exact Nat.mul_le_mul_left _ quota

/-- **The packet progression of the compiled decoder** on a tile of a parsed codestream.

1. `budgetMeter` returns the checked quantity `iterationWork` within `indexLimit L` units, also
   when the check then refuses the tile.
2. The index holds at most `slotLimit L` slots.
3. After a successful check, `volumesMeter` returns the result of `forPackets` for every callback,
   its first error included, within `traversalLimit L` units plus the callback's own work. -/
theorem packet_stage {L : Limits} {data : ByteArray} {h : Header} {t g c}
    (parsed : Header.parse L data = .ok h) (layout : Layout.ofHeader h t = .ok (g, c)) :
    ((budgetMeter g c.progression c.poc).1 = iterationWork g c.progression c.poc ∧
      (budgetMeter g c.progression c.poc).2 ≤ indexLimit L) ∧
    indexSlots (Index.build g) ≤ slotLimit L ∧
    (iterationWork g c.progression c.poc ≤ L.maxPackets →
      ∀ {β : Type} (f : β → PacketId → Except Error β) (b : β),
        let q := volumesMeter (Index.build g) g #[] (volumes g c.progression c.poc) f b
        q.1 = forPackets g c.progression c.poc f b ∧ q.2 ≤ traversalLimit L) :=
  packet_stage_of (.of_parse parsed) layout

/-! ## The whole tile grid -/

private theorem mapM_all {α β : Type} {f : α → Except Error β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; exact ⟨rfl, fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, ok⟩ := bind_ok ok
    obtain ⟨zs, hz, ok⟩ := bind_ok ok
    cases ok
    refine ⟨congrArg (· + 1) (ih hz).1, ?_⟩
    intro z hz'
    rcases List.mem_cons.1 hz' with rfl | m
    · exact ⟨y, hy⟩
    · exact (ih hz).2 z m

/-- A tile has at most as many components as tile-component-resolutions. -/
theorem comps_le_resolutions {h : Header} {t g c} (layout : Layout.ofHeader h t = .ok (g, c)) :
    g.numComps ≤ (codingOf h t).resolutions := by
  have rows (xs : List CompParams) (a : Nat) :
      a + xs.length ≤ xs.foldl (fun a p => a + (p.levels + 1)) a := by
    induction xs generalizing a with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have := ih (a + (x.levels + 1))
      simp only [List.foldl_cons, List.length_cons]; omega
  have size : g.numComps ≤ (codingOf h t).comps.size := by
    unfold Layout.ofHeader at layout
    dsimp only at layout
    split at layout <;> try contradiction
    obtain ⟨xs, hm, layout⟩ := bind_ok layout
    cases layout
    rw [Array.mapM_eq_mapM_toList] at hm
    cases hl : List.mapM (fun c => Tier2.Geometry.ofHeader h t c)
        (Array.range h.siz.csiz).toList with
    | error e => rw [hl] at hm; cases hm
    | ok ys =>
      rw [hl] at hm
      cases hm
      obtain ⟨count, each⟩ := mapM_all hl
      simp only [Array.length_toList, Array.size_range] at count
      change ys.toArray.size ≤ _
      rw [List.size_toArray, count]
      cases n : h.siz.csiz with
      | zero => exact Nat.zero_le _
      | succ n' =>
        obtain ⟨tc, htc⟩ := each n' (by simp [n])
        exact (Array.getElem?_eq_some_iff.1 (HeaderWF.geom_params htc)).1
  refine Nat.le_trans size ?_
  unfold Coding.resolutions
  rw [← Array.foldl_toList]
  simpa using rows (codingOf h t).comps.toList 0

/-- Units of the index build of tile `t`; a tile without a layout builds none. -/
def tileIndexWork (h : Header) (t : Nat) : Nat :=
  match Layout.ofHeader h t with
  | .ok (g, _) => (indexMeter g).2
  | .error _ => 0

/-- **Index builds of the whole tile grid**: by `Header.checkResolutions` they add up to a
constant times `(maxDecompLevels + 1) × maxCodeBlocks`, not to
`maxTiles × maxComponents × (maxDecompLevels + 1)`. -/
theorem grid_index_work {L : Limits} {data : ByteArray} {h : Header}
    (parsed : Header.parse L data = .ok h) :
    ((List.range (numTiles h.siz)).map (tileIndexWork h)).sum ≤
      (3 + 5 * (L.maxDecompLevels + 1)) * L.maxCodeBlocks +
        5 * (L.maxDecompLevels + 1) * L.maxTiles := by
  have tile (t : Nat) : tileIndexWork h t ≤
      (3 + 5 * (L.maxDecompLevels + 1)) * (codingOf h t).resolutions +
        5 * (L.maxDecompLevels + 1) := by
    unfold tileIndexWork
    split
    · rename_i g c layout
      have comps := comps_le_resolutions layout
      have levels := parsed_levels parsed layout
      have m := Nat.mul_le_mul (Nat.add_le_add_right levels 1) comps
      refine Nat.le_trans (indexMeter_work g).2 ?_
      rw [Nat.mul_add (g.maxLevels + 1), Nat.mul_left_comm (g.maxLevels + 1), Nat.add_mul 3,
        Nat.mul_assoc 5]
      omega
    · exact Nat.zero_le _
  have grid := HeaderResolutions.parse_resolutions parsed
  have tiles : numTiles h.siz ≤ L.maxTiles := (parse_within parsed).2.2.1.2.2.2.1
  have split (xs : List Nat) (a b : Nat) (f : Nat → Nat) :
      (xs.map fun t => a * f t + b).sum = a * (xs.map f).sum + b * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add, Nat.mul_one]
      omega
  refine Nat.le_trans (sum_mono _ _ _ fun t _ => tile t) ?_
  rw [split, List.length_range]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ grid) (Nat.mul_le_mul_left _ tiles)

/-! ## Comparison with the reference meters -/

/-- The bound of `PacketLocalWork.preflight_work` on the reference packet budget. -/
def referenceIndexLimit (L : Limits) : Nat :=
  1 + 2 * L.maxPocEntries + 3 * L.maxComponents + (L.maxPocEntries + 1) *
    (4 + L.maxComponents * (3 + 3 * L.maxComponents + 2 * (L.maxDecompLevels + 1)))

/-- The compiled bound is within a constant of the reference bound for all limits, although it
charges the index build and more steps per pair. It lacks the term
`volumes × maxComponents × maxComponents`. -/
theorem indexLimit_le (L : Limits) (h : 1 ≤ L.maxComponents) :
    indexLimit L ≤ 6 * referenceIndexLimit L := by
  unfold indexLimit referenceIndexLimit
  generalize L.maxComponents = c at *
  generalize L.maxDecompLevels + 1 = r
  generalize L.maxPocEntries = m
  have a : r ≤ c * r := Nat.le_mul_of_pos_left _ h
  have b : c * r ≤ (m + 1) * (c * r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have d := Nat.mul_le_mul_left (m + 1) a
  have e : (m + 1) * (4 + c * (3 + 3 * c + 2 * r)) =
      (m + 1) * 4 + (m + 1) * (c * (3 + 3 * c)) + 2 * ((m + 1) * (c * r)) := by
    rw [Nat.mul_add c, Nat.mul_left_comm c 2, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ 2]
    omega
  have f : r * (5 + 5 * c) = 5 * r + 5 * (c * r) := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm r c]; omega
  have i : (m + 1) * (4 + 2 * r) = (m + 1) * 4 + 2 * ((m + 1) * r) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  dsimp only
  rw [e, f, i]
  omega

/-- Under the default limits the compiled bounds are `2^22` units before the packet check and
`2^31` after it. The reference bounds exceed `2^41` and `2^90`. -/
theorem default_limits :
    indexLimit Limits.default ≤ 2 ^ 22 ∧ 2 ^ 41 ≤ referenceIndexLimit Limits.default ∧
    traversalLimit Limits.default ≤ 2 ^ 31 ∧
    2 ^ 90 ≤ setupLimit Limits.default Limits.default.maxLayers Limits.default.maxPocEntries := by
  decide

end JPEG2000.Spec.Resources.Compiled.PacketIndex
