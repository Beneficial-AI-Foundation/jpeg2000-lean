import Spec.HeaderResolutions
import Spec.LenientHeader

/-!
# The tile-component-resolution count of a lenient header
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 A.6 (precedence), A.6.1, A.6.2, B.3, B.5)

Task 9.22. `parseHeader_resolutions` is `HeaderResolutions.parse_resolutions` for
`Lenient.parseHeader`: `Σ_t Σ_c (NL_{t,c} + 1)` over the tile grid is at most `maxCodeBlocks`, with the
coding that every later stage uses. A tile that `mergeTiles` left out counts with the main header's
coding, which may have more levels than its own headers declared.

* `tileParts_indices`: the tiles have distinct indices inside the grid.
* `mergeTiles_sublist`: the merged tiles are some of them, in order.
* `checkMerged_ok`: after both checks, `checkResolutions` accepts the merged tiles. If their number
  is the number of tiles, they are all the tiles, and the first check has counted them.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart Bytes Marker

private theorem assembled_index {corr : Bool} {i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (ok : assembleTile corr i ps = .ok t) : t.index = i := by
  unfold assembleTile at ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals repeat' obtain ⟨_, _, ok⟩ := bind_ok ok
  all_goals cases ok; rfl

private theorem salvaged_index {i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (ok : salvageTile i ps = some t) : t.index = i := by
  unfold salvageTile at ok
  dsimp only at ok
  split at ok <;> cases ok
  rfl

/-- The indices of `ts` are distinct and below `n`. -/
private def Indexed (ts : Array Tile) (n : Nat) : Prop :=
  (∀ t ∈ ts, t.index < n) ∧ (ts.toList.map Tile.index).Nodup

private theorem Indexed.up {ts : Array Tile} {n : Nat} (h : Indexed ts n) : Indexed ts (n + 1) :=
  ⟨fun t ht => Nat.lt_succ_of_lt (h.1 t ht), h.2⟩

private theorem Indexed.push {ts : Array Tile} {t : Tile} (h : Indexed ts t.index) :
    Indexed (ts.push t) (t.index + 1) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases Array.mem_push.1 hx with hx | rfl
    · exact Nat.lt_succ_of_lt (h.1 x hx)
    · exact Nat.lt_succ_self _
  · rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨h.2, by simp, fun x hx y hy => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    have := h.1 v (by simpa using hv)
    omega

private theorem tileLoop_indices {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)} :
    ∀ (k i packets : Nat) (acc : Array Tile) (a b : Report) (out : Array Tile), Indexed acc i →
      tileLoop L corr parts k i packets acc a = .ok (out, b) → Indexed out (i + k)
  | 0, _, _, _, _, _, _, ha, ok => by cases ok; exact ha
  | k + 1, i, packets, acc, a, b, out, ha, ok => by
    unfold tileLoop at ok
    dsimp only at ok
    rw [show i + (k + 1) = i + 1 + k by omega]
    split at ok
    · exact tileLoop_indices k _ _ _ _ _ _ ha.up ok
    rcases attempt_ok ok with ⟨t, h, ok⟩ | ⟨_, _, _, _, ok⟩
    · obtain ⟨_, _, _, ok⟩ := run_ok ok
      obtain rfl := assembled_index h
      exact tileLoop_indices k _ _ _ _ _ _ ha.push ok
    · cases h : salvageTile i (parts[i]?.getD #[]) with
      | some t =>
        rw [h] at ok
        obtain rfl := salvaged_index h
        exact tileLoop_indices k _ _ _ _ _ _ ha.push ok
      | none =>
        rw [h] at ok
        exact tileLoop_indices k _ _ _ _ _ _ ha.up ok

/-- The tiles that the lenient reader returns have distinct indices inside the grid. -/
theorem tileParts_indices {L : Limits} {mh : MainHeader} {r : Reader} {a b : Report}
    {tiles : Array Tile} (ok : tileParts L mh r a = .ok (tiles, b)) :
    (∀ t ∈ tiles, t.index < numTiles mh.siz) ∧ (tiles.toList.map Tile.index).Nodup := by
  unfold tileParts at ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨ts, _, ok, last⟩ := run_ok ok
  cases last
  have := tileLoop_indices _ _ _ _ _ _ _ ⟨by simp, by simp⟩ ok
  rw [Nat.zero_add] at this
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 ht
    exact this.1 u hu
  · rw [Array.toList_map, List.map_map]
    exact this.2

/-- The merged tiles are a sublist of the listed ones, if the merge keeps the tile in its record. -/
theorem mergeTiles_sublist {ppm : Bool} {f : Tile → Except Error TileParams}
    (keeps : ∀ t tp, f t = .ok tp → tp.tile = t) :
    ∀ (ts : List Tile) (acc : Array TileParams) (a b : Report) (out : Array TileParams),
      mergeTiles ppm f ts acc a = .ok (out, b) →
      ∃ us, us.Sublist ts ∧ out.toList.map (·.tile) = acc.toList.map (·.tile) ++ us
  | [], _, _, _, _, ok => by cases ok; exact ⟨[], .slnil, by simp⟩
  | t :: ts, acc, a, b, out, ok => by
    unfold mergeTiles at ok
    rcases attempt_ok ok with ⟨tp, h, ok⟩ | ⟨_, _, _, _, ok⟩
    · obtain ⟨us, sub, eq⟩ := mergeTiles_sublist keeps ts _ _ _ _ ok
      exact ⟨t :: us, sub.cons_cons t, by simp [eq, keeps t tp h]⟩
    · split at ok
      · cases ok
      · obtain ⟨us, sub, eq⟩ := mergeTiles_sublist keeps ts _ _ _ _ ok
        exact ⟨us, sub.cons t, eq⟩

/-- After the check before the merge and the one after it, `checkResolutions` accepts the merged
tiles, whether or not a tile was left out. -/
theorem checkMerged_ok {L : Limits} {s : SIZ} {d : Coding} {tiles : Array Tile}
    {tps : Array TileParams} (before : checkResolutions L s d tiles = .ok ())
    (sub : (tps.toList.map (·.tile)).Sublist tiles.toList)
    (after : checkMerged L s d tiles.size tps = .ok ()) :
    checkResolutions L s d (tps.map (·.tile)) = .ok () := by
  unfold checkMerged at after
  split at after
  · rename_i size
    have all : tps.map (·.tile) = tiles :=
      Array.toList_inj.1 (by rw [Array.toList_map]; exact sub.eq_of_length (by simpa using size))
    rw [all]; exact before
  · exact after

/-- **The bound on per-resolution work for the lenient decoder** (S3, task 9.22): a header that
`Lenient.parseHeader` returns has at most `maxCodeBlocks` tile-component-resolutions over the whole
grid, tiles that were left out included. -/
theorem parseHeader_resolutions {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) :
    HeaderResolutions.gridResolutions h ≤ L.maxCodeBlocks := by
  unfold parseHeader at ok
  obtain ⟨c, _, _, ok⟩ := run_ok ok
  obtain ⟨rd, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨mh, rest⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨d, _, md, ok⟩ := run_ok ok
  obtain ⟨⟨tlm, ppm⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨tiles, _, ht, ok⟩ := run_ok ok
  obtain ⟨_, _, before, ok⟩ := run_ok ok
  obtain ⟨ov, _, hov, ok⟩ := run_ok ok
  obtain ⟨tps, _, hmerge, ok⟩ := run_ok ok
  obtain ⟨_, _, after, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  cases ok
  have made {t : Tile} {tp : TileParams} (hf : tileParams mh ov d t = .ok tp) :
      tp.tile = t ∧ tp.index = tp.tile.index ∧ tileCoding mh ov d tp.tile = .ok tp.coding := by
    unfold tileParams at hf
    obtain ⟨cd, hc, hf⟩ := bind_ok hf
    cases hf
    exact ⟨rfl, rfl, hc⟩
  obtain ⟨us, sub, eq⟩ := mergeTiles_sublist (fun t tp hf => (made hf).1) _ _ _ _ _ hmerge
  rw [List.map_nil, List.nil_append] at eq
  subst eq
  obtain ⟨range, nodup⟩ := tileParts_indices ht
  have merged := (mergeTiles_ok (P := fun tp => tp.index = tp.tile.index ∧
    tileCoding mh ov d tp.tile = .ok tp.coding) _ _ _ _ _ (fun _ _ _ hf => (made hf).2)
    (by simp) hmerge).1
  refine HeaderResolutions.grid_le (lift_ok hov) (lift_ok md) merged (fun tp mem => ?_) ?_
    (checkMerged_ok (lift_ok before) sub (lift_ok after)) rfl rfl rfl
  · exact range _ (by simpa using sub.subset (List.mem_map_of_mem (Array.mem_toList_iff.2 mem)))
  · have := nodup.sublist (sub.map Tile.index)
    rwa [List.map_map] at this

end JPEG2000.Spec.Lenient
