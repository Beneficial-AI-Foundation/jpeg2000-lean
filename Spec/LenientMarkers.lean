import Spec.LenientHeader
import Spec.Resources.MarkerCount

/-!
# The number of marker segments of a lenient header
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 A.2–A.4)

`parseHeader_markers` and `parseHeader_records`: a header that `Lenient.parseHeader` returns obeys
`Limits.maxMarkerSegments` as a strict header does. The count in the loop state never decreases. It
also covers the tile-parts that are not in the result: a skipped tile-part adds the markers of its
header (`skipped_counted`), and a tile left out later was counted when its tile-parts were read.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart Bytes Marker
open Resources.MarkerCount

private theorem check_ok {L : Limits} {loc : Location} {k : LimitKind} {v : Nat} {u : Unit}
    (h : L.check loc k v = .ok u) : v ≤ L.bound k := (Limits.check_eq_ok_iff ..).1 h

/-- Counting starts from the given number. -/
theorem countMarkers_ge : ∀ (fuel count : Nat) (r : Reader), count ≤ countMarkers fuel count r
  | 0, _, _ => Nat.le_refl _
  | fuel + 1, count, r => by
    unfold countMarkers
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      split
      · exact Nat.le_trans (Nat.le_succ _) (countMarkers_ge fuel _ _)
      split
      · exact Nat.le_succ _
      split
      · exact Nat.le_succ _
      · exact Nat.le_trans (Nat.le_succ _) (countMarkers_ge fuel _ _)

/-- After a failed tile-part the state is still counted. If the loop goes on, the tile-part was
skipped: nothing was stored, and at least its `SOT` was added to the count. -/
theorem salvage_counted {c : Ctx} {main : Nat} {st z : TilePart.State} {r : Reader}
    {next : Option Reader} (hs : Counted c.limits main st) (ok : salvagePart c st r = .ok (z, next)) :
    Counted c.limits main z ∧
      ∀ t, next = some t → z.parts = st.parts ∧ st.markers < z.markers := by
  unfold salvagePart at ok
  obtain ⟨⟨_, r1⟩, h1, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _, r2⟩, h2, ok⟩ := bind_ok ok
  obtain ⟨sot, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨tp, _⟩, _, ok⟩ := bind_ok ok
    obtain ⟨_, room, ok⟩ := bind_ok ok
    have more := countMarkers_ge tp.remaining (st.markers + 1) tp
    split at ok
    · cases ok
      exact ⟨hs, fun _ h => (by cases h)⟩
    · obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      refine ⟨⟨?_, check_ok room, hs.indexed⟩, fun _ _ => ⟨rfl, more⟩⟩
      have := hs.covers
      dsimp only at more ⊢
      omega
  · obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨⟨tp, _⟩, _, ok⟩ := bind_ok ok
    obtain ⟨⟨acc, rd⟩, loop, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨_, count, index⟩ := header_markers loop
    simp only [List.size_toArray, List.length_cons, List.length_nil] at index
    exact ⟨hs.push rfl (by unfold Indexed; dsimp only; omega) rfl count, fun _ h => (by cases h)⟩

/-- The tile-part loop keeps the count. -/
theorem partLoop_counted {c : Ctx} {main : Nat} : ∀ (fuel : Nat) (st : TilePart.State) (r : Reader)
    (a b : Report) (out : TilePart.State), Counted c.limits main st →
    partLoop c fuel st r a = .ok (out, b) → Counted c.limits main out
  | 0, st, r, a, b, out, hs, ok => by
    unfold partLoop at ok
    rcases attempt_ok ok with ⟨_, h, _⟩ | ⟨_, _, _, _, h⟩
    · cases h
    · cases h; exact hs
  | fuel + 1, st, r, a, b, out, hs, ok => by
    unfold partLoop at ok
    have stop {g : Region} {e : Error} (h : attempt g (.error e : Except Error TilePart.State) pure
        (fun _ => pure st) a = .ok (out, b)) : Counted c.limits main out := by
      rcases attempt_ok h with ⟨_, h, _⟩ | ⟨_, _, _, _, h⟩
      · cases h
      · cases h; exact hs
    cases hm : r.u16be with
    | error => rw [hm] at ok; exact stop ok
    | ok q =>
    rw [hm] at ok
    dsimp only at ok
    split at ok
    · cases ok; exact hs
    split at ok
    · exact stop ok
    rcases attempt_ok ok with ⟨⟨st', r'⟩, h, ok⟩ | ⟨_, _, _, a', ok⟩
    · obtain ⟨_, _, parts, hp, count, within, _⟩ := read_markers h
      exact partLoop_counted fuel _ _ _ _ _ (hs.push parts hp count within) ok
    · cases h : salvagePart c st r with
      | ok p =>
        rw [h] at ok
        obtain ⟨st', _ | r'⟩ := p
        · cases ok
          exact (salvage_counted hs h).1
        · exact partLoop_counted fuel _ _ _ _ _ (salvage_counted hs h).1 ok
      | error e =>
        rw [h] at ok
        by_cases l : e.isLimit = true
        · simp only [l, ↓reduceIte] at ok; cases ok
        · simp only [l] at ok; cases ok; exact hs

private theorem salvage_parts {i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (h : salvageTile i ps = some t) : t.parts = ps := by
  unfold salvageTile at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

private theorem tileLoop_markers {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)}
    (hs : ∀ ps ∈ parts, ∀ p ∈ ps, Indexed p) :
    ∀ (k i packets : Nat) (acc : Array Tile) (a b : Report) (out : Array Tile),
      (∀ t ∈ acc, ∀ p ∈ t.parts, Indexed p) →
      tileLoop L corr parts k i packets acc a = .ok (out, b) →
      tileMarkers out ≤ tileMarkers acc + ((parts.toList.drop i).map partMarkers).sum ∧
        ∀ t ∈ out, ∀ p ∈ t.parts, Indexed p
  | 0, _, _, acc, _, _, _, ha, ok => by cases ok; exact ⟨Nat.le_add_right .., ha⟩
  | k + 1, i, packets, acc, a, b, out, ha, ok => by
    have row := row_step (parts := parts) (i := i)
    have push {t : Tile} (same : t.parts = parts[i]?.getD #[]) :
        ∀ x ∈ acc.push t, ∀ p ∈ x.parts, Indexed p := fun x hx => by
      rcases Array.mem_push.1 hx with hx | rfl
      · exact ha x hx
      · rw [same]; exact row_indexed hs
    unfold tileLoop at ok
    dsimp only at ok
    split at ok
    · have h := tileLoop_markers hs k _ _ _ _ _ _ ha ok
      exact ⟨by omega, h.2⟩
    rcases attempt_ok ok with ⟨t, ht, ok⟩ | ⟨_, _, _, _, ok⟩
    · obtain ⟨_, _, _, ok⟩ := run_ok ok
      have same := assemble_parts ht
      have h := tileLoop_markers hs k _ _ _ _ _ _ (push same) ok
      rw [tileMarkers_push, same] at h
      exact ⟨by omega, h.2⟩
    · cases ht : salvageTile i (parts[i]?.getD #[]) with
      | some t =>
        rw [ht] at ok
        have same := salvage_parts ht
        have h := tileLoop_markers hs k _ _ _ _ _ _ (push same) ok
        rw [tileMarkers_push, same] at h
        exact ⟨by omega, h.2⟩
      | none =>
        rw [ht] at ok
        have h := tileLoop_markers hs k _ _ _ _ _ _ ha ok
        exact ⟨by omega, h.2⟩

private theorem partMarkers_trim (o : Bool) (ps : Array TilePartHeader) :
    partMarkers (ps.map (·.trim o)) = partMarkers ps := by
  unfold partMarkers
  rw [Array.toList_map, List.map_map]
  rfl

private theorem tileMarkers_trim (o : Bool) (ts : Array Tile) :
    tileMarkers (ts.map (·.trim o)) = tileMarkers ts := by
  unfold tileMarkers
  rw [Array.toList_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => partMarkers_trim o t.parts)

private theorem trim_indexed (o : Bool) {ts : Array Tile} (h : ∀ t ∈ ts, ∀ p ∈ t.parts, Indexed p) :
    ∀ t ∈ ts.map (·.trim o), ∀ p ∈ t.parts, Indexed p := by
  intro t ht p hp
  obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 ht
  obtain ⟨q, hq, rfl⟩ := Array.mem_map.1 hp
  have := h u hu q hq
  cases o
  · exact this
  · simpa [Indexed, TilePartHeader.trim, trimSegs] using this

private theorem mergeTiles_markers {ppm : Bool} {f : Tile → Except Error TileParams}
    (hf : ∀ t tp, f t = .ok tp → tp.tile = t) :
    ∀ (ts : List Tile) (acc : Array TileParams) (a b : Report) (out : Array TileParams),
      mergeTiles ppm f ts acc a = .ok (out, b) →
      (out.toList.map (partMarkers ·.tile.parts)).sum ≤
        (acc.toList.map (partMarkers ·.tile.parts)).sum + (ts.map (partMarkers ·.parts)).sum
  | [], acc, _, _, _, ok => by cases ok; exact Nat.le_add_right ..
  | t :: ts, acc, a, b, out, ok => by
    unfold mergeTiles at ok
    rcases attempt_ok ok with ⟨tp, h, ok⟩ | ⟨_, _, _, _, ok⟩
    · have ih := mergeTiles_markers hf ts _ _ _ _ ok
      rw [Array.toList_push, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, hf t tp h] at ih
      simp only [List.map_cons, List.sum_cons]; omega
    · split at ok
      · cases ok
      · have ih := mergeTiles_markers hf ts _ _ _ _ ok
        simp only [List.map_cons, List.sum_cons]; omega

/-! ## The header -/

private theorem parsed {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) :
    headerMarkers h ≤ L.maxMarkerSegments ∧ headerRecords h ≤ 2 * headerMarkers h := by
  unfold parseHeader at ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨mh, rest⟩, _, main, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨⟨_, _⟩, _, _, ok⟩ := run_ok ok
  obtain ⟨tiles, _, parts, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨tps, _, merge, ok⟩ := run_ok ok
  iterate 2 obtain ⟨_, _, _, ok⟩ := run_ok ok
  cases ok
  obtain ⟨count, records⟩ := main_markers (lift_ok main)
  unfold tileParts at parts
  obtain ⟨_, _, _, parts⟩ := run_ok parts
  obtain ⟨st, _, loop, parts⟩ := run_ok parts
  obtain ⟨ts, _, parts, last⟩ := run_ok parts
  cases last
  have hs := partLoop_counted (main := mh.markers.size) _ _ _ _ _ _ (counted_start count) loop
  obtain ⟨all, indexed⟩ := tileLoop_markers hs.indexed _ _ _ _ _ _ _ (by simp) parts
  rw [← tileMarkers_trim (L.maxPackets < gridPlt st.parts)] at all
  replace indexed := trim_indexed (L.maxPackets < gridPlt st.parts) indexed
  have own : ∀ ov d t tp, tileParams mh ov d t = .ok tp → tp.tile = t := by
    intro ov d t tp h
    unfold tileParams at h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; rfl
  have less := mergeTiles_markers (own _ _) _ _ _ _ _ merge
  have covers := hs.covers
  have within := hs.within
  constructor
  · unfold headerMarkers
    simp only [tileMarkers, List.map_nil, List.sum_nil, List.drop_zero] at all less
    dsimp only at within ⊢
    omega
  · refine headerRecords_le records fun tp mem => ?_
    exact (mergeTiles_ok (P := fun tp => ∀ p ∈ tp.tile.parts, Indexed p) _ _ _ _ _ (by
      intro t ht tp h
      rw [own _ _ t tp h]; exact indexed t (by simpa using ht)) (by simp) merge).1 tp (by simpa using mem)

/-- A header that the lenient parser returns has at most `Limits.maxMarkerSegments` markers, over the
main header and all tile-part headers. -/
theorem parseHeader_markers {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) : headerMarkers h ≤ L.maxMarkerSegments := (parsed ok).1

/-- It stores at most two top-level records for each marker the limit allows. -/
theorem parseHeader_records {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) : headerRecords h ≤ 2 * L.maxMarkerSegments :=
  Nat.le_trans (parsed ok).2 (Nat.mul_le_mul_left 2 (parsed ok).1)

end JPEG2000.Spec.Lenient
