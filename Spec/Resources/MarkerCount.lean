import Spec.Resources.HeaderWork

/-!
# The number of marker segments of a parsed header (Plan.md §3 rule 3, §4 theorem S3; T.800 A.2–A.4)

`Limits.maxMarkerSegments` bounds the markers of the main header and of all tile-part headers
together. The parsers index every marker they read (`MainHeader.markers`, `TilePartHeader.markers`)
and keep at most one more record for it. So the limit bounds what a parsed header stores:

* `parse_markers`: a header that `Header.parse` returns has at most `maxMarkerSegments` markers;
* `parse_records`: it has at most twice as many top-level records, index entries included;
* `Spec/LenientMarkers.lean` has the same two theorems for the lenient parser.

A record may hold an array of its own. Its size follows from the segment (at most 97 steps for
`QCC`, 33 precincts for `COC`) or from another limit (`POC`, `TLM`). The lengths of a `PLT` segment
are the exception: they are counted against `maxPackets` only when the tiles are assembled.
-/

namespace JPEG2000.Spec.Resources.MarkerCount

open JPEG2000 Bytes Marker TilePart
open Tier2Equiv (bind_ok)

/-! ## Counts -/

/-- Markers of a list of tile-parts. -/
def partMarkers (ps : Array TilePartHeader) : Nat := (ps.toList.map (·.markers.size)).sum

/-- Markers of the headers of some tiles. -/
def tileMarkers (ts : Array Tile) : Nat := (ts.toList.map (partMarkers ·.parts)).sum

/-- Markers of the main header and of all tile-part headers. -/
def headerMarkers (h : Header.Header) : Nat :=
  h.main.markers.size + (h.tiles.toList.map (partMarkers ·.tile.parts)).sum

/-- Top-level records of a main header: the index entry of every marker, and the segments. -/
def mainRecords (mh : MainHeader) : Nat :=
  mh.markers.size + mh.coc.size + mh.qcc.size + mh.rgn.size + mh.poc.size + mh.com.size +
    mh.pointers.size + mh.unknown.size

/-- Top-level records of a list of tile-parts. -/
def partRecords (ps : Array TilePartHeader) : Nat :=
  (ps.toList.map fun p => p.markers.size + p.segments.size).sum

/-- Top-level records of the main header and of all tile-part headers. -/
def headerRecords (h : Header.Header) : Nat :=
  mainRecords h.main + (h.tiles.toList.map (partRecords ·.tile.parts)).sum

/-- Every segment of the tile-part has its marker in the index, and so have `SOT` and `SOD`. -/
def Indexed (p : TilePartHeader) : Prop := p.segments.size + 2 ≤ p.markers.size

/-! ## Main header -/

private theorem main_kept {L : Limits} {c : Nat} {a z : Acc} {m : UInt16} {b : Reader}
    (ok : addSegment L c a m b = .ok z) : z.markers = a.markers := by
  unfold addSegment at ok
  by_cases hm : m == Code.COD
  · rw [ite_eq_left hm] at ok
    iterate 2 obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; rfl
  rw [ite_eq_right hm] at ok
  repeat' first | (split at ok <;> try contradiction) | (obtain ⟨_, _, ok⟩ := bind_ok ok)
  all_goals cases ok; rfl

private theorem main_loop {L : Limits} {c f : Nat} {a z : Acc} {r t : Reader}
    (ok : segmentLoop L c f a r = .ok (z, t)) :
    (z = a ∨ z.markers.size ≤ L.maxMarkerSegments) ∧
      (HeaderWork.mainSlots a ≤ 2 * a.markers.size → HeaderWork.mainSlots z ≤ 2 * z.markers.size) := by
  induction f generalizing a r with
  | zero => cases ok
  | succ f ih =>
    simp only [segmentLoop] at ok
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact ⟨.inl rfl, id⟩
    split at ok <;> try contradiction
    rename_i room
    split at ok <;> try contradiction
    split at ok
    · obtain ⟨count, slots⟩ := ih ok
      refine ⟨.inr ?_, fun h => slots ?_⟩
      · rcases count with rfl | h
        · simp only [Array.size_push]; omega
        · exact h
      · simp only [HeaderWork.mainSlots, Array.size_push] at h ⊢; omega
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i add
    have kept := main_kept add
    have more := HeaderWork.main_add add
    obtain ⟨count, slots⟩ := ih ok
    refine ⟨.inr ?_, fun h => slots ?_⟩
    · rcases count with rfl | h
      · rw [kept]; simp only [Array.size_push]; omega
      · exact h
    · rw [kept]; simp only [HeaderWork.mainSlots, Array.size_push] at h more ⊢; omega

/-- A parsed main header has at most `maxMarkerSegments` markers, and at most one further record for
each of them. -/
theorem main_markers {L : Limits} {r t : Reader} {mh : MainHeader}
    (ok : parseMainHeader L r = .ok (mh, t)) :
    mh.markers.size ≤ L.maxMarkerSegments ∧ mainRecords mh ≤ 2 * mh.markers.size := by
  unfold parseMainHeader at ok
  iterate 6 obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨a, _⟩, loop, ok⟩ := bind_ok ok
  obtain ⟨count, slots⟩ := main_loop loop
  cases hc : a.cod <;> simp only [hc] at ok <;> try contradiction
  cases hq : a.qcd <;> simp only [hq] at ok <;> try contradiction
  cases ok
  refine ⟨?_, slots (by simp [HeaderWork.mainSlots])⟩
  rcases count with rfl | h
  · cases hc
  · exact h

/-- Every marker of the main header lies before the reader that the parser returns. -/
theorem main_position {L : Limits} {r t : Reader} {mh : MainHeader}
    (ok : parseMainHeader L r = .ok (mh, t)) : mh.markers.size ≤ t.pos := by
  unfold parseMainHeader at ok
  obtain ⟨⟨_, _⟩, h1, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _⟩, h2, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _, r3⟩, h3, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨a, _⟩, loop, ok⟩ := bind_ok ok
  cases hc : a.cod <;> simp only [hc] at ok <;> try contradiction
  cases hq : a.qcd <;> simp only [hq] at ok <;> try contradiction
  cases ok
  obtain ⟨slots, _, stop⟩ := HeaderWork.segmentLoop_storage loop
  have p1 := (Reader.u16be_pos h1).1
  have p2 := (Reader.u16be_pos h2).1
  have p3 := (HeaderWork.readSegment_extent h3).2.2.2.2.2.1
  have in3 := r3.pos_le
  have in4 := Reader.pos_le t
  simp [HeaderWork.mainSlots, Reader.remaining] at slots
  dsimp only
  omega

/-! ## Tile-part headers -/

/-- Storing a segment changes neither the index nor the count of the earlier headers. -/
theorem tile_kept {L : Limits} {c : Nat} {first ppm : Bool} {a z : TPAcc} {m : UInt16} {b : Reader}
    (ok : addTileSegment L c first ppm a m b = .ok z) : z.before = a.before ∧ z.markers = a.markers := by
  unfold addTileSegment at ok
  repeat' first | (split at ok <;> try contradiction) | (obtain ⟨_, _, ok⟩ := bind_ok ok)
  all_goals cases ok; exact ⟨rfl, rfl⟩

/-- A tile-part header that was read to its `SOD` fits the limit together with all earlier headers. -/
theorem header_markers {L : Limits} {c f : Nat} {first ppm : Bool} {a z : TPAcc} {r t : Reader}
    (ok : headerLoop L c first ppm f a r = .ok (z, t)) :
    z.before = a.before ∧ a.before + z.markers.size ≤ L.maxMarkerSegments ∧
      a.markers.size + z.segments.size + 1 ≤ a.segments.size + z.markers.size := by
  induction f generalizing a r with
  | zero => cases ok
  | succ f ih =>
    simp only [headerLoop] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i room
    split at ok
    · cases ok; simp only [Array.size_push]; exact ⟨trivial, by omega, by omega⟩
    split at ok <;> try contradiction
    split at ok
    · have h := ih ok
      simp only [Array.size_push] at h
      exact ⟨h.1, h.2.1, by omega⟩
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i add
    obtain ⟨before, marks⟩ := tile_kept add
    have size := (HeaderWork.tile_add add).1
    have h := ih ok
    rw [before, marks] at h
    simp only [Array.size_push] at h size
    exact ⟨h.1, h.2.1, by omega⟩

/-- What one admitted tile-part does to the state: its markers are added to the count, which stays
within the limit. -/
theorem read_markers {c : Ctx} {st z : State} {r t : Reader} (ok : readTilePart c st r = .ok (z, t)) :
    ∃ (i : Nat) (p : TilePartHeader), z.parts = st.parts.modify i (·.push p) ∧ Indexed p ∧
      z.markers = st.markers + p.markers.size ∧ z.markers ≤ c.limits.maxMarkerSegments ∧
      p.markers.size + r.pos ≤ t.pos := by
  unfold readTilePart at ok
  obtain ⟨⟨_, r1⟩, h1, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _, r2⟩, h2, ok⟩ := bind_ok ok
  iterate 7 obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [pure_bind] at ok
    obtain ⟨⟨tp, next⟩, take, ok⟩ := bind_ok ok
    obtain ⟨⟨acc, rd⟩, loop, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨_, count, index⟩ := header_markers loop
    obtain ⟨slots, _, stop⟩ := HeaderWork.tileHeaderLoop_storage loop
    have p1 := (Reader.u16be_pos h1).1
    have p2 := (HeaderWork.readSegment_extent h2).2.2.2.2.2
    have p3 := Reader.take_spec take
    have in1 := tp.pos_le
    have in2 := rd.pos_le
    simp only [List.size_toArray, List.length_cons, List.length_nil, Reader.remaining] at index slots
    exact ⟨_, _, rfl, by unfold Indexed; dsimp only; omega, rfl, count, by dsimp only; omega⟩

/-- Every marker counted so far lies before the next tile-part. -/
theorem read_position {c : Ctx} {st z : State} {r t : Reader} (seen : st.markers ≤ r.pos)
    (ok : readTilePart c st r = .ok (z, t)) : z.markers ≤ t.pos := by
  obtain ⟨_, _, _, _, count, _, place⟩ := read_markers ok
  omega

/-! ## The state of the tile-part loop -/

/-- The markers of `mh` and of the tile-parts of `st` are counted, the count is within the limit,
and every segment has its marker. -/
structure Counted (L : Limits) (main : Nat) (st : State) : Prop where
  /-- The count covers the main header and every retained tile-part. -/
  covers : main + (st.parts.toList.map partMarkers).sum ≤ st.markers
  /-- The count is within the limit. -/
  within : st.markers ≤ L.maxMarkerSegments
  /-- Every retained tile-part indexes its segments. -/
  indexed : ∀ ps ∈ st.parts, ∀ p ∈ ps, Indexed p

private theorem sum_modify (p : TilePartHeader) : ∀ (xs : List (Array TilePartHeader)) (i : Nat),
    ((xs.modify i (·.push p)).map partMarkers).sum ≤ (xs.map partMarkers).sum + p.markers.size
  | [], i => by simp
  | x :: xs, 0 => by simp [partMarkers]; omega
  | x :: xs, i + 1 => by
    have := sum_modify p xs i
    simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]; omega

/-- One more tile-part, with its markers added to the count, keeps the state counted. -/
theorem Counted.push {L : Limits} {main i : Nat} {st z : State} {p : TilePartHeader}
    (hs : Counted L main st) (parts : z.parts = st.parts.modify i (·.push p)) (hp : Indexed p)
    (count : z.markers = st.markers + p.markers.size) (within : z.markers ≤ L.maxMarkerSegments) :
    Counted L main z := by
  refine ⟨?_, within, ?_⟩
  · have old := hs.covers
    have new := sum_modify p st.parts.toList i
    rw [parts, Array.toList_modify]; omega
  · intro ps hps
    rw [parts] at hps
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hps
    have old := hs.indexed _ (Array.getElem_mem (xs := st.parts) (i := j) (by simpa using hj))
    simp only [Array.getElem_modify]
    split
    · intro q hq
      rcases Array.mem_push.1 hq with h | rfl
      · exact old q h
      · exact hp
    · exact old

/-- The state before the first tile-part is counted. -/
theorem counted_start {L : Limits} {main n e : Nat} (h : main ≤ L.maxMarkerSegments) :
    Counted L main { parts := Array.replicate n #[], total := 0, pocEntries := e, markers := main } := by
  refine ⟨?_, h, ?_⟩
  · simp [partMarkers]
  · intro ps hps p hp
    obtain ⟨_, rfl⟩ := Array.mem_replicate.1 hps
    simp at hp

private theorem loop_counted {c : Ctx} {main f : Nat} {st z : State} {r : Reader}
    (hs : Counted c.limits main st) (ok : tilePartLoop c f st r = .ok z) : Counted c.limits main z := by
  induction f generalizing st r with
  | zero => cases ok
  | succ f ih =>
    simp only [tilePartLoop] at ok
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact hs
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i step
    obtain ⟨_, _, parts, hp, count, within, _⟩ := read_markers step
    exact ih (hs.push parts hp count within) ok

/-! ## Tiles -/

/-- The markers of the rows from `i` on are those of row `i` and those of the later rows. -/
theorem row_step {parts : Array (Array TilePartHeader)} {i : Nat} :
    ((parts.toList.drop i).map partMarkers).sum =
      partMarkers (parts[i]?.getD #[]) + ((parts.toList.drop (i + 1)).map partMarkers).sum := by
  by_cases h : i < parts.size
  · rw [List.drop_eq_getElem_cons (by simpa using h)]
    simp [h]
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp [h, partMarkers]

/-- The tile-parts of a row are counted ones. -/
theorem row_indexed {parts : Array (Array TilePartHeader)} {i : Nat}
    (hs : ∀ ps ∈ parts, ∀ p ∈ ps, Indexed p) : ∀ p ∈ parts[i]?.getD #[], Indexed p := by
  cases h : parts[i]? with
  | none => simp
  | some ps => exact hs ps (Array.mem_of_getElem? h)

/-- One more tile adds the markers of its tile-parts. -/
theorem tileMarkers_push (ts : Array Tile) (t : Tile) :
    tileMarkers (ts.push t) = tileMarkers ts + partMarkers t.parts := by
  simp [tileMarkers]

/-- An assembled tile keeps its tile-parts. -/
theorem assemble_parts {corr : Bool} {i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (ok : assembleTile corr i ps = .ok t) : t.parts = ps := by
  unfold assembleTile at ok
  dsimp only at ok
  repeat' first | (split at ok <;> try contradiction) | (obtain ⟨_, _, ok⟩ := bind_ok ok)
  all_goals cases ok; rfl

private theorem assemble_markers {L : Limits} {corr : Bool} {parts : Array (Array TilePartHeader)}
    (hs : ∀ ps ∈ parts, ∀ p ∈ ps, Indexed p) {n i packets : Nat} {acc out : Array Tile}
    (ha : ∀ t ∈ acc, ∀ p ∈ t.parts, Indexed p)
    (ok : assembleTiles L corr parts n i packets acc = .ok out) :
    tileMarkers out ≤ tileMarkers acc + ((parts.toList.drop i).map partMarkers).sum ∧
      ∀ t ∈ out, ∀ p ∈ t.parts, Indexed p := by
  induction n generalizing i packets acc with
  | zero => cases ok; exact ⟨Nat.le_add_right .., ha⟩
  | succ n ih =>
    have row := row_step (parts := parts) (i := i)
    simp only [assembleTiles] at ok
    split at ok
    · have h := ih ha ok
      exact ⟨by omega, h.2⟩
    split at ok <;> try contradiction
    rename_i t ht
    split at ok <;> try contradiction
    have same := assemble_parts ht
    have h := ih (acc := acc.push t) (by
      intro u hu
      rcases Array.mem_push.1 hu with h | rfl
      · exact ha u h
      · rw [same]; exact row_indexed hs) ok
    rw [tileMarkers_push, same] at h
    exact ⟨by omega, h.2⟩

/-- The tiles of the strict parser: all their markers together with those of the main header are
within the limit. -/
theorem tileParts_markers {L : Limits} {mh : MainHeader} {r : Reader} {ts : Array Tile}
    (main : mh.markers.size ≤ L.maxMarkerSegments) (ok : parseTileParts L mh r = .ok ts) :
    mh.markers.size + tileMarkers ts ≤ L.maxMarkerSegments ∧ ∀ t ∈ ts, ∀ p ∈ t.parts, Indexed p := by
  unfold parseTileParts at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨st, loop, ok⟩ := bind_ok ok
  have hs := loop_counted (main := mh.markers.size) (counted_start main) loop
  have h := assemble_markers hs.indexed (by simp) ok
  have covers := hs.covers
  have within := hs.within
  simp only [tileMarkers, List.map_nil, List.sum_nil, List.drop_zero] at h covers ⊢
  dsimp only at within
  exact ⟨by omega, h.2⟩

/-! ## The parsed header -/

/-- Records of indexed tile-parts, in terms of their markers. -/
theorem records_le {ps : Array TilePartHeader} (h : ∀ p ∈ ps, Indexed p) :
    partRecords ps ≤ 2 * partMarkers ps := by
  have go : ∀ xs : List TilePartHeader, (∀ p ∈ xs, Indexed p) →
      (xs.map fun p => p.markers.size + p.segments.size).sum ≤ 2 * (xs.map (·.markers.size)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      have hx := h x (by simp)
      have := ih fun p hp => h p (by simp [hp])
      unfold Indexed at hx
      simp only [List.map_cons, List.sum_cons]; omega
  exact go _ fun p hp => h p (Array.mem_toList_iff.1 hp)

/-- Records of a header whose tile-parts are indexed. -/
theorem headerRecords_le {h : Header.Header} (main : mainRecords h.main ≤ 2 * h.main.markers.size)
    (tiles : ∀ tp ∈ h.tiles.toList, ∀ p ∈ tp.tile.parts, Indexed p) :
    headerRecords h ≤ 2 * headerMarkers h := by
  have go : ∀ xs : List Header.TileParams, (∀ tp ∈ xs, ∀ p ∈ tp.tile.parts, Indexed p) →
      (xs.map (partRecords ·.tile.parts)).sum ≤ 2 * (xs.map (partMarkers ·.tile.parts)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      have := records_le (h x (by simp))
      have := ih fun p hp => h p (by simp [hp])
      simp only [List.map_cons, List.sum_cons]; omega
  have := go _ tiles
  unfold headerRecords headerMarkers
  omega

private theorem map_ok {α β : Type} {x : Except Error α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

private theorem mapM_tiles {f : Tile → Except Error Header.TileParams}
    (hf : ∀ t tp, f t = .ok tp → tp.tile = t) :
    ∀ (ts : List Tile) (out : List Header.TileParams), ts.mapM f = .ok out → out.map (·.tile) = ts
  | [], out, h => by cases h; rfl
  | t :: ts, out, h => by
    rw [List.mapM_cons] at h
    obtain ⟨tp, h1, h⟩ := bind_ok h
    obtain ⟨tps, h2, h⟩ := bind_ok h
    cases h
    rw [List.map_cons, hf t tp h1, mapM_tiles hf ts tps h2]

private theorem parsed {L : Limits} {data : ByteArray} {h : Header.Header}
    (ok : Header.parse L data = .ok h) :
    headerMarkers h ≤ L.maxMarkerSegments ∧ headerRecords h ≤ 2 * headerMarkers h := by
  unfold Header.parse at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  unfold Header.parseCodestreamIn at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨mh, _⟩, main, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok ok
  obtain ⟨ts, parts, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨tps, merge, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  obtain ⟨count, records⟩ := main_markers main
  obtain ⟨all, indexed⟩ := tileParts_markers count parts
  rw [Array.mapM_eq_mapM_toList] at merge
  obtain ⟨out, hm, rfl⟩ := map_ok merge
  have same : out.map (·.tile) = ts.toList := by
    refine mapM_tiles ?_ _ _ hm
    intro t tp h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h; rfl
  constructor
  · unfold tileMarkers at all
    rw [← same, List.map_map] at all
    exact all
  · refine headerRecords_le records fun tp htp => indexed tp.tile ?_
    rw [← Array.mem_toList_iff, ← same]
    exact List.mem_map_of_mem htp

/-- A header that the strict parser returns has at most `Limits.maxMarkerSegments` markers, over the
main header and all tile-part headers. -/
theorem parse_markers {L : Limits} {data : ByteArray} {h : Header.Header}
    (ok : Header.parse L data = .ok h) : headerMarkers h ≤ L.maxMarkerSegments := (parsed ok).1

/-- It stores at most two top-level records for each marker the limit allows. -/
theorem parse_records {L : Limits} {data : ByteArray} {h : Header.Header}
    (ok : Header.parse L data = .ok h) : headerRecords h ≤ 2 * L.maxMarkerSegments :=
  Nat.le_trans (parsed ok).2 (Nat.mul_le_mul_left 2 (parsed ok).1)

end JPEG2000.Spec.Resources.MarkerCount
