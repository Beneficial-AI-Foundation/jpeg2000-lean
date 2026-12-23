import Spec.LenientWork
import Spec.Resources.CodingBounds
import Spec.Resources.HeaderFacts

/-!
# The header facts of the resource meters for the lenient parser
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 A.4, A.6, A.7)

`parseHeader_facts`: a header that `Lenient.parseHeader` returns satisfies
`Resources.HeaderFacts`, as a header of the strict parser does. So the general step meters of
`Spec/Resources` apply to a header from which damaged tile-parts and tiles were removed.

The proof has one step for a recorded tile-part (`Added`), which covers the strict reader and the
repair of a truncated tile-part, and one invariant of the loop state (`PartsOk`). A skipped
tile-part changes only the total count.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart Bytes Marker
open Resources (HeaderFacts)
open Resources.ProgressionFields (partEntryCount entryCount entryCount_push)
open Resources.Compiled.PacketIndex (PartLayers Layered)
open Resources.ProgressionFields (Bounded)
open HeaderWF (SegmentRead)

/-! ## Steps of the report monad -/

/-- A successful bind has a successful first step. -/
theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A strict step that succeeds in `LM` succeeds. -/
theorem lift_ok {α : Type} {x : Except Error α} {r r' : Report} {a : α}
    (h : (liftM x : LM α) r = .ok (a, r')) : x = .ok a := by
  cases x with
  | error => cases h
  | ok b => cases h; rfl

/-- A successful sequence in `LM` has a successful first step. -/
theorem run_ok {α β : Type} {m : LM α} {k : α → LM β} {r r' : Report} {b : β}
    (h : (m >>= k) r = .ok (b, r')) : ∃ a r1, m r = .ok (a, r1) ∧ k a r1 = .ok (b, r') := by
  obtain ⟨⟨a, r1⟩, h1, h2⟩ := bind_ok h
  exact ⟨a, r1, h1, h2⟩

/-- A recovery point that succeeds ran its continuation or its alternative. -/
theorem attempt_ok {α β : Type} {g : Region} {x : Except Error α} {k : α → LM β}
    {other : Error → LM β} {r r' : Report} {b : β} (h : attempt g x k other r = .ok (b, r')) :
    (∃ a, x = .ok a ∧ k a r = .ok (b, r')) ∨
      ∃ e, x = .error e ∧ e.isLimit = false ∧ ∃ r1, other e r1 = .ok (b, r') := by
  unfold attempt at h
  cases x with
  | ok a => exact .inl ⟨a, rfl, h⟩
  | error e =>
    dsimp only at h
    split at h
    · cases h
    · exact .inr ⟨e, rfl, by simp_all, _, h⟩

/-! ## Tile-parts -/

/-- What the parsers check of one tile-part, in an input of `n` bytes. -/
structure PartOk (L : Limits) (n : Nat) (p : TilePartHeader) : Prop where
  /-- Its segments come from the marker readers. -/
  read : ∀ s ∈ p.segments, SegmentRead L s
  /-- Its `POC` entries have a layer. -/
  layers : PartLayers p
  /-- Its data lies in the input. -/
  stop : p.data.stop ≤ n
  /-- Its markers and segments were read from the input. -/
  count : p.markers.size + p.segments.size ≤ n + 1

/-- Invariant of the tile-parts of one tile. -/
structure PartsOk (L : Limits) (n : Nat) (ps : Array TilePartHeader) : Prop where
  /-- Their number. -/
  size : ps.size ≤ L.maxTilePartsPerTile
  /-- Each of them. -/
  each : ∀ p ∈ ps, PartOk L n p

/-- Invariant of the tile-part loop. -/
structure StateOk (L : Limits) (n : Nat) (st : TilePart.State) : Prop where
  /-- The tile-parts of every tile. -/
  parts : ∀ ps ∈ st.parts, PartsOk L n ps ∧ entryCount ps ≤ st.pocEntries
  /-- The `POC` entries of all of them. -/
  entries : st.pocEntries ≤ L.maxPocEntries

/-- `st'` is `st` with one more tile-part, read from the bytes `tp` of the input. -/
structure Added (c : Ctx) (n : Nat) (st st' : TilePart.State) : Prop where
  intro ::
  /-- The parsed tile-part and how it was read. -/
  step : ∃ (i : Nat) (part : TilePartHeader) (first : Bool) (seen : MarkerPos) (acc : TPAcc)
    (tp rest : Reader),
    st'.parts = st.parts.modify i (·.push part) ∧ st'.pocEntries = acc.pocEntries ∧
    (st.parts[i]?.getD #[]).size + 1 ≤ c.limits.maxTilePartsPerTile ∧ tp.data.size = n ∧
    headerLoop c.limits c.csiz first c.ppm tp.remaining
      { markers := #[seen], pocEntries := st.pocEntries, before := st.markers } tp = .ok (acc, rest) ∧
    part.segments = acc.segments ∧ part.markers = acc.markers ∧
    part.data = { offset := rest.pos, length := rest.remaining }

private theorem added_ok {c : Ctx} {n : Nat} {st st' : TilePart.State} (ok : StateOk c.limits n st)
    (step : Added c n st st') : StateOk c.limits n st' := by
  obtain ⟨i, part, first, seen, acc, tp, rest, parts, count, room, size, loop, segs, marks, place⟩ := step
  obtain ⟨more, cap⟩ := Resources.ProgressionFields.header_entries rfl ok.entries loop part segs
  dsimp only at more
  have grown : st.pocEntries ≤ st'.pocEntries := by omega
  obtain ⟨slots, same, stop⟩ := Resources.HeaderWork.tileHeaderLoop_storage loop
  have new : PartOk c.limits n part := by
    have end_le := rest.stop_le
    have pos_le := rest.pos_le
    have tp_le := tp.stop_le
    rw [same, size] at end_le
    simp only [List.size_toArray, List.length_cons, List.length_nil,
      Reader.remaining] at slots
    refine ⟨?_, Resources.Compiled.PacketIndex.header_layers rfl loop part segs, ?_, ?_⟩
    · rw [segs]
      exact Resources.CodingBounds.header_segments (by simp) loop
    · rw [place]; dsimp only [ByteRange.stop, Reader.remaining]; omega
    · rw [segs, marks]; omega
  refine ⟨?_, count ▸ cap⟩
  intro ps hps
  rw [parts] at hps
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hps
  have hj' : j < st.parts.size := by simpa using hj
  have old := ok.parts _ (Array.getElem_mem hj')
  simp only [Array.getElem_modify]
  split
  · rename_i e
    subst e
    rw [Array.getElem?_eq_getElem hj', Option.getD_some] at room
    refine ⟨⟨by simpa using room, ?_⟩, ?_⟩
    · intro p hp
      rcases Array.mem_push.1 hp with hp | rfl
      · exact old.1.each p hp
      · exact new
    · rw [entryCount_push]; have := old.2; omega
  · exact ⟨old.1, Nat.le_trans old.2 grown⟩

private theorem check_ok {L : Limits} {loc : Location} {k : LimitKind} {v : Nat} {u : Unit}
    (h : L.check loc k v = .ok u) : v ≤ L.bound k := (Limits.check_eq_ok_iff ..).1 h

private theorem read_added {c : Ctx} {st st' : TilePart.State} {r r' : Reader}
    (ok : readTilePart c st r = .ok (st', r')) :
    Added c r.data.size st st' ∧ r'.data = r.data := by
  unfold readTilePart at ok
  obtain ⟨⟨_, r1⟩, h1, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _, r2⟩, h2, ok⟩ := bind_ok ok
  obtain ⟨sot, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, hc, ok⟩ := bind_ok ok
  iterate 3 obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [pure_bind] at ok
    obtain ⟨⟨tp, next⟩, ht, ok⟩ := bind_ok ok
    obtain ⟨⟨acc, rd⟩, hl, ok⟩ := bind_ok ok
    cases ok
    have htp := Reader.take_spec ht
    have base : r2.data = r.data :=
      (Resources.HeaderWork.readSegment_extent h2).2.1.trans (Reader.u16be_pos h1).2.2.1
    exact ⟨⟨_, _, _, _, _, _, _, rfl, rfl, check_ok hc, by rw [htp.2.2.1, base], hl, rfl, rfl, rfl⟩,
      htp.2.2.2.2.2.2.trans base⟩

private theorem salvage_added {c : Ctx} {st st' : TilePart.State} {r : Reader} {next : Option Reader}
    (ok : salvagePart c st r = .ok (st', next)) :
    (Added c r.data.size st st' ∨ (st'.parts = st.parts ∧ st'.pocEntries = st.pocEntries)) ∧
      ∀ r', next = some r' → r'.data = r.data := by
  unfold salvagePart at ok
  obtain ⟨⟨_, r1⟩, h1, ok⟩ := bind_ok ok
  obtain ⟨⟨_, _, r2⟩, h2, ok⟩ := bind_ok ok
  obtain ⟨sot, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    split at ok
    · cases ok
      exact ⟨.inr ⟨rfl, rfl⟩, fun _ h => (by cases h)⟩
    · obtain ⟨r3, h3, ok⟩ := bind_ok ok
      cases ok
      exact ⟨.inr ⟨rfl, rfl⟩, fun _ h => (by cases h; exact (Reader.skip_pos h3).2.2.1)⟩
  · obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, hc, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨⟨tp, _⟩, ht, ok⟩ := bind_ok ok
    obtain ⟨⟨acc, rd⟩, hl, ok⟩ := bind_ok ok
    cases ok
    have htp := Reader.take_spec ht
    have base : r2.data = r.data :=
      (Resources.HeaderWork.readSegment_extent h2).2.1.trans (Reader.u16be_pos h1).2.2.1
    exact ⟨.inl ⟨⟨_, _, _, _, _, _, _, rfl, rfl, check_ok hc, by rw [htp.2.2.1, base], hl, rfl, rfl,
      rfl⟩⟩, fun _ h => (by cases h)⟩

private theorem salvage_ok {c : Ctx} {st st' : TilePart.State} {r : Reader} {next : Option Reader}
    (hs : StateOk c.limits r.data.size st) (ok : salvagePart c st r = .ok (st', next)) :
    StateOk c.limits r.data.size st' := by
  rcases (salvage_added ok).1 with step | ⟨parts, count⟩
  · exact added_ok hs step
  · exact ⟨by rw [parts, count]; exact hs.parts, by rw [count]; exact hs.entries⟩

/-- The tile-part loop keeps the invariant: strict, skipped and truncated tile-parts alike. -/
theorem partLoop_ok {c : Ctx} : ∀ (fuel : Nat) (st : TilePart.State) (r : Reader) (a b : Report)
    (out : TilePart.State), StateOk c.limits r.data.size st →
    partLoop c fuel st r a = .ok (out, b) → StateOk c.limits r.data.size out
  | 0, st, r, a, b, out, hs, ok => by
    unfold partLoop at ok
    rcases attempt_ok ok with ⟨_, h, _⟩ | ⟨_, _, _, _, h⟩
    · cases h
    · cases h; exact hs
  | fuel + 1, st, r, a, b, out, hs, ok => by
    unfold partLoop at ok
    have stop {g : Region} {e : Error} (h : attempt g (.error e : Except Error TilePart.State) pure
        (fun _ => pure st) a = .ok (out, b)) : StateOk c.limits r.data.size out := by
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
    · obtain ⟨step, same⟩ := read_added h
      exact same ▸ partLoop_ok fuel _ _ _ _ _ (same.symm ▸ added_ok hs step) ok
    · cases h : salvagePart c st r with
      | ok p =>
        rw [h] at ok
        obtain ⟨st', _ | r'⟩ := p
        · cases ok
          exact salvage_ok hs h
        · have same := (salvage_added h).2 _ rfl
          exact same ▸ partLoop_ok fuel _ _ _ _ _ (same.symm ▸ salvage_ok hs h) ok
      | error e =>
        rw [h] at ok
        by_cases l : e.isLimit = true
        · simp only [l, ↓reduceIte] at ok; cases ok
        · simp only [l] at ok; cases ok; exact hs

/-! ## Tiles -/

/-- What the parsers check of one tile, in an input of `n` bytes. -/
structure TileOk (L : Limits) (n : Nat) (t : Tile) : Prop where
  /-- Its tile-parts. -/
  parts : PartsOk L n t.parts
  /-- Its `POC` entries. -/
  entries : entryCount t.parts ≤ L.maxPocEntries
  /-- Its packed packet headers. -/
  ppt : t.ppt.size ≤ t.parts.size * (n + 1)

private theorem segment_count {L : Limits} {n : Nat} {ps : Array TilePartHeader}
    (hs : PartsOk L n ps) : ∀ p ∈ ps, p.segments.size ≤ n + 1 := fun p hp => by
  have := (hs.each p hp).count; omega

private theorem assembled_ok {L : Limits} {n i : Nat} {corr : Bool} {ps : Array TilePartHeader}
    {t : Tile} (hs : PartsOk L n ps) (entries : entryCount ps ≤ L.maxPocEntries)
    (ok : assembleTile corr i ps = .ok t) : TileOk L n t := by
  unfold assembleTile at ok
  dsimp only at ok
  split at ok <;> split at ok <;> try (obtain ⟨_, bad, _⟩ := bind_ok ok; cases bad)
  all_goals
    obtain ⟨ppts, hp, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    refine ⟨hs, entries, ?_⟩
    dsimp only
    rw [Array.size_map]
    exact Resources.HeaderWork.packed_count (segment_count hs) hp

private theorem salvaged_ok {L : Limits} {n i : Nat} {ps : Array TilePartHeader} {t : Tile}
    (hs : PartsOk L n ps) (entries : entryCount ps ≤ L.maxPocEntries)
    (ok : salvageTile i ps = some t) : TileOk L n t := by
  unfold salvageTile at ok
  dsimp only at ok
  split at ok
  · rename_i ppts hp
    cases ok
    refine ⟨hs, entries, ?_⟩
    dsimp only
    rw [Array.size_map]
    exact Resources.HeaderWork.packed_count (segment_count hs) hp
  · cases ok

/-- The tiles of the grid that have tile-parts, repaired where `assembleTile` fails. -/
theorem tileLoop_ok {L : Limits} {n : Nat} {corr : Bool} {parts : Array (Array TilePartHeader)}
    (hs : ∀ ps ∈ parts, PartsOk L n ps ∧ entryCount ps ≤ L.maxPocEntries) :
    ∀ (k i packets : Nat) (acc : Array Tile) (a b : Report) (out : Array Tile),
      (∀ t ∈ acc, TileOk L n t) → tileLoop L corr parts k i packets acc a = .ok (out, b) →
      (∀ t ∈ out, TileOk L n t) ∧ out.size ≤ acc.size + k
  | 0, _, _, acc, _, _, _, ha, ok => by cases ok; exact ⟨ha, Nat.le_refl _⟩
  | k + 1, i, packets, acc, a, b, out, ha, ok => by
    have push {t : Tile} (ht : TileOk L n t) : ∀ x ∈ acc.push t, TileOk L n x := fun x hx => by
      rcases Array.mem_push.1 hx with hx | rfl
      · exact ha x hx
      · exact ht
    unfold tileLoop at ok
    dsimp only at ok
    split at ok
    · have := tileLoop_ok hs k _ _ _ _ _ _ ha ok
      exact ⟨this.1, by omega⟩
    rename_i some_parts
    have here : PartsOk L n (parts[i]?.getD #[]) ∧
        entryCount (parts[i]?.getD #[]) ≤ L.maxPocEntries := by
      cases hp : parts[i]? with
      | none => rw [hp] at some_parts; simp at some_parts
      | some ps => exact hs ps (Array.mem_of_getElem? hp)
    rcases attempt_ok ok with ⟨t, h, ok⟩ | ⟨_, _, _, _, ok⟩
    · obtain ⟨_, _, _, ok⟩ := run_ok ok
      have := tileLoop_ok hs k _ _ _ _ _ _ (push (assembled_ok here.1 here.2 h)) ok
      exact ⟨this.1, by have := this.2; simp only [Array.size_push] at this; omega⟩
    · cases h : salvageTile i (parts[i]?.getD #[]) with
      | some t =>
        rw [h] at ok
        have := tileLoop_ok hs k _ _ _ _ _ _ (push (salvaged_ok here.1 here.2 h)) ok
        exact ⟨this.1, by have := this.2; simp only [Array.size_push] at this; omega⟩
      | none =>
        rw [h] at ok
        have := tileLoop_ok hs k _ _ _ _ _ _ ha ok
        exact ⟨this.1, by omega⟩

/-- Dropping the packet lengths keeps `TileOk`. -/
private theorem TileOk.trim {L : Limits} {n : Nat} {t : Tile} (h : TileOk L n t) (o : Bool) :
    TileOk L n (t.trim o) := by
  have each (p : TilePartHeader) (hp : PartOk L n p) : PartOk L n (p.trim o) := by
    cases o
    · exact hp
    refine ⟨?_, hp.layers.trim true, hp.stop, ?_⟩
    · intro s hs
      obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 hs
      have := hp.read u hu
      cases u <;> exact this
    · simpa [TilePartHeader.trim, trimSegs] using hp.count
  refine ⟨⟨by simpa [Tile.trim] using h.parts.size, fun p hp => ?_⟩, ?_, by simpa [Tile.trim] using h.ppt⟩
  · obtain ⟨q, hq, rfl⟩ := Array.mem_map.1 hp
    exact each q (h.parts.each q hq)
  · exact Nat.le_trans (Nat.le_of_eq (Resources.ProgressionFields.entryCount_trim o t.parts)) h.entries

/-- Every tile that the lenient reader of the tile-parts returns is `TileOk`. -/
theorem tileParts_ok {L : Limits} {mh : MainHeader} {r r0 : Reader} {a b : Report}
    {tiles : Array Tile} (hm : parseMainHeader L r0 = .ok (mh, r))
    (ok : tileParts L mh r a = .ok (tiles, b)) :
    (∀ t ∈ tiles, TileOk L r.data.size t) ∧ tiles.size ≤ numTiles mh.siz := by
  unfold tileParts at ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨st, _, hst, ok⟩ := run_ok ok
  obtain ⟨ts, _, ok, last⟩ := run_ok ok
  cases last
  have good := partLoop_ok _ _ _ _ _ _ ⟨?_, Resources.ProgressionFields.main_entries hm⟩ hst
  · have := tileLoop_ok (fun ps hp => ⟨(good.parts ps hp).1,
      Nat.le_trans (good.parts ps hp).2 good.entries⟩) _ _ _ _ _ _ _ (by simp) ok
    refine ⟨fun t ht => ?_, by simpa using this.2⟩
    obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 ht
    exact (this.1 u hu).trim _
  · intro ps hp
    obtain rfl := (Array.mem_replicate.1 hp).2
    exact ⟨⟨Nat.zero_le _, by simp⟩, Nat.zero_le _⟩

/-- Merged tiles come from the listed ones. -/
theorem mergeTiles_ok {ppm : Bool} {f : Tile → Except Error TileParams} {P : TileParams → Prop} :
    ∀ (ts : List Tile) (acc : Array TileParams) (a b : Report) (out : Array TileParams),
      (∀ t ∈ ts, ∀ tp, f t = .ok tp → P tp) → (∀ tp ∈ acc, P tp) →
      mergeTiles ppm f ts acc a = .ok (out, b) →
      (∀ tp ∈ out, P tp) ∧ out.size ≤ acc.size + ts.length
  | [], acc, _, _, _, _, ha, ok => by cases ok; exact ⟨ha, Nat.le_refl _⟩
  | t :: ts, acc, a, b, out, hf, ha, ok => by
    have tail : ∀ t ∈ ts, ∀ tp, f t = .ok tp → P tp := fun x hx => hf x (by simp [hx])
    unfold mergeTiles at ok
    rcases attempt_ok ok with ⟨tp, h, ok⟩ | ⟨_, _, _, _, ok⟩
    · have := mergeTiles_ok ts _ _ _ _ tail (fun x hx => by
        rcases Array.mem_push.1 hx with hx | rfl
        · exact ha x hx
        · exact hf t (by simp) _ h) ok
      exact ⟨this.1, by have := this.2; simp only [Array.size_push] at this; simp; omega⟩
    · split at ok
      · cases ok
      · have := mergeTiles_ok ts _ _ _ _ tail ha ok
        exact ⟨this.1, by have := this.2; simp; omega⟩

/-! ## The header -/

/-- **The lenient parser gives every fact that the work bounds use.** -/
theorem parseHeader_facts {L : Limits} {data : ByteArray} {r r' : Report} {h : Header}
    (ok : parseHeader L data r = .ok (h, r')) : HeaderFacts L data h := by
  have within := parseHeader_within ok
  unfold parseHeader at ok
  obtain ⟨c, _, hl, ok⟩ := run_ok ok
  obtain ⟨rd, _, hr, ok⟩ := run_ok ok
  obtain ⟨⟨mh, rest⟩, _, hm, ok⟩ := run_ok ok
  obtain ⟨_, _, hg, ok⟩ := run_ok ok
  obtain ⟨d, _, md, ok⟩ := run_ok ok
  obtain ⟨⟨tlm, ppm⟩, _, hp, ok⟩ := run_ok ok
  obtain ⟨tiles, _, ht, ok⟩ := run_ok ok
  obtain ⟨_, _, _, ok⟩ := run_ok ok
  obtain ⟨ov, _, hov, ok⟩ := run_ok ok
  obtain ⟨tps, _, hmerge, ok⟩ := run_ok ok
  iterate 2 obtain ⟨_, _, _, ok⟩ := run_ok ok
  cases ok
  have hr := lift_ok hr
  have hm := lift_ok hm
  have md := lift_ok md
  have hov := lift_ok hov
  obtain ⟨comps, whole, table⟩ := Resources.HeaderWork.main_storage hr hm (lift_ok hp)
  obtain ⟨tilesOk, count⟩ := tileParts_ok hm ht
  rw [whole] at tilesOk
  have grid := ((Resources.checkGeometry_ok_iff L mh).1 (lift_ok hg)).2.2.2.1
  have bounded := Resources.ProgressionFields.main_bounded hm md
  have layered := Resources.Compiled.PacketIndex.main_layered hm md
  have params := Resources.CodingBounds.main_params hm md
  obtain ⟨merged, size⟩ := mergeTiles_ok (P := fun tp => TileOk L data.size tp.tile ∧
      Bounded L tp.coding ∧ Layered tp.coding ∧
      ∀ p ∈ tp.coding.comps, WideHeaderBounds.ComponentBounds L p) _ _ _ _ _ (by
    intro t mem tp hf
    have good := tilesOk t (by simpa using mem)
    unfold tileParams at hf
    obtain ⟨cd, hc, hf⟩ := bind_ok hf
    cases hf
    have source := fun p hp => (good.parts.each p hp).read
    exact ⟨good, Resources.ProgressionFields.tile_bounded hm bounded source good.entries hc,
      Resources.Compiled.PacketIndex.tile_layered hm layered source
        (fun p hp => (good.parts.each p hp).layers) hc,
      Resources.CodingBounds.tile_params hm md hov source hc⟩) (by simp) hmerge
  exact {
    within
    sampling := Equiv.parseMainHeader_dxdy hm
    components := comps
    tiles := by
      simp only [List.size_toArray, List.length_nil, Array.length_toList] at size
      dsimp only
      omega
    storage := fun tp mem => by
      have good := (merged tp mem).1
      exact ⟨good.parts.size, Nat.le_trans good.ppt (Nat.mul_le_mul_right _ good.parts.size),
        fun p hp => ⟨(good.parts.each p hp).stop, (good.parts.each p hp).count⟩⟩
    ppm := table
    params := Resources.CodingBounds.layout_bounds
      (Resources.CodingBounds.siz_grid (HeaderWF.parseMainHeader_fields hm).1.choose_spec) params
      fun tp mem => (merged tp mem).2.2.2
    progression := Resources.ProgressionFields.layout_limits bounded fun tp mem => (merged tp mem).2.1
    layers := Resources.Compiled.PacketIndex.layout_layers layered fun tp mem => (merged tp mem).2.2.1 }

end JPEG2000.Spec.Lenient
