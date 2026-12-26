import Spec.Resources.Compiled.Component
import Spec.Resources.Compiled.ProgressionBounds
import Spec.Resources.ParallelWork

/-!
# Work of `decodeCodestream` in the compiled decoder (Plan.md §3 rule 3, §4 S3, §6; T.800 A–G)

`Stage` splits the native decoder into its stages. `spend L data red s` is what stage `s` costs on
an input, summed over **every tile whose packets the decoder reads**: the tiles of the serial loop
and those the parallel tile window reads ahead (`ParallelWork.ahead_trace`). So the figure covers
the serial decoder and the parallel default. `stage_work` bounds each stage by `limit`, and
`codestream_work` is the total.

`Stage.reference` tells which stages still carry the price of a reference meter.
-/

namespace JPEG2000.Spec.Resources.Compiled.Image

open JPEG2000 JPEG2000.Header JPEG2000.Bytes JPEG2000.Progression JPEG2000.Tier2.Packet
open JPEG2000.Tier2.Headers (HeaderStream headerStreamAt decodeWithStream)
open JPEG2000.TilePart
open PacketTraversal ParallelWork
open Census

/-- The stages of the native decoder. -/
inductive Stage where
  /-- Input bytes, destination planes and the returned record. **Reference price.** -/
  | setup
  /-- Boxes, markers, tile-parts and packed packet headers. **Reference price.** -/
  | header
  /-- Tile, resolution, precinct and code-block geometry. **Reference price.** -/
  | geometry
  /-- Packet index, packet budget and packet iteration (`PacketIndex.packet_stage`). -/
  | progression
  /-- Packet headers and bodies. **Reference price.** -/
  | packets
  /-- Gathering of tile-part data and translation of the byte ranges. **Reference price.** -/
  | store
  /-- One step of the tile-components. -/
  | component (s : Component.Stage)
  /-- Colour transform, level shift, clamping and output placement. **Reference price.** -/
  | output
  deriving DecidableEq, Repr

/-- All stages. -/
def Stage.all : List Stage :=
  [.setup, .header, .geometry, .progression, .packets, .store] ++
    Component.Stage.all.map .component ++ [.output]

/-- The stages whose price is that of a reference meter. -/
def Stage.reference : Stage → Bool
  | .progression => false
  | .component .wideDequant | .component .wideWavelet => true
  | .component _ => false
  | _ => true

/-! ## The visited tiles -/

/-- Tiles whose packets the decoder reads: the serial loop's, then those read ahead. -/
def visits (L : Limits) (data : ByteArray) (red : Nat) : List TileVisit :=
  (PublicPacketWork.measure L data red).1 ++ aheadVisits L data red

/-- Sum of a price over visited tiles, at the parsed header and its PPM table. -/
def onVisits (L : Limits) (data : ByteArray) (red : Nat) (vs : List TileVisit)
    (f : (h : Header) → Header.parse L data = .ok h → Array (Array Nat) → TileVisit → Nat) : Nat :=
  match entry : PublicPacketWork.prepareTiles L data red with
  | .error _ => 0
  | .ok (h, _) => match NativeCost.ranks L h with
    | .error _ => 0
    | .ok idx => (vs.map (f h (NativeCost.prepared entry).1 idx)).sum

private theorem sum_linear {L : Limits} {h : Header} {data : ByteArray} (f : TileVisit → Nat) (cap k : Nat)
    {t j pb vs} (tr : Trace L h data t j pb vs)
    (le : ∀ v ∈ vs, (∃ t j pb, VisitWithin L h data t j pb v) → f v ≤ cap + k * passSum v.packets) :
    (vs.map f).sum ≤ vs.length * cap + k * imagePasses vs := by
  have within := trace_mem tr
  clear tr
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have a := le v (by simp) (within v (by simp))
    have b := ih (fun w hw => le w (by simp [hw])) (fun w hw => within w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, imagePasses, Nat.succ_mul, Nat.mul_add] at b ⊢
    omega

/-- **Sum over all tiles.** A price of `cap` per tile and `k` per coding pass costs at most
`maxTiles · cap + k · maxCodingPasses` over the serial tiles and the tiles read ahead together. -/
theorem onVisits_le {L : Limits} {data : ByteArray} {red : Nat} (f) (cap k : Nat)
    (le : ∀ h parsed idx v, NativeCost.ranks L h = .ok idx →
      (∃ t j pb, VisitWithin L h data t j pb v) → f h parsed idx v ≤ cap + k * passSum v.packets) :
    onVisits L data red (visits L data red) f ≤ L.maxTiles * cap + k * L.maxCodingPasses := by
  unfold onVisits
  split
  · exact Nat.zero_le _
  rename_i h initial entry
  split
  · exact Nat.zero_le _
  rename_i idx indexed
  have parsed := (NativeCost.prepared entry).1
  obtain ⟨_, tr, _, _, tiles⟩ := ahead_trace entry indexed
  have len : (visits L data red).length ≤ L.maxTiles := by
    simpa only [visits, List.length_append] using tiles
  have passes := (trace_bounds tr).2.2.2.1
  refine Nat.le_trans (sum_linear _ cap k tr fun v _ w => le h parsed idx v indexed w) ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) (Nat.mul_le_mul_left _ (by
    rw [Nat.zero_add] at passes; exact passes))

/-- A price per tile, whatever its passes. -/
private theorem onVisits_flat {L : Limits} {data : ByteArray} {red : Nat} (f) (cap : Nat)
    (le : ∀ h parsed idx v, (∃ t j pb, VisitWithin L h data t j pb v) → f h parsed idx v ≤ cap) :
    onVisits L data red (visits L data red) f ≤ L.maxTiles * cap := by
  have := onVisits_le (red := red) f cap 0 fun h parsed idx v _ w => Nat.le_trans (le h parsed idx v w) (Nat.le_add_right ..)
  rwa [Nat.zero_mul] at this

/-- A price per tile read ahead: there are at most three. -/
theorem onAhead_le {L : Limits} {data : ByteArray} {red : Nat} (f) (cap : Nat)
    (le : ∀ h parsed idx v, f h parsed idx v ≤ cap) :
    onVisits L data red (aheadVisits L data red) f ≤ (aheadVisits L data red).length * cap := by
  unfold onVisits
  split
  · exact Nat.zero_le _
  rename_i h initial entry
  split
  · exact Nat.zero_le _
  rename_i idx _
  generalize aheadVisits L data red = vs
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have := le h (NativeCost.prepared entry).1 idx v
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Serial and read-ahead tiles together are at most `maxTiles`. -/
theorem visits_length (L : Limits) (data : ByteArray) (red : Nat) :
    (PublicPacketWork.measure L data red).1.length + (aheadVisits L data red).length ≤ L.maxTiles ∧
      (aheadVisits L data red).length ≤ 3 := by
  have serial := (PublicPacketWork.decode_packet_work L data red).2.1
  cases entry : PublicPacketWork.prepareTiles L data red with
  | error e =>
    have : aheadVisits L data red = [] := by simp only [aheadVisits, entry]
    rw [this]; exact ⟨serial, by simp⟩
  | ok pair =>
    obtain ⟨h, initial⟩ := pair
    cases indexed : NativeCost.ranks L h with
    | error e =>
      have : aheadVisits L data red = [] := by simp only [aheadVisits, entry, indexed]
      rw [this]; exact ⟨serial, by simp⟩
    | ok idx =>
      obtain ⟨_, _, three, _, tiles⟩ := ahead_trace entry indexed
      exact ⟨tiles, three⟩

/-! ## Tile-component stages -/

/-- One stage of the components of one visited tile, on the packet store that its packets give. -/
def componentVisit (L : Limits) (data : ByteArray) (red : Nat) (s : Component.Stage) (h : Header)
    (idx : Array (Array Nat)) (v : TileVisit) : Nat :=
  match SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore with
  | .error _ => 0
  | .ok a => match Layout.ofHeader h v.tile with
    | .error _ => 0
    | .ok (g, c) =>
      if Resources.tileCells g red ≤ L.maxWorkSamples then Component.tileSpend L h data g c a red s else 0

/-- Counts that hold for a visited tile. -/
def visitCounts (L : Limits) (v : TileVisit) : Component.Counts :=
  ⟨L.maxPrecincts, L.maxCodeBlocks, passSum v.packets, passSum v.packets * L.maxTilePartsPerTile⟩

private theorem no_bands (n : Component.Counts) : n.Holds none :=
  ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- The packet store of a visited tile keeps within `visitCounts`. Its passes are those of the
packet log, whose sum over all tiles is at most `maxCodingPasses`. -/
theorem visit_counts {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    (parsed : Header.parse L data = .ok h) (indexed : NativeCost.ranks L h = .ok idx) {v : TileVisit}
    {t j pb} (within : VisitWithin L h data t j pb v) {a : Option TileCodeBlocks}
    (store : SegmentHistory.packetStore L h data idx v.tile v.cursor v.passesBefore = .ok a) :
    (visitCounts L v).Holds a := by
  have bounds := fun i => SegmentHistory.selected_store_bounds parsed store i
  obtain ⟨idx', chunk, log⟩ := within.source
  have same : idx' = idx := Except.ok.inj (chunk.symm.trans indexed)
  subst same
  unfold SegmentHistory.packetStore at store
  split at store
  · cases store; exact no_bands _
  rename_i tp found
  obtain ⟨hs, stream, store⟩ := Tier2Equiv.bind_ok store
  obtain ⟨out, decoded, ret⟩ := Tier2Equiv.bind_ok store
  cases ret
  simp only [found, stream] at log
  have prior : v.passesBefore ≤ L.maxCodingPasses := by
    have := within.nextPasses; rw [within.start]; omega
  have run := (measureStream_erase parsed tp hs v.passesBefore).trans decoded
  have passes := ((measureStream_bounds parsed tp hs v.passesBefore prior).2.2.2.2 _ run).1
  rw [← log] at passes
  obtain ⟨p, b, n, s, r⟩ := tile_census parsed (SegmentHistory.present_mem found) decoded
  rw [passes] at n s r
  refine ⟨fun _ e => by cases e; exact p, ?_, b, n, s, r⟩
  intro _ e ps hps row hrow q hq
  cases e
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hps
  obtain ⟨r, hr, rfl⟩ := Array.mem_iff_getElem.mp hrow
  refine ((bounds i r).2 q ?_).1
  simpa [AssemblyCost.selected, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hr] using hq

/-- Part of a component stage that is paid per tile, whatever its passes. -/
def tileShare (L : Limits) (n : Nat) (s : Component.Stage) : Nat :=
  Component.tileLimit L n L.maxComponents L.maxWorkSamples ⟨L.maxPrecincts, L.maxCodeBlocks, 0, 0⟩ s

/-- Part of a component stage that is paid per coding pass of the image. -/
def passShare (L : Limits) (n : Nat) : Component.Stage → Nat
  | .gather => 2 * (2 + (2 + 3 * n) * L.maxTilePartsPerTile)
  | .tier1 => 264028
  | _ => 0

/-- `tileLimit` at the counts of a tile, split into a part per tile and a part per coding pass. -/
theorem limit_split (L : Limits) (n nc A N : Nat) (hn : nc ≤ L.maxComponents)
    (ha : A ≤ L.maxWorkSamples) (s : Component.Stage) :
    Component.tileLimit L n nc A ⟨L.maxPrecincts, L.maxCodeBlocks, N, N * L.maxTilePartsPerTile⟩ s ≤
      tileShare L n s + passShare L n s * N := by
  have mul (k : Nat) {x y : Nat} (h : x ≤ y) : k * x ≤ k * y := Nat.mul_le_mul_left k h
  unfold tileShare
  cases s <;> simp only [Component.tileLimit, passShare]
  case walk => have := mul (L.maxDecompLevels + 1) hn; omega
  case gather =>
    rw [show 2 * (2 + (2 + 3 * n) * L.maxTilePartsPerTile) * N =
      2 * (2 * N + (2 + 3 * n) * (N * L.maxTilePartsPerTile)) by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm N]]
    omega
  case tier1 => omega
  case dequant => omega
  case wavelet =>
    have := mul (7 + L.maxDecompLevels * (5 * L.maxDecompLevels + 13)) hn
    have := mul (32 + L.maxDecompLevels * Component.waveRate L) ha
    omega
  case wideDequant =>
    refine Nat.le_trans (mul _ (Nat.add_le_add_right ha _)) (Nat.le_add_right _ _)
  case wideWavelet =>
    have := mul (Component.wideBase L) hn
    have := mul (Component.wideRate L) ha
    omega

/-- One component stage of one visited tile. -/
theorem componentVisit_le {L : Limits} {data : ByteArray} {red : Nat} (s : Component.Stage) {h : Header}
    {idx : Array (Array Nat)} {v : TileVisit} (parsed : Header.parse L data = .ok h)
    (indexed : NativeCost.ranks L h = .ok idx) (within : ∃ t j pb, VisitWithin L h data t j pb v) :
    componentVisit L data red s h idx v ≤ tileShare L data.size s + passShare L data.size s * passSum v.packets := by
  obtain ⟨_, _, _, within⟩ := within
  unfold componentVisit
  split
  · exact Nat.zero_le _
  rename_i a store
  split
  · exact Nat.zero_le _
  rename_i g c layout
  split
  · rename_i ok
    exact Nat.le_trans (Component.tile_work parsed layout (visit_counts parsed indexed within store) ok s)
      (limit_split L data.size _ _ _ (HeaderWork.layout_budget parsed layout).1 ok s)
  · exact Nat.zero_le _

/-! ## Packet stages -/

/-- Compiled packet iteration of one tile: index and packet budget, then, if the check passes, the
iteration itself around the decoder's own packet step. -/
def progressionTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option HeaderStream) (pb : Nat) : Nat :=
  match Layout.ofHeader h tp.index with
  | .error _ => 0
  | .ok (g, c) => (PacketIndex.budgetMeter g c.progression c.poc).2 +
    match L.check JPEG2000.Tier2.Packet.loc .packets (iterationWork g c.progression c.poc) with
    | .error _ => 0
    | .ok _ => match initPrecincts L g with
      | .error _ => 0
      | .ok (precs, base, _) => match tileData data tp.tile with
        | .error _ => 0
        | .ok (buf, _) => (PacketIndex.volumesMeter (Index.build g) g #[]
            (volumes g c.progression c.poc)
            (packetStep L c base (hs.map (·.bytes)).isNone pb) (firstState precs buf hs)).2

/-- Gathering of the tile data and translation of the ranges back to the input, for one tile. -/
def storeTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option HeaderStream) (pb : Nat) : Nat :=
  match Layout.ofHeader h tp.index with
  | .error _ => 0
  | .ok (g, c) =>
    match L.check JPEG2000.Tier2.Packet.loc .packets (iterationWork g c.progression c.poc) with
    | .error _ => 0
    | .ok _ => match initPrecincts L g with
      | .error _ => 0
      | .ok (precs, base, spans) =>
        (2 + 4 * tp.tile.parts.size + (HeaderWork.chargedTile data tp.tile.parts.toList (ByteArray.empty, #[])).2) +
        match tileData data tp.tile with
        | .error _ => 0
        | .ok (buf, parts) =>
          match forPackets g c.progression c.poc (packetStep L c base (hs.map (·.bytes)).isNone pb)
            (firstState precs buf hs) with
          | .error _ => 0
          | .ok s => SegmentHistory.translationCharge s parts spans

/-- Packet iteration of one tile, for any header with `HeaderFacts`. -/
theorem progressionTile_le_of {L : Limits} {h : Header} {data : ByteArray}
    (facts : HeaderFacts L data h) (tp : TileParams) (hs : Option HeaderStream) (pb : Nat) :
    progressionTile L h data tp hs pb ≤ PacketIndex.indexLimit L + PacketIndex.traversalLimit L := by
  unfold progressionTile
  split
  · exact Nat.zero_le _
  rename_i g c layout
  obtain ⟨⟨_, index⟩, _, run⟩ := PacketIndex.packet_stage_of facts layout
  refine Nat.add_le_add index ?_
  split
  · exact Nat.zero_le _
  rename_i quota
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  exact (run ((Limits.check_eq_ok_iff ..).1 quota) _ _).2

private theorem storeTile_le {L : Limits} {h : Header} {data : ByteArray} {tp : TileParams}
    (parsed : Header.parse L data = .ok h) (member : tp ∈ h.tiles) (hs : Option HeaderStream) (pb : Nat) :
    storeTile L h data tp hs pb ≤ NativeCost.gatherLimit L data.size + SegmentHistory.translationBudget L := by
  unfold storeTile
  split
  · exact Nat.zero_le _
  rename_i g c layout
  split
  · exact Nat.zero_le _
  rename_i u quota
  cases u
  split
  · exact Nat.zero_le _
  rename_i precs base spans init
  have k := (HeaderWork.parse_tile_storage parsed tp member).1
  have copies := (HeaderWork.tileData_copy_charge data tp.tile).2.1
  have cap := Nat.mul_le_mul k (Nat.add_le_add_left (Nat.mul_le_mul_right data.size k) data.size)
  refine Nat.add_le_add (by unfold NativeCost.gatherLimit; omega) ?_
  split
  · exact Nat.zero_le _
  rename_i buf parts input
  split
  · exact Nat.zero_le _
  rename_i s run
  exact SegmentHistory.iteration_translation parsed member layout quota init input run

/-- A price of the selected tile and its packed headers, zero for a tile without tile-parts. -/
def present (h : Header) (data : ByteArray) (idx : Array (Array Nat)) (v : TileVisit)
    (f : TileParams → Option HeaderStream → Nat) : Nat :=
  match presentAt h v.tile v.cursor with
  | none => 0
  | some tp => match headerStreamAt h data tp (idx.getD v.cursor #[]) with
    | .error _ => 0
    | .ok hs => f tp hs

/-- `present` keeps a bound of its price. -/
theorem present_le {h : Header} {data : ByteArray} {idx : Array (Array Nat)} {v : TileVisit}
    {f : TileParams → Option HeaderStream → Nat} {cap : Nat} (le : ∀ tp ∈ h.tiles, ∀ hs, f tp hs ≤ cap) :
    present h data idx v f ≤ cap := by
  unfold present
  split
  · exact Nat.zero_le _
  rename_i tp found
  split
  · exact Nat.zero_le _
  exact le tp (SegmentHistory.present_mem found) _

/-- Packet headers and bodies of a visited tile: body updates, piece skips, and the reference
ceiling `attemptBudget` for each packet the decoder starts. -/
def packetVisit (L : Limits) (data : ByteArray) (h : Header) (idx : Array (Array Nat)) (v : TileVisit) : Nat :=
  present h data idx v (fun tp hs =>
    NativeCost.bodyCharge (SegmentHistory.bodyHistory L h data tp hs v.passesBefore)) +
    attempts v.packets * PacketLocalWork.attemptBudget L

private theorem packetVisit_le {L : Limits} {h : Header} {data : ByteArray} {idx : Array (Array Nat)}
    {v : TileVisit} (parsed : Header.parse L data = .ok h) (within : ∃ t j pb, VisitWithin L h data t j pb v) :
    packetVisit L data h idx v ≤ NativeCost.bodyLimit L + L.maxPackets * PacketLocalWork.attemptBudget L := by
  obtain ⟨_, _, _, within⟩ := within
  have prior : v.passesBefore ≤ L.maxCodingPasses := by
    have := within.nextPasses; rw [within.start]; omega
  have cost : charge (v.packets.map Prod.fst) ≤ L.maxPackets := by
    have := within.cost
    cases hv : v.present <;> simp [hv] at this <;> omega
  exact Nat.add_le_add (present_le fun tp _ hs => NativeCost.body_le parsed tp hs _ prior)
    (Nat.mul_le_mul_right _ (Nat.le_trans within.calls (Nat.le_trans within.positions cost)))

/-! ## The native decoder -/

/-- **What a stage costs on an input**, over all tiles that the decoder reads. -/
def spend (L : Limits) (data : ByteArray) (red : Nat) : Stage → Nat
  | .setup => data.size + 1 + NativeCost.entryAllocation L data red +
      NativeCost.finishCharge (decodeCodestream L data red)
  | .header => 8 * HeaderPayload.publicHeaderCharge L data red +
      onVisits L data red (aheadVisits L data red) fun _ parsed idx v =>
        8 * HeaderPayload.visitSelection parsed idx v
  | .geometry => (GeometryInit.decodeWork L data red).work +
      onVisits L data red (aheadVisits L data red) fun _ parsed _ v => GeometryInit.aheadWork parsed v.tile
  | .progression => onVisits L data red (visits L data red) fun h _ idx v =>
      present h data idx v fun tp hs => progressionTile L h data tp hs v.passesBefore
  | .packets => onVisits L data red (visits L data red) fun h _ idx v => packetVisit L data h idx v
  | .store => onVisits L data red (visits L data red) fun h _ idx v =>
      1 + present h data idx v fun tp hs => storeTile L h data tp hs v.passesBefore
  | .component s => onVisits L data red (visits L data red) fun h _ idx v => componentVisit L data red s h idx v
  | .output =>
      (PublicPacketWork.measurePlacement 0 L data red).2 * ReconstructionCost.nativeRate NativeCost.prices L +
        (PublicPacketWork.measurePlacement (ReconstructionCost.colourBytes L) L data red).2 *
          NativeCost.prices.bytes +
        (PublicPacketWork.measurePlacement 0 L data red).2 * (8 * L.maxWorkSamples) +
        onVisits L data red (aheadVisits L data red) fun h _ idx v =>
          aheadColour NativeCost.prices L h data red idx v

/-- **The bound of a stage** from the limits and the number `n` of input bytes. -/
def limit (L : Limits) (n : Nat) : Stage → Nat
  | .setup => n + 1 + NativeCost.allocationBudget L + (1 + 2 * L.maxComponents)
  | .header => 8 * (HeaderPayload.headerBudget L n + HeaderPayload.rankBudget L +
      L.maxTiles * (HeaderPayload.selectionBudget L n + placementBudget 0 L))
  | .geometry => GeometryInit.geometryBudget L + 3 * GeometryInit.perTile L
  | .progression => L.maxTiles * (PacketIndex.indexLimit L + PacketIndex.traversalLimit L)
  | .packets => L.maxTiles * (NativeCost.bodyLimit L + L.maxPackets * PacketLocalWork.attemptBudget L)
  | .store => L.maxTiles * (1 + (NativeCost.gatherLimit L n + SegmentHistory.translationBudget L))
  | .component s => L.maxTiles * tileShare L n s + passShare L n s * L.maxCodingPasses
  | .output => L.maxTiles * (ReconstructionCost.nativeBudget NativeCost.prices L +
      placementBudget 0 L * (8 * L.maxWorkSamples))

/-- A bound per serial tile and one per tile read ahead, over at most `maxTiles` tiles. -/
private theorem join {serial ahead T a b cap : Nat} (tiles : serial + ahead ≤ T) (x : a ≤ serial * cap)
    (y : b ≤ ahead * cap) : a + b ≤ T * cap := by
  have := Nat.mul_le_mul_right cap tiles
  rw [Nat.add_mul] at this
  omega

/-- **Each stage of the compiled native decoder** is within its bound, on every input, accepted or
not, for the serial decoder and for the parallel one. -/
theorem stage_work (L : Limits) (data : ByteArray) (red : Nat) (s : Stage) :
    spend L data red s ≤ limit L data.size s := by
  obtain ⟨tiles, three⟩ := visits_length L data red
  cases s
  case setup =>
    exact Nat.add_le_add (Nat.add_le_add_left (NativeCost.entry_le ..) _) (NativeCost.finish_le ..)
  case header =>
    have base := (HeaderPayload.decode_header_work 0 L data red).2.1
    have more := onAhead_le (L := L) (data := data) (red := red)
      (fun _ parsed idx v => 8 * HeaderPayload.visitSelection parsed idx v)
      (8 * (HeaderPayload.selectionBudget L data.size + placementBudget 0 L)) fun _ parsed idx v =>
        Nat.mul_le_mul_left 8 (Nat.le_trans (HeaderPayload.visitSelection_le parsed idx v) (Nat.le_add_right ..))
    have all := join tiles (cap := 8 * (HeaderPayload.selectionBudget L data.size + placementBudget 0 L))
      (Nat.le_refl _) more
    simp only [spend, limit]
    rw [Nat.mul_left_comm] at all
    rw [Nat.mul_left_comm] at all
    rw [Nat.mul_add 8 (_ + _)]
    have e := Nat.mul_left_comm (PublicPacketWork.measure L data red).1.length 8
      (HeaderPayload.selectionBudget L data.size + placementBudget 0 L)
    have f := Nat.mul_left_comm L.maxTiles 8 (HeaderPayload.selectionBudget L data.size + placementBudget 0 L)
    omega
  case geometry =>
    refine Nat.add_le_add (GeometryInit.decode_geometry_work L data red).2 ?_
    exact Nat.le_trans (onAhead_le _ _ fun _ parsed _ v => GeometryInit.aheadWork_le parsed v.tile)
      (Nat.mul_le_mul_right _ three)
  case progression =>
    dsimp only [spend, limit]
    exact onVisits_flat _ _ fun h parsed idx v _ =>
      present_le fun tp _ hs => progressionTile_le_of (.of_parse parsed) tp hs _
  case packets =>
    dsimp only [spend, limit]
    exact onVisits_flat _ _ fun h parsed idx v within => packetVisit_le parsed within
  case store =>
    dsimp only [spend, limit]
    exact onVisits_flat _ _ fun h parsed idx v _ =>
      Nat.add_le_add_left (present_le fun tp member hs => storeTile_le parsed member hs _) 1
  case component s =>
    exact onVisits_le _ _ _ fun h parsed idx v indexed within => componentVisit_le s parsed indexed within
  case output =>
    have a := (PublicPacketWork.decode_placement_work 0 L data red).2.1
    have b := (PublicPacketWork.decode_placement_work (ReconstructionCost.colourBytes L) L data red).2.1
    have c := Nat.mul_le_mul_right (ReconstructionCost.nativeRate NativeCost.prices L) a
    have d := Nat.mul_le_mul_right NativeCost.prices.bytes b
    have e := Nat.mul_le_mul_right (8 * L.maxWorkSamples) a
    rw [Nat.mul_assoc] at c d e
    have more := onAhead_le (L := L) (data := data) (red := red)
      (fun h _ idx v => aheadColour NativeCost.prices L h data red idx v)
      (ReconstructionCost.nativeBudget NativeCost.prices L + placementBudget 0 L * (8 * L.maxWorkSamples))
      fun _ parsed idx v => Nat.le_trans (aheadColour_le parsed NativeCost.prices red idx v) (Nat.le_add_right ..)
    refine join tiles ?_ more
    unfold ReconstructionCost.nativeBudget
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add c d) e

/-- Work of the native decoder: the sum over its stages. -/
def work (L : Limits) (data : ByteArray) (red : Nat) : Nat := (Stage.all.map (spend L data red)).sum

/-- Work of the stages whose loops are metered as compiled. -/
def compiledWork (L : Limits) (data : ByteArray) (red : Nat) : Nat :=
  ((Stage.all.filter (!·.reference)).map (spend L data red)).sum

/-- Bound of `work`. -/
def budget (L : Limits) (n : Nat) : Nat := (Stage.all.map (limit L n)).sum

/-- Bound of `compiledWork`. -/
def compiledBudget (L : Limits) (n : Nat) : Nat := ((Stage.all.filter (!·.reference)).map (limit L n)).sum

/-- Every stage is in the list, so no stage is left out of the sums. -/
theorem Stage.mem_all (s : Stage) : s ∈ Stage.all := by
  cases s with
  | component s => cases s <;> decide
  | _ => decide

private theorem sums (xs : List Stage) {f g : Stage → Nat} (h : ∀ s, f s ≤ g s) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega

/-- **S3 for the compiled `decodeCodestream`, diagnostics excluded.** On every input the stages
together cost at most `budget`, and those metered as compiled at most `compiledBudget`. -/
theorem codestream_work (L : Limits) (data : ByteArray) (red : Nat) :
    work L data red ≤ budget L data.size ∧ compiledWork L data red ≤ compiledBudget L data.size :=
  ⟨sums _ (stage_work L data red), sums _ (stage_work L data red)⟩

end JPEG2000.Spec.Resources.Compiled.Image
