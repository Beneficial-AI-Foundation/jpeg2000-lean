import Spec.LenientTileWork
import Spec.LenientImage
import Spec.Resources.ParallelWork

/-!
# Tiles, packets and passes that a lenient decode reads, on every input
(Plan.md §3 rule 3, §4 theorems S3 and S5; T.800 A.4, A.7, B.9–B.12)

`Spec/LenientWork.lean` bounds a lenient decode that returns an image. This file also covers a decode
that ends with an error, and the tiles that the parallel window reads ahead.

* `sweep` lists the visits of the tile grid when no reconstruction fails. The tile loop is one
  producer, `Lenient.readStep`, whose state is the pass count and the tile-part cursor. The serial
  loop and the window both run a prefix of the producer's steps: `tilesRead` is its length.
* `visits` is that prefix for an input, empty if the decode fails before the first tile.
* `codestream_reads` bounds the visits: tiles, passes, packets and progression positions, and the
  passes of every code-block. `decodeLenient_reads` is the statement for the consumer API.
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000 JPEG2000.Lenient Header TilePart JPEG2000.Progression JPEG2000.Tier2.Packet
open JPEG2000.Tier2.Headers (HeaderStream headerStreamAt)
open Resources
open Resources.PacketTraversal

/-! ## One tile -/

/-- The packets that `Lenient.readTile` visits for the entry selected by the cursor. -/
def visitLog (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) (t j pb : Nat) :
    PacketLog :=
  match presentAt h t j with
  | none => []
  | some tp => match headerStreamAt h data tp (idx.getD j #[]) with
    | .error _ => []
    | .ok hs => (measureStream L h data tp hs pb).1

/-- The visit of tile `t` in the producer state `s`: passes read so far, and tile-part cursor. -/
def visitAt (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) (s : Nat × Nat)
    (t : Nat) : TileVisit :=
  ⟨t, s.2, s.1, (presentAt h t s.2).isSome, visitLog L h data idx t s.2 s.1⟩

/-- The code-blocks read at a visit: none for a tile that is absent, that has unusable packed packet
headers, or at which the decode fails. -/
def kept (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) (v : TileVisit) :
    Option TileCodeBlocks :=
  match readStep L h data idx (v.passesBefore, v.cursor) v.tile with
  | .ok (job, _) => job.1.2
  | .error _ => none

/-- Bounds of one visit, whatever its outcome. -/
structure VisitBounds (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (v : TileVisit) : Prop where
  /-- The visit is the one of its producer state. -/
  source : v = visitAt L h data idx (v.passesBefore, v.cursor) v.tile
  /-- Packets started are at most the positions visited. -/
  calls : attempts v.packets ≤ v.packets.length
  /-- Positions are at most the charge, which includes the tests for earlier volumes. -/
  positions : v.packets.length ≤ charge (v.packets.map Prod.fst)
  /-- The charge is within the packet limit, and zero for an absent tile. -/
  cost : charge (v.packets.map Prod.fst) ≤ v.present.toNat * L.maxPackets
  /-- The passes of the image so far. -/
  passes : v.passesBefore + passSum v.packets ≤ L.maxCodingPasses
  /-- The code-blocks read, if any, are those of a finished or stopped packet loop, and have the
  passes of the log. -/
  store : ∀ x, kept L h data idx v = some x → ∃ tp ∈ h.tiles, ∃ hs, tp.index = v.tile ∧
    PartialStore L h data tp hs v.passesBefore x ∧ x.passes = passSum v.packets

private theorem read_log {L : Limits} {h : Header} {data : ByteArray} (facts : HeaderFacts L data h)
    (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) :
    match readStep L h data idx s t with
    | .ok (job, s') => s' = (s.1 + passSum (visitLog L h data idx t s.2 s.1),
          s.2 + (presentAt h t s.2).isSome.toNat) ∧
        ∀ x, job.1.2 = some x → ∃ tp ∈ h.tiles, ∃ hs, tp.index = t ∧
          PartialStore L h data tp hs s.1 x ∧ x.passes = passSum (visitLog L h data idx t s.2 s.1)
    | .error _ => True := by
  obtain ⟨pb, j⟩ := s
  unfold readStep visitLog presentAt
  dsimp only
  cases sel : h.tiles[j]? with
  | none => exact ⟨rfl, fun _ e => (by cases e)⟩
  | some tp =>
    dsimp only
    by_cases same : tp.index = t
    · simp only [same, ↓reduceIte]
      cases stream : headerStreamAt h data tp (idx.getD j #[]) with
      | error e =>
        unfold readTile Lenient.attempt
        simp only [stream]
        cases e.isLimit
        · exact ⟨rfl, fun _ e => (by cases e)⟩
        · trivial
      | ok hs =>
        have run : readTile L h data tp (idx.getD j #[]) pb {} =
            (tilePackets L h data tp hs pb {} >>= fun p => .ok (some p.1, p.2)) := by
          unfold readTile Lenient.attempt
          simp only [stream]
          rfl
        have log := tilePackets_log facts tp hs pb {}
        rw [run]
        cases out : tilePackets L h data tp hs pb {} with
        | error => trivial
        | ok p =>
          obtain ⟨x, r⟩ := p
          rw [out] at log
          obtain ⟨store, passes, _⟩ := log
          refine ⟨by rw [← passes]; rfl, fun y e => ?_⟩
          cases e
          exact ⟨tp, Array.mem_of_getElem? sel, hs, same, store, passes⟩
    · simp only [same, ↓reduceIte]
      exact ⟨rfl, fun _ e => (by cases e)⟩

/-- Every visit in a producer state within the pass limit keeps the bounds. -/
theorem visit_bounds {L : Limits} {h : Header} {data : ByteArray} (facts : HeaderFacts L data h)
    (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) (prior : s.1 ≤ L.maxCodingPasses) :
    VisitBounds L h data idx (visitAt L h data idx s t) := by
  have log : attempts (visitLog L h data idx t s.2 s.1) ≤ (visitLog L h data idx t s.2 s.1).length ∧
      (visitLog L h data idx t s.2 s.1).length ≤ charge ((visitLog L h data idx t s.2 s.1).map Prod.fst) ∧
      charge ((visitLog L h data idx t s.2 s.1).map Prod.fst) ≤
        (presentAt h t s.2).isSome.toNat * L.maxPackets ∧
      s.1 + passSum (visitLog L h data idx t s.2 s.1) ≤ L.maxCodingPasses := by
    have empty (n : Nat) : attempts [] ≤ ([] : PacketLog).length ∧
        ([] : PacketLog).length ≤ charge (([] : PacketLog).map Prod.fst) ∧
        charge (([] : PacketLog).map Prod.fst) ≤ n * L.maxPackets ∧
        s.1 + passSum [] ≤ L.maxCodingPasses :=
      ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, prior⟩
    unfold visitLog
    cases presentAt h t s.2 with
    | none => exact empty _
    | some tp =>
      dsimp only
      cases headerStreamAt h data tp (idx.getD s.2 #[]) with
      | error => exact empty _
      | ok hs =>
        obtain ⟨a, b, c, d, _⟩ := measureStream_bounds_of facts tp hs s.1 prior
        exact ⟨a, b, by simpa using c, d⟩
  refine ⟨rfl, log.1, log.2.1, log.2.2.1, log.2.2.2, fun x e => ?_⟩
  have step := read_log facts idx s t
  unfold kept at e
  simp only [visitAt] at e
  cases out : readStep L h data idx s t with
  | error => rw [out] at e; cases e
  | ok p =>
    rw [out] at e step
    exact step.2 x e

/-! ## The tile grid -/

/-- The visits of a list of tiles until a read fails. -/
def sweep (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) :
    List Nat → Nat × Nat → List TileVisit
  | [], _ => []
  | t :: ts, s => visitAt L h data idx s t ::
    match readStep L h data idx s t with
    | .error _ => []
    | .ok (_, s') => sweep L h data idx ts s'

/-- One visit for every step of the producer. -/
theorem sweep_length (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (ts : List Nat) (s : Nat × Nat) :
    (sweep L h data idx ts s).length = Parallel.producerAttempts (readStep L h data idx) ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [sweep, Parallel.producerAttempts]
    cases readStep L h data idx s t with
    | error => rfl
    | ok p => simp [ih]

/-- The passes of the visits add up under the limit, and each visit keeps its bounds. -/
theorem sweep_bounds {L : Limits} {h : Header} {data : ByteArray} (facts : HeaderFacts L data h)
    (idx : Array (Array Nat)) (ts : List Nat) (s : Nat × Nat) (prior : s.1 ≤ L.maxCodingPasses) :
    s.1 + imagePasses (sweep L h data idx ts s) ≤ L.maxCodingPasses ∧
      ∀ v ∈ sweep L h data idx ts s, VisitBounds L h data idx v := by
  induction ts generalizing s with
  | nil => exact ⟨prior, by simp [sweep]⟩
  | cons t ts ih =>
    have here := visit_bounds facts idx s t prior
    have step := read_log facts idx s t
    have next := here.passes
    simp only [visitAt] at next
    simp only [sweep]
    cases out : readStep L h data idx s t with
    | error => exact ⟨by simpa [imagePasses, visitAt] using next, by simpa using here⟩
    | ok p =>
      obtain ⟨job, s'⟩ := p
      rw [out] at step
      obtain ⟨rfl, _⟩ := step
      obtain ⟨sum, each⟩ := ih (_, _) next
      refine ⟨?_, by simpa using ⟨here, each⟩⟩
      simp only [imagePasses, List.map_cons, List.sum_cons, visitAt] at sum ⊢
      omega

private abbrev Dest := (Array NativeOutput.OutputComponent × Nat) × Report

/-- Tiles whose packets the compiled `tiles` reads: the steps of the window when it opens, else those
of the serial loop. `readStepAt` is `readStep` (`Lenient.readStepAt_eq`). -/
def tilesRead (L : Limits) (h : Header) (data : ByteArray) (red : Nat) (idx : Array (Array Nat))
    (initial : Dest) : Nat :=
  let grid := List.range (numTiles h.siz)
  if (2 ≤ JPEG2000.Parallel.transformWidth L ∧ 2 ≤ numTiles h.siz) ∧
      JPEG2000.Parallel.worthTileTask (Decode.tileSamples h.siz) h.siz.csiz then
    Parallel.slideAttempts (JPEG2000.Parallel.transformWidth L) (readStep L h data idx)
      (fun (job : Job) => Task.spawn fun _ => Lenient.tile L h data red job.1.1 job.1.2 job.2)
      (fun s job => job.get >>= commit L h red s) grid (0, 0) [] none initial
  else Parallel.serialAttempts (readStep L h data idx)
      (fun s job => Lenient.tile L h data red job.1.1 job.1.2 job.2 >>= commit L h red s)
      grid (0, 0) initial

/-- Both schedules read a prefix of the sweep. -/
theorem tilesRead_le (L : Limits) (h : Header) (data : ByteArray) (red : Nat)
    (idx : Array (Array Nat)) (initial : Dest) :
    tilesRead L h data red idx initial ≤
      (sweep L h data idx (List.range (numTiles h.siz)) (0, 0)).length := by
  rw [sweep_length]
  unfold tilesRead
  dsimp only
  split
  · exact Parallel.slideAttempts_producer ..
  · exact Parallel.serialAttempts_producer ..

/-! ## The decoders -/

/-- Everything before the first tile: header, output planes, packed-header index. -/
def prepare (L : Limits) (data : ByteArray) (red : Nat) :
    Except Error (Header × Array (Array Nat) × Dest) := do
  L.check Decode.loc .decompLevels red
  let (h, r) ← parseHeader L data {}
  let initial ← NativeOutput.allocOutput L h.siz red
  let (idx, r) ← chunkIndex L h r
  return (h, idx, (initial, 0), r)

/-- `decodeCodestreamLenient` is `prepare`, the tile grid and the result record. -/
theorem decode_prepare (L : Limits) (data : ByteArray) (red : Nat) :
    decodeCodestreamLenient L data red = (do
      let (h, idx, (initial, _), r) ← prepare L data red
      let ((ds, sat), damage) ← Lenient.tiles L h data red idx initial r
      return { image := ⟨h, red, ds.map .native, sat⟩, damage }) := by
  unfold decodeCodestreamLenient prepare
  simp only [bind_assoc, pure_bind]
  congr 1; funext _
  congr 1; funext ⟨h, r⟩
  unfold Lenient.nativeFromHeader
  dsimp only
  cases alloc : NativeOutput.allocOutput L h.siz red with
  | error => rfl
  | ok initial =>
    change ((chunkIndex L h r >>= fun p => (Lenient.tiles L h data red p.1 initial p.2 >>= fun q =>
      .ok ((⟨h, red, q.1.1.map .native, q.1.2⟩ : CodestreamImage), q.2))) >>= _) = _
    rw [bind_assoc]
    change _ = (chunkIndex L h r >>= _)
    congr 1; funext ⟨idx, r⟩
    dsimp only
    rw [bind_assoc]
    rfl

/-- A prepared decode has a header with the facts that the meters use. -/
theorem prepare_facts {L : Limits} {data : ByteArray} {red : Nat} {h : Header}
    {idx : Array (Array Nat)} {initial : Dest} (ok : prepare L data red = .ok (h, idx, initial)) :
    HeaderFacts L data h := by
  unfold prepare at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨⟨h', r⟩, parsed, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases ok
  exact parseHeader_facts parsed

/-- **Tiles whose packets a lenient decode reads**, in order, those read ahead by the parallel window
included. It has no visit if the decode fails before the first tile. -/
def visits (L : Limits) (data : ByteArray) (red : Nat) : List TileVisit :=
  match prepare L data red with
  | .error _ => []
  | .ok (h, idx, initial) => (sweep L h data idx (List.range (numTiles h.siz)) (0, 0)).take
      (tilesRead L h data red idx initial)

private theorem take_passes (vs : List TileVisit) (n : Nat) : imagePasses (vs.take n) ≤ imagePasses vs := by
  induction vs generalizing n with
  | nil => simp
  | cons v vs ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => simpa [imagePasses] using ih n

/-- The visits of a prepared decode. -/
theorem visits_bounds {L : Limits} {data : ByteArray} {red : Nat} {h : Header}
    {idx : Array (Array Nat)} {initial : Dest} (ok : prepare L data red = .ok (h, idx, initial)) :
    (visits L data red).length ≤ L.maxTiles ∧ imagePasses (visits L data red) ≤ L.maxCodingPasses ∧
      ∀ v ∈ visits L data red, VisitBounds L h data idx v := by
  have facts := prepare_facts ok
  obtain ⟨passes, each⟩ := sweep_bounds facts idx (List.range (numTiles h.siz)) (0, 0) (Nat.zero_le _)
  have tiles : numTiles h.siz ≤ L.maxTiles := facts.within.2.2.1.2.2.2.1
  have count := Parallel.producerAttempts_le (readStep L h data idx) (List.range (numTiles h.siz)) (0, 0)
  rw [← sweep_length, List.length_range] at count
  simp only [visits, ok]
  refine ⟨?_, Nat.le_trans (take_passes _ _) (by simpa using passes), fun v hv => each v (List.mem_of_mem_take hv)⟩
  rw [List.length_take]
  omega

private theorem sum_visits (vs : List TileVisit) (f : TileVisit → Nat) (cap : Nat)
    (h : ∀ v ∈ vs, f v ≤ cap) : (vs.map f).sum ≤ vs.length * cap := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := h v (by simp)
    have := ih fun w hw => h w (by simp [hw])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- **S3 for the packets of `decodeCodestreamLenient`, on every input**, whether it returns an image
or an error, in the serial decoder and in the parallel one. It reads at most `maxTiles` tiles, with
at most `maxPackets` packets each and `maxCodingPasses` coding passes together. No code-block that it
keeps has more than `maxPassesPerCodeBlock` passes. A decode that fails before the tiles reads none. -/
theorem codestream_reads (L : Limits) (data : ByteArray) (red : Nat) :
    let vs := visits L data red
    vs.length ≤ L.maxTiles ∧ imagePasses vs ≤ L.maxCodingPasses ∧
      imageAttempts vs ≤ L.maxTiles * L.maxPackets ∧
      (∀ v ∈ vs, attempts v.packets ≤ v.packets.length ∧
        v.packets.length ≤ charge (v.packets.map Prod.fst) ∧
        charge (v.packets.map Prod.fst) ≤ L.maxPackets) ∧
      match prepare L data red with
      | .error e => vs = [] ∧ decodeCodestreamLenient L data red = .error e
      | .ok (h, idx, _) => HeaderFacts L data h ∧ ∀ v ∈ vs, ∀ x, kept L h data idx v = some x →
          x.passes = passSum v.packets ∧
            ∀ b ∈ x.blocks, b.block.numPasses ≤ L.maxPassesPerCodeBlock := by
  dsimp only
  cases ok : prepare L data red with
  | error e =>
    have none : visits L data red = [] := by simp only [visits, ok]
    rw [none]
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp, rfl, ?_⟩
    rw [decode_prepare, ok]; rfl
  | ok p =>
    obtain ⟨h, idx, initial⟩ := p
    obtain ⟨tiles, passes, each⟩ := visits_bounds ok
    have local' : ∀ v ∈ visits L data red, attempts v.packets ≤ v.packets.length ∧
        v.packets.length ≤ charge (v.packets.map Prod.fst) ∧
        charge (v.packets.map Prod.fst) ≤ L.maxPackets := fun v hv => by
      have b := each v hv
      refine ⟨b.calls, b.positions, Nat.le_trans b.cost ?_⟩
      cases v.present <;> simp
    refine ⟨tiles, passes, ?_, local', prepare_facts ok, fun v hv x hx => ?_⟩
    · exact Nat.le_trans (sum_visits _ _ L.maxPackets fun v hv =>
        Nat.le_trans (local' v hv).1 (Nat.le_trans (local' v hv).2.1 (local' v hv).2.2))
        (Nat.mul_le_mul_right _ tiles)
    · obtain ⟨_, _, _, _, store, sum⟩ := (each v hv).store x hx
      exact ⟨sum, partial_blockPasses store⟩

/-- **The same for `decodeLenient`.** It runs `decodeCodestreamLenient` once and then only the display
stages of strict decoding, so the visits of that call are all the tiles, packets and passes that it
reads. -/
theorem decodeLenient_reads (L : Limits) (data : ByteArray) (opts : DecodeOptions) :
    decodeLenient L data opts = (do
      let out ← decodeCodestreamLenient L data opts.reduce
      let image ← Image.display L data opts out.image
      return { image, damage := out.damage }) ∧
    (visits L data opts.reduce).length ≤ L.maxTiles ∧
    imagePasses (visits L data opts.reduce) ≤ L.maxCodingPasses ∧
    imageAttempts (visits L data opts.reduce) ≤ L.maxTiles * L.maxPackets := by
  obtain ⟨a, b, c, _⟩ := codestream_reads L data opts.reduce
  exact ⟨rfl, a, b, c⟩

end JPEG2000.Spec.Lenient
