import JPEG2000.Decode

/-!
# Lenient decoding: damaged regions become missing data
(Plan.md §4 theorem S5, §10 row 9, §12 "Strict and lenient modes"; T.800 A.4, A.7, B.9, B.10,
D.4–D.6, E.1, I.5.4)

`decodeCodestreamLenient` decodes the same input as `decodeCodestream`. Where the strict decoder
reports that a tile-part, a packet or a code-block is corrupt, it records the region and the
error in a `Report` and goes on as if the data of that region had not been sent.

## Design

The lenient decoder is the strict one with recovery points. All stages (box and marker
parsers, limit checks, packet decoder, Tier-1, wavelets, placement) are the strict functions. A
recovery point is one of two combinators in the state monad `LM` over the report:
`attempt` (a strict step with an alternative after its failure) and `stopAt` (the packet loop).
Both rethrow every limit error, and both add an entry to the report before the alternative runs.

| Strict error | Region | What lenient decoding does |
|---|---|---|
| `jp2c` box longer than the file | `container` | the codestream ends with the file |
| tile-part extent past the end of the data, or `Psot = 0` without `EOC` | `tilePart` | keeps the bytes that are there |
| other tile-part error whose `Psot` stays inside the data | `tilePart` | skips to the next `SOT` |
| no `SOT` or `EOC` where one is expected, missing `EOC` | `codestream` | ends the codestream there |
| tile-part count, `Zppt`, `Zplt` of a tile | `tile` | drops the `PLT` data, or the tile if its `PPT` data is unusable |
| coding parameters of a tile's header | `tile` | the tile is missing |
| more `PPM` chunks than tile-parts | `codestream` | uses the first chunks |
| packed header stream of a tile | `tile` | the tile is missing |
| packet header or body | `packets` | keeps the earlier packets of the tile |
| code-block (Tier-1) | `codeBlock` | the block has zero coefficients |

Every other error is fatal: the main header, the JP2 header boxes, the arguments, and every
`Limits` violation. With `PPM` the packet headers belong to tile-parts by position, so a
tile-part or tile cannot be left out without giving its successors the wrong headers. There a
broken tile-part ends the codestream, and broken tile parameters are fatal.

**Code-blocks.** Strict Tier-1 decoding raises errors only from checks that need no
arithmetic decoding: byte ranges, block size, number of coded bit-planes and passes, and the
partition into codeword segments. (Strict mode tolerates a wrong D.5 segmentation symbol, as
OpenJPEG does, so lenient mode does not report one.) `blockError` evaluates these checks.
`scan` runs them on the retained code-blocks of a tile, and only if one fails `blank` removes the
failing blocks. So each tile is reconstructed once, as in strict mode.

**Resources.** Header, packet, tile and output limits are checked by the strict code on the data
that is kept. Skipped tile-parts count towards `maxTileParts`. The packet loop stops at its
first error. The only additional storage is the report (at most `maxRegions` entries, with a
count of all of them) and, for a truncated `jp2c` box, one copy of the input while the boxes are
read.

`Spec/Lenient.lean` proves that a successful strict decode gives the same image and an empty
report, that an empty report implies that strict decoding gives the same image, and that a
limit error of the strict decoder is never turned into an image. `Spec/LenientLocal.lean` proves
that the samples of a tile depend only on the packets read for that tile.
-/

namespace JPEG2000.Lenient

open Bytes Marker Header TilePart Tier2.Geometry Tier2.Packet Progression

/-! ## Report -/

/-- A part of the input whose data was given up. -/
inductive Region where
  /-- The box structure around the codestream. -/
  | container
  /-- The sequence of tile-parts, from the position given by the error. -/
  | codestream
  /-- The tile-part whose `SOT` marker is at this offset. -/
  | tilePart (offset : Nat)
  /-- A tile, by its index. -/
  | tile (index : Nat)
  /-- The packets of a tile from number `first` (in progression order) on. -/
  | packets (tile first : Nat)
  /-- A code-block: tile, component, resolution, precinct, sub-band within the resolution, and
  raster index within the precinct-band. -/
  | codeBlock (tile comp res prec band block : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A damaged region with the error that strict decoding raises there. -/
structure Damage where
  /-- The region decoded as missing data. -/
  region : Region
  /-- The strict error. -/
  error : Error
  deriving Repr, DecidableEq, Inhabited

/-- Largest number of damaged regions a report lists. -/
def maxRegions : Nat := 1024

/-- What lenient decoding gave up. The list holds the first `maxRegions` regions, and `total`
counts all of them. -/
structure Report where
  /-- The first damaged regions, in decoding order. -/
  regions : Array Damage := #[]
  /-- Number of damaged regions. -/
  total : Nat := 0
  /-- The list is complete up to the cap. -/
  bounded : regions.size = min total maxRegions := by rfl

namespace Report

/-- Nothing was damaged. -/
def clean (r : Report) : Bool := r.total == 0

/-- Count one more region, and list it if there is room. -/
def add (r : Report) (d : Damage) : Report :=
  if h : r.total < maxRegions then
    ⟨r.regions.push d, r.total + 1, by have := r.bounded; simp only [Array.size_push]; omega⟩
  else ⟨r.regions, r.total + 1, by have := r.bounded; omega⟩

/-- The regions of `a`, then those of `b`. -/
def append (a b : Report) : Report :=
  ⟨a.regions ++ b.regions.extract 0 (maxRegions - a.regions.size), a.total + b.total, by
    have := a.bounded; have := b.bounded
    simp only [Array.size_append, Array.size_extract]; omega⟩

end Report

/-! ## Recovery points -/

/-- Strict computations that carry the report. An `error` ends the decode, as in strict mode. -/
abbrev LM := StateT Report (Except Error)

/-- Run a strict step. After success continue with `k`. A limit error is final. Any other
error is recorded for `region`, and `other` continues without the data. -/
@[inline] def attempt {α β : Type} (region : Region) (x : Except Error α) (k : α → LM β)
    (other : Error → LM β) : LM β := fun r =>
  match x with
  | .ok a => k a r
  | .error e => if e.isLimit then .error e else other e (r.add ⟨region, e⟩)

/-! ## Container and tile-parts -/

/-- If `e` says that a `jp2c` box is cut off by the end of the file, the file with the length of
that box corrected (`LBox = 0`, or the true `XLBox`; T.800 I.4). -/
def clampBox (data : ByteArray) (e : Error) : Option ByteArray :=
  match e with
  | .truncated ⟨.box, some o⟩ _ =>
    if data.extract (o + 4) (o + 8) != ⟨#[0x6A, 0x70, 0x32, 0x63]⟩ then none
    else if data.extract o (o + 4) != ⟨#[0, 0, 0, 1]⟩ then
      some (data.extract 0 o ++ ⟨#[0, 0, 0, 0]⟩ ++ data.extract (o + 4) data.size)
    else if o + 16 ≤ data.size then
      let n := (data.size - o).toUInt64
      let len : ByteArray := ⟨(Array.range 8).map fun i => (n >>> (56 - 8 * i).toUInt64).toUInt8⟩
      some (data.extract 0 (o + 8) ++ len ++ data.extract (o + 16) data.size)
    else none
  | _ => none

/-- `Box.parseFile`, ending a truncated `jp2c` box with the file. -/
def locate (L : Limits) (data : ByteArray) : LM Box.Container :=
  attempt .container (Box.parseFile L data) pure fun e =>
    match clampBox data e with
    | some d => liftM (Box.parseFile L d)
    | none => throw e

/-- After an error in the tile-part at `r`: the state and the reader for the next tile-part
(`none` ends the codestream). A tile-part inside the data is skipped, which needs its `SOT`
only. A tile-part that runs past the end is read again with the bytes that are there. -/
def salvagePart (c : Ctx) (st : TilePart.State) (r : Reader) :
    Except Error (TilePart.State × Option Reader) := do
  let (_, r1) ← r.u16be
  let (body, len, r2) ← readSegment r1
  let sot ← parseSOT body
  let i := sot.isot.toNat
  let loc : Location := .atOffset r.stage r.pos
  c.limits.check loc .tileParts (st.total + 1)
  if sot.psot ≠ 0 ∧ r.pos + sot.psot.toNat ≤ r.stop then
    if c.ppm then return (st, none)
    return ({ st with total := st.total + 1 }, some (← r.skip sot.psot.toNat))
  require r (i < c.numTiles) s!"Isot = {i} ≥ number of tiles {c.numTiles}"
  let prev := st.parts[i]?.getD #[]
  c.limits.check loc .tilePartsPerTile (prev.size + 1)
  require r (sot.tpsot.toNat = prev.size) s!"tile {i}: TPsot = {sot.tpsot}, expected {prev.size}"
  let stop := if endsWithEOC r then r.stop - 2 else r.stop
  let (tp, _) ← r2.take (stop - r2.pos)
  let acc : TPAcc := { markers := #[{ code := Code.SOT, pos := r.pos, len := len + 2 }],
                       pocEntries := st.pocEntries }
  let (acc, rest) ← headerLoop c.limits c.csiz (sot.tpsot = 0) c.ppm tp.remaining acc tp
  let part : TilePartHeader :=
    { sot, pos := r.pos, segments := acc.segments, markers := acc.markers,
      data := { offset := rest.pos, length := rest.remaining } }
  return ({ st with parts := st.parts.modify i (·.push part), total := st.total + 1,
                    pocEntries := acc.pocEntries }, none)

/-- `TilePart.tilePartLoop` with recovery. The fuel is the strict one: a skipped tile-part also
consumes at least 14 bytes. -/
def partLoop (c : Ctx) : Nat → TilePart.State → Reader → LM TilePart.State
  | 0, st, r =>
    attempt .codestream (.error (r.truncErr "codestream: fuel exhausted before EOC")) pure
      fun _ => pure st
  | fuel + 1, st, r =>
    match r.u16be with
    | .error _ =>
      attempt .codestream (.error (r.truncErr "codestream ends without EOC")) pure fun _ => pure st
    | .ok (m, _) =>
      if m == Code.EOC then pure st
      else if m != Code.SOT then
        attempt .codestream (.error (malformedAt r s!"expected SOT or EOC, found {hex m.toNat}"))
          pure fun _ => pure st
      else
        attempt (.tilePart r.pos) (readTilePart c st r) (fun s => partLoop c fuel s.1 s.2) fun _ =>
          match salvagePart c st r with
          | .ok (st, some r) => partLoop c fuel st r
          | .ok (st, none) => pure st
          | .error e => if e.isLimit then throw e else pure st

/-- A tile whose tile-parts fail `assembleTile`: without `PLT` data, which no decoding stage
reads. `none` if the order of its `PPT` segments is ambiguous. -/
def salvageTile (i : Nat) (parts : Array TilePartHeader) : Option Tile :=
  let ppts := parts.foldl (fun acc p =>
    acc ++ p.segments.filterMap fun | .ppt x => some x | _ => none) #[]
  match sortUnique PPT.zppt (.at .marker) "Zppt" ppts with
  | .ok ppts => some { index := i, parts, tnsot := parts.size, ppt := ppts.map PPT.body, plt := #[] }
  | .error _ => none

/-- `TilePart.assembleTiles` with recovery. -/
def tileLoop (L : Limits) (corr : Bool) (parts : Array (Array TilePartHeader)) :
    Nat → Nat → Nat → Array Tile → LM (Array Tile)
  | 0, _, _, acc => pure acc
  | n + 1, i, packets, acc =>
    let ps := parts[i]?.getD #[]
    if ps.isEmpty then tileLoop L corr parts n (i + 1) packets acc
    else
      attempt (.tile i) (assembleTile corr i ps)
        (fun t => do
          let packets := packets + t.plt.size
          L.check (.atOffset .marker ((ps[0]?.map (·.pos)).getD 0)) .packets packets
          tileLoop L corr parts n (i + 1) packets (acc.push t))
        fun _ =>
          match salvageTile i ps with
          | some t => tileLoop L corr parts n (i + 1) packets (acc.push t)
          | none => tileLoop L corr parts n (i + 1) packets acc

/-- `TilePart.parseTileParts` with recovery. -/
def tileParts (L : Limits) (mh : MainHeader) (r : Reader) : LM (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let st0 : TilePart.State := { parts := Array.replicate n #[], total := 0,
                                pocEntries := mh.poc.foldl (fun a p => a + p.entries.size) 0 }
  let st ← partLoop c r.remaining st0 r
  tileLoop L (tnsotCorrection st.parts st.firstDone) st.parts n 0 0 #[]

/-- The merged parameters of one tile, as in `Header.parseCodestreamIn`. -/
def tileParams (mh : MainHeader) (mainOv : Overrides) (defaults : Coding) (t : Tile) :
    Except Error TileParams := do
  let coding ← tileCoding mh mainOv defaults t
  let rect := tileRect mh.siz t.index
  let tp : TileParams := { index := t.index, rect, coding, tile := t,
                           compRects := mh.siz.components.map (compRect rect) }
  return tp

/-- Merge the tiles' parameters. A tile with invalid parameters is left out, which makes it a
tile without tile-parts. With `PPM` that would reassign the packet headers, so it is an error. -/
def mergeTiles (ppm : Bool) (f : Tile → Except Error TileParams) :
    List Tile → Array TileParams → LM (Array TileParams)
  | [], acc => pure acc
  | t :: ts, acc =>
    attempt (.tile t.index) (f t) (fun tp => mergeTiles ppm f ts (acc.push tp)) fun e =>
      if ppm then throw e else mergeTiles ppm f ts acc

/-- `Header.parse` with recovery in the container and the tile-parts. -/
def parseHeader (L : Limits) (data : ByteArray) : LM Header := do
  let c ← locate L data
  let r ← rangeReader data { offset := c.codestream.start, length := c.codestream.len }
  let (mh, r) ← parseMainHeader L r
  checkGeometry L mh
  let defaults ← mainCoding mh
  let (tlm, ppm) ← parsePointers L mh data
  let tiles ← tileParts L mh r
  checkResolutions L mh.siz defaults tiles
  let mainOv ← mkOverrides mh.endPos mh.siz.csiz mh.coc mh.qcc mh.rgn
  let tps ← mergeTiles (!ppm.segments.isEmpty) (tileParams mh mainOv defaults) tiles.toList #[]
  let _ ← checkWork L mh.siz defaults tps
  return { siz := mh.siz, numTilesX := numTilesX mh.siz, numTilesY := numTilesY mh.siz,
           defaults, tiles := tps, tlm, ppm, main := mh, codestream := c.codestream,
           container := if c.fileType.isSome then some c else none }

/-! ## Packets -/

/-- The packet step of `decodeTilePacketsWith`. A failure returns the state before the packet,
with the precinct put back, so that every array stays uniquely held while packets succeed. -/
def packetStep (L : Limits) (coding : Coding) (base : Array (Array Nat)) (same : Bool)
    (passesBefore : Nat) (s : LoopState) (p : PacketId) :
    Except (Error × LoopState) LoopState :=
  let idx := ((base.getD p.comp #[]).getD p.res 0) + p.prec
  let ⟨precs, hdr, body, seq, empty, sops, hdrBytes, bodyBytes, passes⟩ := s
  match precs[idx]? with
  | none => .error (.malformed Tier2.Packet.loc "precinct index out of range",
      ⟨precs, hdr, body, seq, empty, sops, hdrBytes, bodyBytes, passes⟩)
  | some st =>
    let precs := precs.setIfInBounds idx default
    match (do
        let (st', info, hdr', body') ←
          decodePacket L coding.sop coding.eph seq p.layer st same hdr body
        L.check Tier2.Packet.loc .codingPasses (passesBefore + (passes + info.newPasses))
        return (st', info, hdr', body') : Except Error _) with
    | .error e => .error (e,
        ⟨precs.setIfInBounds idx st, hdr, body, seq, empty, sops, hdrBytes, bodyBytes, passes⟩)
    | .ok (st', info, hdr', body') =>
      .ok { precs := precs.setIfInBounds idx st', hdr := hdr', body := body', seq := seq + 1,
            empty := empty + (if info.empty then 1 else 0),
            sops := sops + (if info.sop then 1 else 0),
            hdrBytes := hdrBytes + info.headerBytes,
            bodyBytes := bodyBytes + info.bodyBytes, passes := passes + info.newPasses }

/-- Continue after the packet loop of tile `t`: with `k` if it read every packet, with `other`
on the state before the first bad packet. -/
@[inline] def stopAt {β : Type} (t : Nat) (x : Except (Error × LoopState) LoopState)
    (k other : LoopState → LM β) : LM β := fun r =>
  match x with
  | .ok s => k s r
  | .error (e, s) => if e.isLimit then .error e else other s (r.add ⟨.packets t s.seq, e⟩)

/-- The result record of `decodeTilePacketsWith` from a loop state. -/
def collect (tile : Nat) (spans : Array (Array (Nat × Nat))) (parts : List (Nat × Nat × Nat))
    (dataLength : Nat) (same : Bool) (s : LoopState) : TileCodeBlocks :=
  let comps := spans.map fun si => si.map fun (start, n) =>
    (Array.range n).map fun k => (s.precs.getD (start + k) default).out parts k
  { tile, comps, packets := s.seq, emptyPackets := s.empty,
    sopPackets := s.sops, headerBytes := s.hdrBytes, bodyBytes := s.bodyBytes,
    dataLength, consumed := s.body.pos,
    headerStreamConsumed := if same then 0 else s.hdr.pos, passes := s.passes }

/-- The check of `Tier2.Headers.decodeWithStream` that a separate header stream is used up. -/
def checkConsumed (tp : TileParams) (hs : Option Tier2.Headers.HeaderStream) (t : TileCodeBlocks) :
    Except Error TileCodeBlocks := do
  if let some s := hs then
    if t.headerStreamConsumed != s.bytes.size then
      throw (.malformed (.atOffset .tier2 t.headerStreamConsumed)
        s!"tile {tp.index}: {s.bytes.size - t.headerStreamConsumed} bytes of packed packet headers left over")
  return t

/-- `Tier2.Headers.decodeWithStream`, stopping at the first bad packet. It counts precincts with
the same index as the compiled strict decoder. -/
def tilePackets (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option Tier2.Headers.HeaderStream) (passesBefore : Nat) : LM TileCodeBlocks := do
  let (g, coding) ← Layout.ofHeader h tp.index
  let T := Index.build g
  let vs := volumes g coding.progression coding.poc
  L.check Tier2.Packet.loc .packets (T.work g vs)
  let (precs, base, spans) ← initPrecincts L g
  let (buf, parts) ← tileData data tp.tile
  let body := Reader.ofByteArray buf .tier2
  let same := hs.isNone
  let hdr := match hs with
    | some s => Reader.ofByteArray s.bytes .tier2
    | none => body
  stopAt tp.index
    (forVolumesIdx T g #[] vs (packetStep L coding base same passesBefore) { precs, hdr, body })
    (fun s =>
      let t := collect tp.index spans parts buf.size same s
      attempt (.packets tp.index t.packets) (checkConsumed tp hs t) pure fun _ => pure t)
    fun s => pure (collect tp.index spans parts buf.size same s)

/-- Tier-2 of one tile with tile-parts. `none` if its packed packet headers are unusable. -/
def readTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams) (ranks : Array Nat)
    (passesBefore : Nat) : LM (Option TileCodeBlocks) :=
  attempt (.tile tp.index) (Tier2.Headers.headerStreamAt h data tp ranks)
    (fun hs => some <$> tilePackets L h data tp hs passesBefore) fun _ => pure none

/-! ## Code-blocks -/

/-- The error of Tier-1 decoding on a code-block (`WideAssembly.decodeBlock`), found from its
header fields and byte ranges alone. -/
def blockError (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    Option Error :=
  if !cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
    some (.malformed Tier1.tier1Loc "code-block data range outside the buffer")
  else
    let m := if (Tier1.Style.ofByte p.cbStyle).decodesAsPlain then {} else Tier1.Style.ofByte p.cbStyle
    let K := bandMb p r b + p.roiShift - (if cb.included then cb.zeroBitPlanes else 0)
    let passes := cb.segments.map fun s => ({ start := 0, stop := 0, passes := s.passes } : Tier1.Seg)
    match (do
        Tier1.WidePlain.validateSize cb.geom.rect.width cb.geom.rect.height
        Tier1.WideSegments.validatePasses m (Tier1.clampSegs passes K) K : Except Error Unit) with
    | .ok () => none
    | .error e => some e

/-- The code-blocks that reconstruction at `reduce` decodes. -/
def retained (g : Layout) (reduce : Nat) (x : BlockRef) : Bool :=
  x.comp < g.numComps && x.res ≤ (g.comp x.comp).params.levels - reduce &&
    x.block.numPasses != 0 && !rectEmpty x.block.geom.rect

/-- Add the damaged code-blocks of a list to the report. -/
def scan (data : ByteArray) (g : Layout) (reduce t : Nat) (xs : List BlockRef) (r : Report) :
    Report :=
  xs.foldl (fun r x =>
    if retained g reduce x then
      match blockError data (g.comp x.comp).params x.res x.band.band x.block with
      | some e => r.add ⟨.codeBlock t x.comp x.res x.prec x.bandIdx x.block.geom.index, e⟩
      | none => r
    else r) r

/-- A code-block no packet contributes to: its coefficients are zero. -/
def CodeBlock.erase (cb : CodeBlock) : CodeBlock := { cb with numPasses := 0, segments := #[] }

/-- The packet store without its damaged code-blocks. -/
def blank (data : ByteArray) (g : Layout) (x : TileCodeBlocks) : TileCodeBlocks :=
  { x with comps := x.comps.mapIdx fun i rs => rs.mapIdx fun r ps => ps.map fun p =>
      { p with bands := p.bands.map fun b => { b with blocks := b.blocks.map fun cb =>
          if (blockError data (g.comp i).params r b.band cb).isSome then CodeBlock.erase cb
          else cb } } }

/-- Reconstruct one tile from the packets that were read, without its damaged code-blocks. -/
def tile (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option TileCodeBlocks) : LM Decode.CenteredTile := fun r => do
  let some x := tcb | return (← Decode.centeredTile L h data reduce t none, r)
  let (g, _) ← Layout.ofHeader h t
  let found := scan data g reduce t x.blocks {}
  if found.total = 0 then return (← Decode.centeredTile L h data reduce t (some x), r)
  return (← Decode.centeredTile L h data reduce t (some (blank data g x)), r.append found)

/-! ## Image -/

/-- A tile whose packets were read, with the damage found so far in it. -/
abbrev Job := (Nat × Option TileCodeBlocks) × Report

/-- `Decode.packetStep` with recovery. -/
def readStep (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat))
    (s : Nat × Nat) (t : Nat) : Except Error (Job × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  match present with
  | some tp =>
    let (tcb, r) ← readTile L h data tp (idx.getD j #[]) passes {}
    return (((t, tcb), r), (match tcb with | some x => passes + x.passes | none => passes), j + 1)
  | none => return (((t, none), {}), passes, j)

/-- Place one reconstructed tile and join its report. -/
def commit (L : Limits) (h : Header) (reduce : Nat)
    (s : (Array NativeOutput.OutputComponent × Nat) × Report) (out : Decode.CenteredTile × Report) :
    Except Error ((Array NativeOutput.OutputComponent × Nat) × Report) := do
  let q ← Decode.placeOut (·.saturated)
    (fun dst t => NativeOutput.writeTile L h.siz reduce t.layout t.coding dst t.sources) s.1 out.1
  return (q, s.2.append out.2)

/-- The `PPM` chunks of the tile-parts. When the codestream was cut there are more chunks than
tile-parts, and the first ones still belong to the tile-parts that were read. -/
def chunkIndex (L : Limits) (h : Header) : LM (Array (Array Nat)) :=
  if h.ppm.segments.isEmpty then pure #[]
  else attempt .codestream (Tier2.Headers.ppmChunkIndex L h) pure fun e =>
    if Tier2.Headers.numTileParts h < h.ppm.chunks.size then pure (Tier2.Headers.streamRanks h)
    else throw e

/-- Read and reconstruct the tile grid with the schedule of `Decode.withTilesPar`. -/
def tiles (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat) (idx : Array (Array Nat))
    (initial : Array NativeOutput.OutputComponent) :
    LM (Array NativeOutput.OutputComponent × Nat) := fun r => do
  let w := Parallel.transformWidth L
  let grid := List.range (numTiles h.siz)
  let q ← if pos : 2 ≤ w ∧ 2 ≤ numTiles h.siz then
      Parallel.pipeline w (by omega) (readStep L h data idx)
        (fun (job : Job) => Task.spawn fun _ => tile L h data reduce job.1.1 job.1.2 job.2)
        (fun s job => job.get >>= commit L h reduce s) grid (0, 0) ((initial, 0), r)
    else
      Parallel.interleave (readStep L h data idx)
        (fun s job => tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s)
        grid (0, 0) ((initial, 0), r)
  return q.2

/-- `Decode.nativeFromHeader` with recovery. -/
def nativeFromHeader (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat) :
    LM CodestreamImage := do
  let initial ← NativeOutput.allocOutput L h.siz reduce
  let idx ← chunkIndex L h
  let (ds, sat) ← tiles L h data reduce idx initial
  return ⟨h, reduce, ds.map .native, sat⟩

end Lenient

/-- The result of a lenient decode. -/
structure LenientImage where
  /-- The image, with the damaged regions decoded as missing data. -/
  image : CodestreamImage
  /-- The damaged regions. `damage.clean` says that there are none. -/
  damage : Lenient.Report

/-- **Lenient decoding** of a raw or JP2-wrapped codestream (Plan.md §4 S5). It accepts
everything `decodeCodestream` accepts, with the same image. Where a tile-part, packet or
code-block is corrupt it goes on without that data and says so in `damage`. Errors in the main
header and all limit violations remain errors. -/
def decodeCodestreamLenient (L : Limits) (data : ByteArray) (reduce : Nat := 0) :
    Except Error LenientImage := do
  L.check Decode.loc .decompLevels reduce
  let (h, r) ← Lenient.parseHeader L data {}
  let (image, damage) ← Lenient.nativeFromHeader L h data reduce r
  return { image, damage }

end JPEG2000
