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
that is kept. Skipped tile-parts count towards `maxTileParts`, and the markers in
their headers towards `maxMarkerSegments` (`countMarkers`). A tile that is left out falls back to
the main header's coding, so the resolutions are counted again after that (`checkMerged`). The packet loop stops at its
first error. The only additional storage is the report (at most `maxRegions` entries, with a
count of all of them) and, for a truncated `jp2c` box, one copy of the input while the boxes are
read.

**Time.** The compiled decoder runs `partLoopFast`, `tileFast` and `tilesFast`, which `@[csimp]`
theorems prove equal to the definitions used in the proofs (task 9.3d). They change the array of
tiles in place, look each tile's header entry up once, and start tasks only for tiles that are worth
one, as the strict decoder does since task 9.16.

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

/-- The number of markers from `r` up to `SOD`, or up to the point where the marker structure of the
tile-part header breaks, added to `count`. Nothing is stored. Fuel: the remaining bytes, of which
every marker takes at least 2. -/
def countMarkers : Nat → Nat → Reader → Nat
  | 0, count, _ => count
  | fuel + 1, count, r =>
    match r.u16be with
    | .error _ => count
    | .ok (m, r1) =>
      if m < 0xFF01 then count
      else if 0xFF30 ≤ m ∧ m ≤ 0xFF3F then countMarkers fuel (count + 1) r1
      else if m == Code.SOD || forbiddenInTile m then count + 1
      else
        match readSegment r1 with
        | .error _ => count + 1
        | .ok (_, _, r2) => countMarkers fuel (count + 1) r2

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
    let (tp, _) ← r2.take (r.pos + sot.psot.toNat - r2.pos)
    let markers := countMarkers tp.remaining (st.markers + 1) tp
    c.limits.check loc .markerSegments markers
    if c.ppm then return (st, none)
    return ({ st with total := st.total + 1, markers }, some (← r.skip sot.psot.toNat))
  require r (i < c.numTiles) s!"Isot = {i} ≥ number of tiles {c.numTiles}"
  let prev := st.parts[i]?.getD #[]
  c.limits.check loc .tilePartsPerTile (prev.size + 1)
  require r (sot.tpsot.toNat = prev.size) s!"tile {i}: TPsot = {sot.tpsot}, expected {prev.size}"
  let stop := if endsWithEOC r then r.stop - 2 else r.stop
  let (tp, _) ← r2.take (stop - r2.pos)
  let acc : TPAcc := { markers := #[{ code := Code.SOT, pos := r.pos, len := len + 2 }],
                       pocEntries := st.pocEntries, before := st.markers }
  let (acc, rest) ← headerLoop c.limits c.csiz (sot.tpsot = 0) c.ppm tp.remaining acc tp
  let part : TilePartHeader :=
    { sot, pos := r.pos, segments := acc.segments, markers := acc.markers,
      data := { offset := rest.pos, length := rest.remaining } }
  return ({ st with parts := st.parts.modify i (·.push part), total := st.total + 1,
                    pocEntries := acc.pocEntries,
                    markers := st.markers + acc.markers.size }, none)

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

/-! ### The tile-part loop without copies (task 9.3d)

`partLoop` keeps the state for `salvagePart` while `readTilePart` adds a tile-part to it. The array of
tiles is then shared, so each tile-part copies it: 262140 tile-parts over 65535 tiles took 29 s, and
0.2 s in strict mode. `readPart` only looks at the state, and `addPart` changes it afterwards. -/

/-- What `readTilePart` adds to the state. -/
structure PartRead where
  /-- The tile index. -/
  tile : Nat
  /-- The tile-part. -/
  part : TilePartHeader
  /-- POC entries read so far. -/
  pocEntries : Nat
  /-- Markers of the headers read so far. -/
  markers : Nat
  /-- The first completion so far. -/
  firstDone : Option (Nat × Nat)

/-- The state with one more tile-part. -/
@[inline] def addPart (st : TilePart.State) (x : PartRead) : TilePart.State :=
  match st, x with
  | ⟨parts, total, _, _, _⟩, ⟨i, part, pocEntries, markers, firstDone⟩ =>
    ⟨parts.modify i (·.push part), total + 1, pocEntries, markers, firstDone⟩

/-- `readTilePart` without the change of state. -/
def readPart (c : Ctx) (st : TilePart.State) (r : Reader) : Except Error (PartRead × Reader) := do
  let start := r.pos
  let (_, r1) ← r.u16be
  let (body, len, r2) ← readSegment r1
  let sot ← parseSOT body
  let i := sot.isot.toNat
  let loc : Location := .atOffset r.stage start
  require r (i < c.numTiles) s!"Isot = {i} ≥ number of tiles {c.numTiles}"
  c.limits.check loc .tileParts (st.total + 1)
  let prev := st.parts[i]?.getD #[]
  c.limits.check loc .tilePartsPerTile (prev.size + 1)
  c.limits.check loc .tilePartsPerTile sot.tnsot.toNat
  require r (sot.tpsot.toNat = prev.size)
    s!"tile {i}: TPsot = {sot.tpsot}, expected {prev.size} (tile-parts in TPsot order)"
  require r (prev.all fun p => p.sot.tnsot = 0 ∨ sot.tnsot = 0 ∨ p.sot.tnsot = sot.tnsot)
    s!"tile {i}: inconsistent TNsot {sot.tnsot}"
  let stop ← if sot.psot = 0 then
      if endsWithEOC r then pure (r.stop - 2)
      else throw (r.truncErr "Psot = 0 but the codestream does not end with EOC")
    else
      let e := start + sot.psot.toNat
      if e ≤ r.stop then pure e
      else throw (r.truncErr s!"tile-part of Psot = {sot.psot} extends past the end of data")
  let (tp, rNext) ← r2.take (stop - r2.pos)
  let acc : TPAcc := { markers := #[{ code := Code.SOT, pos := start, len := len + 2 }],
                       pocEntries := st.pocEntries, before := st.markers }
  let (acc, rData) ← headerLoop c.limits c.csiz (sot.tpsot = 0) c.ppm tp.remaining acc tp
  let part : TilePartHeader :=
    { sot, pos := start, segments := acc.segments, markers := acc.markers,
      data := { offset := rData.pos, length := rData.remaining } }
  let tn := if sot.tnsot ≠ 0 then sot.tnsot.toNat
    else prev.foldl (fun a p => if p.sot.tnsot ≠ 0 then p.sot.tnsot.toNat else a) 0
  let firstDone := match st.firstDone with
    | some d => some d
    | none => if tn ≠ 0 ∧ sot.tpsot.toNat + 1 = tn then some (i, tn) else none
  return (⟨i, part, acc.pocEntries, st.markers + acc.markers.size, firstDone⟩, rNext)

/-- `readTilePart` is `readPart`, then `addPart`. -/
theorem readTilePart_eq (c : Ctx) (st : TilePart.State) (r : Reader) :
    readTilePart c st r = (readPart c st r).map fun x => (addPart st x.1, x.2) := by
  have map_bind {α β γ : Type} (x : Except Error α) (f : α → Except Error β) (g : β → γ) :
      (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl
  have map_ite {α β : Type} (g : α → β) (p : Prop) [Decidable p] (x y : Except Error α) :
      (if p then x else y).map g = if p then x.map g else y.map g := by split <;> rfl
  unfold readTilePart readPart
  simp only [map_bind, map_ite]
  rfl

/-- `partLoop`, changing the state in place. -/
def partLoopFast (c : Ctx) : Nat → TilePart.State → Reader → LM TilePart.State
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
        attempt (.tilePart r.pos) (readPart c st r)
          (fun x => partLoopFast c fuel (addPart st x.1) x.2) fun _ =>
          match salvagePart c st r with
          | .ok (st, some r) => partLoopFast c fuel st r
          | .ok (st, none) => pure st
          | .error e => if e.isLimit then throw e else pure st

/-- The compiled decoder runs `partLoopFast`; it gives the same state, report and error. -/
@[csimp] theorem partLoop_eq_fast : @partLoop = @partLoopFast := by
  funext c fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext st r
    unfold partLoop partLoopFast
    rw [ih, readTilePart_eq]
    cases readPart c st r <;> rfl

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

/-- `TilePart.parseTileParts` with recovery. No decoding stage reads the `PLT` lengths, so a stream may
have more of them than `maxPackets` as long as the surplus is in tiles that lose their `PLT` data.
The header then keeps no lengths of any tile (task 9.25). -/
def tileParts (L : Limits) (mh : MainHeader) (r : Reader) : LM (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let st0 : TilePart.State := { parts := Array.replicate n #[], total := 0,
                                pocEntries := mh.poc.foldl (fun a p => a + p.entries.size) 0,
                                markers := mh.markers.size }
  let st ← partLoop c r.remaining st0 r
  let ts ← tileLoop L (tnsotCorrection st.parts st.firstDone) st.parts n 0 0 #[]
  pure (ts.map (·.trim (L.maxPackets < gridPlt st.parts)))

/-! ### Bounded storage of packet lengths (task 9.25)

`tileParts` stores the lengths of all `PLT` segments before it counts them. The compiled version runs
the bounded reader of `JPEG2000/PacketLengths.lean`. -/

/-- `salvagePart` with a bounded number of stored packet lengths. -/
def salvagePartCap (c : Ctx) (s : CapState) (r : Reader) :
    Except Error (CapState × Option Reader) := do
  let (_, r1) ← r.u16be
  let (body, len, r2) ← readSegment r1
  let sot ← parseSOT body
  let i := sot.isot.toNat
  let loc : Location := .atOffset r.stage r.pos
  c.limits.check loc .tileParts (s.st.total + 1)
  if sot.psot ≠ 0 ∧ r.pos + sot.psot.toNat ≤ r.stop then
    let (tp, _) ← r2.take (r.pos + sot.psot.toNat - r2.pos)
    let markers := countMarkers tp.remaining (s.st.markers + 1) tp
    c.limits.check loc .markerSegments markers
    if c.ppm then return (s, none)
    return ({ s with st := { s.st with total := s.st.total + 1, markers } },
      some (← r.skip sot.psot.toNat))
  require r (i < c.numTiles) s!"Isot = {i} ≥ number of tiles {c.numTiles}"
  let prev := s.st.parts[i]?.getD #[]
  c.limits.check loc .tilePartsPerTile (prev.size + 1)
  require r (sot.tpsot.toNat = prev.size) s!"tile {i}: TPsot = {sot.tpsot}, expected {prev.size}"
  let stop := if endsWithEOC r then r.stop - 2 else r.stop
  let (tp, _) ← r2.take (stop - r2.pos)
  let acc : TPAcc := { markers := #[{ code := Code.SOT, pos := r.pos, len := len + 2 }],
                       pocEntries := s.st.pocEntries, before := s.st.markers }
  let ((acc, total), rest) ←
    headerLoopCap c.limits c.csiz (sot.tpsot = 0) c.ppm tp.remaining acc s.total tp
  let part : TilePartHeader :=
    { sot, pos := r.pos, segments := acc.segments, markers := acc.markers,
      data := { offset := rest.pos, length := rest.remaining } }
  return (addPartCap c.limits.maxPackets s
    ⟨i, part, acc.pocEntries, s.st.markers + acc.markers.size, s.st.firstDone, total⟩, none)

/-- `partLoop` with a bounded number of stored packet lengths, changing the state in place. -/
def partLoopCap (c : Ctx) : Nat → CapState → Reader → LM CapState
  | 0, s, r =>
    attempt .codestream (.error (r.truncErr "codestream: fuel exhausted before EOC")) pure
      fun _ => pure s
  | fuel + 1, s, r =>
    match r.u16be with
    | .error _ =>
      attempt .codestream (.error (r.truncErr "codestream ends without EOC")) pure fun _ => pure s
    | .ok (m, _) =>
      if m == Code.EOC then pure s
      else if m != Code.SOT then
        attempt .codestream (.error (malformedAt r s!"expected SOT or EOC, found {hex m.toNat}"))
          pure fun _ => pure s
      else
        attempt (.tilePart r.pos) (readPartCap c s r)
          (fun x => partLoopCap c fuel (addPartCap c.limits.maxPackets s x.1) x.2) fun _ =>
          match salvagePartCap c s r with
          | .ok (s, some r) => partLoopCap c fuel s r
          | .ok (s, none) => pure s
          | .error e => if e.isLimit then throw e else pure s

/-- `tileLoop` with the number of packet lengths of each tile given in `counts`. -/
def tileLoopCap (L : Limits) (corr : Bool) (parts : Array (Array TilePartHeader)) (counts : Array Nat) :
    Nat → Nat → Nat → Array Tile → LM (Array Tile)
  | 0, _, _, acc => pure acc
  | n + 1, i, packets, acc =>
    let ps := parts[i]?.getD #[]
    if ps.isEmpty then tileLoopCap L corr parts counts n (i + 1) packets acc
    else
      attempt (.tile i) (assembleTile corr i ps)
        (fun t => do
          let packets := packets + counts[i]?.getD 0
          L.check (.atOffset .marker ((ps[0]?.map (·.pos)).getD 0)) .packets packets
          tileLoopCap L corr parts counts n (i + 1) packets (acc.push t))
        fun _ =>
          match salvageTile i ps with
          | some t => tileLoopCap L corr parts counts n (i + 1) packets (acc.push t)
          | none => tileLoopCap L corr parts counts n (i + 1) packets acc

/-- `tileParts` with at most `maxPackets` stored packet lengths, besides those of the segment that is
being read. -/
def tilePartsFast (L : Limits) (mh : MainHeader) (r : Reader) : LM (Array Tile) := do
  let n := numTiles mh.siz
  L.check (.atOffset r.stage r.pos) .tiles n
  let c : Ctx := { limits := L, csiz := mh.siz.csiz, numTiles := n,
                   ppm := mh.pointers.any (·.code == Code.PPM) }
  let s ← partLoopCap c r.remaining
    (.start n (mh.poc.foldl (fun a p => a + p.entries.size) 0) mh.markers.size) r
  tileLoopCap L (tnsotCorrection s.st.parts s.st.firstDone) s.st.parts s.counts n 0 0 #[]

private theorem map_bind {α β γ : Type} (x : Except Error α) (f : α → Except Error β) (g : β → γ) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl

private theorem map_ite {α β : Type} (g : α → β) (p : Prop) [Decidable p] (x y : Except Error α) :
    (if p then x else y).map g = if p then x.map g else y.map g := by split <;> rfl

/-- `salvagePartCap` does what `salvagePart` does. -/
theorem salvagePartCap_eq (c : Ctx) (st : TilePart.State) (size : st.parts.size = c.numTiles)
    (r : Reader) :
    salvagePartCap c (capState c.limits.maxPackets st) r =
      (salvagePart c st r).map fun x => (capState c.limits.maxPackets x.1, x.2) := by
  unfold salvagePartCap salvagePart
  simp only [map_bind, map_ite]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun sot => bind_congr fun _ => ?_
  have loop (first : Bool) (k : Nat) (x : MarkerPos) (tp : Reader) :=
    headerLoopCap_start c.limits c.csiz first c.ppm k (gridPlt st.parts)
      { markers := #[x], pocEntries := st.pocEntries, before := st.markers } rfl tp
  have prev : ((capState c.limits.maxPackets st).st.parts)[sot.isot.toNat]?.getD #[] =
      (st.parts[sot.isot.toNat]?.getD #[]).map (·.trim (c.limits.maxPackets < gridPlt st.parts)) :=
    trimGrid_get ..
  simp only [prev, Array.size_map]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · refine bind_congr fun _ => bind_congr fun _ => ?_
    exact ite_congr rfl (fun _ => rfl) fun _ => bind_congr fun _ => rfl
  · cases room : require r (decide (sot.isot.toNat < c.numTiles)) _ with
    | error => rfl
    | ok =>
      have inside : sot.isot.toNat < st.parts.size := by
        rw [size]
        unfold require at room
        split at room
        · exact of_decide_eq_true (by assumption)
        · cases room
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun tp => ?_
      refine (congrArg (· >>= _) (loop ..)).trans ?_
      cases headerLoop c.limits c.csiz (sot.tpsot = 0) c.ppm tp.1.remaining _ tp.1 with
      | error => rfl
      | ok z =>
        exact congrArg (fun s => Except.ok (s, none)) (addPartCap_eq c.limits.maxPackets st sot.isot.toNat
          { sot, pos := r.pos, segments := z.1.segments, markers := z.1.markers,
            data := { offset := z.2.pos, length := z.2.remaining } } z.1.pocEntries _ _ inside)

private theorem salvage_size {c : Ctx} {st z : TilePart.State} {r : Reader} {next : Option Reader}
    (ok : salvagePart c st r = .ok (z, next)) : z.parts.size = st.parts.size := by
  have bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
      (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
    cases x with
    | error => cases h
    | ok a => exact ⟨a, rfl, h⟩
  unfold salvagePart at ok
  iterate 4 obtain ⟨_, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · iterate 2 obtain ⟨_, _, ok⟩ := bind_ok ok
    split at ok
    · cases ok; rfl
    · obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok; rfl
  · iterate 5 obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok; simp

/-- `partLoopCap` ends in the bounded form of the state of `partLoop`, with the same report. -/
theorem partLoopCap_eq (c : Ctx) : ∀ (fuel : Nat) (st : TilePart.State) (r : Reader) (a : Report),
    st.parts.size = c.numTiles →
    partLoopCap c fuel (capState c.limits.maxPackets st) r a =
      (partLoop c fuel st r a).map fun x => (capState c.limits.maxPackets x.1, x.2)
  | 0, _, _, _, _ => rfl
  | fuel + 1, st, r, a, size => by
    unfold partLoopCap partLoop
    cases r.u16be with
    | error => rfl
    | ok q =>
      dsimp only
      split
      · rfl
      split
      · rfl
      have step := readPartCap_eq c st size r
      unfold attempt
      cases ref : readTilePart c st r with
      | ok z =>
        rw [ref] at step
        cases fast : readPartCap c (capState c.limits.maxPackets st) r with
        | error => rw [fast] at step; cases step
        | ok x =>
          rw [fast] at step
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at step
          dsimp only
          rw [step.1, step.2]
          exact partLoopCap_eq c fuel z.1 z.2 a ((read_size ref).trans size)
      | error e =>
        rw [ref] at step
        cases fast : readPartCap c (capState c.limits.maxPackets st) r with
        | ok => rw [fast] at step; cases step
        | error e' =>
          rw [fast] at step
          cases step
          dsimp only
          split
          · rfl
          rw [salvagePartCap_eq c st size]
          cases rest : salvagePart c st r with
          | error e' =>
            dsimp only [Except.map]
            split <;> rfl
          | ok z =>
            obtain ⟨z, _ | r'⟩ := z
            · rfl
            · exact partLoopCap_eq c fuel z r' _ ((salvage_size rest).trans size)

private theorem salvageTile_trim (o : Bool) (i : Nat) (ps : Array TilePartHeader) :
    salvageTile i (ps.map (·.trim o)) = (salvageTile i ps).map (·.trim o) := by
  have select (f : TileSegment → Option PPT) (h : ∀ s, f s.dropPlt = f s) :
      (fun (acc : Array PPT) (p : TilePartHeader) => acc ++ (p.trim o).segments.filterMap f) =
        fun acc p => acc ++ p.segments.filterMap f := by
    funext acc p; exact congrArg _ (select_trim o p.segments f h)
  unfold salvageTile
  simp only [foldl_parts]
  rw [select]
  case h => intro s; cases s <;> rfl
  simp only [Array.size_map]
  split <;> cases o <;> rfl

/-- `tileLoopCap` on the bounded state: the same tiles without lengths if `o`, and the same report. -/
theorem tileLoopCap_eq (L : Limits) (o corr : Bool) (parts : Array (Array TilePartHeader)) :
    ∀ (n i packets : Nat) (acc : Array Tile) (a : Report),
      tileLoopCap L corr (trimGrid o parts) (parts.map partsPlt) n i packets (acc.map (·.trim o)) a =
        (tileLoop L corr parts n i packets acc a).map fun x => (x.1.map (·.trim o), x.2)
  | 0, _, _, _, _ => rfl
  | n + 1, i, packets, acc, a => by
    have first (ps : Array TilePartHeader) :
        ((ps.map (·.trim o))[0]?.map (·.pos)).getD 0 = (ps[0]?.map (·.pos)).getD 0 := by
      cases h : ps[0]? <;> simp [h, TilePartHeader.trim]
    have empty (ps : Array TilePartHeader) : (ps.map (·.trim o)).isEmpty = ps.isEmpty := by
      simp [Array.isEmpty]
    unfold tileLoopCap tileLoop
    simp only [trimGrid_get, count_get, empty, first, assembleTile_trim]
    split
    · exact tileLoopCap_eq L o corr parts n (i + 1) packets acc a
    unfold attempt
    cases h : assembleTile corr i (parts[i]?.getD #[]) with
    | error e =>
      dsimp only [Except.map]
      split
      · rfl
      rw [salvageTile_trim]
      cases salvageTile i (parts[i]?.getD #[]) with
      | none => exact tileLoopCap_eq L o corr parts n (i + 1) packets acc _
      | some t =>
        dsimp only [Option.map]
        rw [← Array.map_push]
        exact tileLoopCap_eq L o corr parts n (i + 1) packets (acc.push t) _
    | ok t =>
      simp only [assembleTile_count h]
      dsimp only [Except.map]
      generalize L.check (.atOffset .marker _) .packets _ = k
      cases k with
      | error => rfl
      | ok =>
        rw [← Array.map_push]
        exact tileLoopCap_eq L o corr parts n (i + 1) _ (acc.push t) a

/-- **The compiled lenient parser stores a bounded number of packet lengths.** Tiles, report and errors
are the same for every input. -/
@[csimp] theorem tileParts_eq_fast : @tileParts = @tilePartsFast := by
  funext L mh r a
  unfold tileParts tilePartsFast
  dsimp only
  simp only [Bind.bind, StateT.bind, Except.bind]
  cases (liftM (L.check (.atOffset r.stage r.pos) .tiles (numTiles mh.siz)) : LM Unit) a with
  | error => rfl
  | ok q =>
    dsimp only
    rw [← capState_start L.maxPackets,
      show partLoopCap _ r.remaining (capState L.maxPackets _) r _ = _ from
        partLoopCap_eq _ _ _ _ _ (by simp)]
    cases partLoop _ r.remaining _ r q.2 with
    | error => rfl
    | ok z =>
      have tiles := tileLoopCap_eq L (L.maxPackets < gridPlt z.1.parts)
        (tnsotCorrection z.1.parts z.1.firstDone) z.1.parts (numTiles mh.siz) 0 0 #[] z.2
      rw [Array.map_empty] at tiles
      show _ = tileLoopCap L (tnsotCorrection (trimGrid _ z.1.parts) z.1.firstDone)
        (trimGrid _ z.1.parts) (z.1.parts.map partsPlt) _ 0 0 #[] z.2
      rw [tnsotCorrection_trim]
      refine Eq.trans ?_ tiles.symm
      dsimp only
      cases tileLoop L _ z.1.parts _ 0 0 #[] z.2 <;> rfl

/-- **Lenient parsing stores at most `maxPackets` packet lengths.** This is the state after any number
of tile-parts, skipped and shortened ones included. -/
theorem partLoopCap_stored {c : Ctx} {fuel : Nat} {st : TilePart.State} {r : Reader} {a b : Report}
    {z : CapState} (size : st.parts.size = c.numTiles)
    (ok : partLoopCap c fuel (capState c.limits.maxPackets st) r a = .ok (z, b)) :
    gridPlt z.st.parts ≤ c.limits.maxPackets := by
  rw [partLoopCap_eq c fuel st r a size] at ok
  cases ref : partLoop c fuel st r a with
  | error => rw [ref] at ok; cases ok
  | ok s => rw [ref] at ok; cases ok; exact capState_stored ..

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

/-- The bound of `checkResolutions` for the tiles that were merged, `tps` out of `present` (task
9.22). A tile that `mergeTiles` left out uses the main header's coding, which may have more
resolutions than its own headers declared. If no tile was left out, the first check has already
counted these tiles. -/
def checkMerged (L : Limits) (s : SIZ) (defaults : Coding) (present : Nat) (tps : Array TileParams) :
    Except Error Unit :=
  if tps.size = present then .ok () else checkResolutions L s defaults (tps.map (·.tile))

/-- `Header.parse` with recovery in the container and the tile-parts. The resolutions are counted
before the merge, which bounds its work, and again after it if it left out a tile. -/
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
  checkMerged L mh.siz defaults tiles.size tps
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

/-- `tilePackets` with a long `POC` list evaluated per resolution and component (task 9.21), as in
the strict decoder. -/
def tilePacketsPlan (P : Plan) (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (hs : Option Tier2.Headers.HeaderStream) (passesBefore : Nat) : LM TileCodeBlocks := do
  let (g, coding) ← Layout.ofHeader h tp.index
  let route := P.route g coding.progression coding.poc
  L.check Tier2.Packet.loc .packets (route.work g)
  let (precs, base, spans) ← initPrecincts L g
  let (buf, parts) ← tileData data tp.tile
  let body := Reader.ofByteArray buf .tier2
  let same := hs.isNone
  let hdr := match hs with
    | some s => Reader.ofByteArray s.bytes .tier2
    | none => body
  stopAt tp.index
    (route.forPackets g coding.poc (packetStep L coding base same passesBefore) { precs, hdr, body })
    (fun s =>
      let t := collect tp.index spans parts buf.size same s
      attempt (.packets tp.index t.packets) (checkConsumed tp hs t) pure fun _ => pure t)
    fun s => pure (collect tp.index spans parts buf.size same s)

/-- No plan changes the packets that are read, the report or the first error. -/
theorem tilePacketsPlan_eq (P : Plan) : tilePacketsPlan P = tilePackets := by
  funext L h data tp hs passesBefore
  unfold tilePacketsPlan tilePackets
  simp only [Plan.route_work, Plan.route_forPackets, iterationWork_eq_idx, iterationWorkIdx,
    forPackets_eq_idx]

/-- Tier-2 of one tile with tile-parts. `none` if its packed packet headers are unusable. -/
def readTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams) (ranks : Array Nat)
    (passesBefore : Nat) : LM (Option TileCodeBlocks) :=
  attempt (.tile tp.index) (Tier2.Headers.headerStreamAt h data tp ranks)
    (fun hs => some <$> tilePackets L h data tp hs passesBefore) fun _ => pure none

/-- `readTile` with a plan for the `POC` list (task 9.21). -/
def readTilePlan (P : Plan) (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (ranks : Array Nat) (passesBefore : Nat) : LM (Option TileCodeBlocks) :=
  attempt (.tile tp.index) (Tier2.Headers.headerStreamAt h data tp ranks)
    (fun hs => some <$> tilePacketsPlan P L h data tp hs passesBefore) fun _ => pure none

/-- No plan changes what `readTile` returns. -/
theorem readTilePlan_eq (P : Plan) : readTilePlan P = readTile := by
  funext L h data tp ranks passesBefore
  unfold readTilePlan readTile
  rw [tilePacketsPlan_eq]

/-- Tier-2 needs the header entry of its own tile only (task 9.3d, as `Decode.packetStepAt_eq`). -/
theorem readTile_onlyTile (L : Limits) (h : Header) (data : ByteArray) (tp : TileParams)
    (ranks : Array Nat) (passesBefore : Nat) :
    readTile L (Decode.onlyTile (Decode.tileTable h) h tp.index) data tp ranks passesBefore =
      readTile L h data tp ranks passesBefore := by
  have hs : Tier2.Headers.headerStreamAt (Decode.onlyTile (Decode.tileTable h) h tp.index) data tp
      ranks = Tier2.Headers.headerStreamAt h data tp ranks := by
    unfold Decode.onlyTile; split <;> rfl
  unfold readTile tilePackets
  simp only [hs, Decode.ofHeader_onlyTile]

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

/-- The step of `scan` for one code-block, testing first for blocks without passes. -/
@[inline] def scanStep (data : ByteArray) (g : Layout) (reduce t : Nat) (r : Report) (x : BlockRef) :
    Report :=
  if x.block.numPasses = 0 then r
  else if retained g reduce x then
    match blockError data (g.comp x.comp).params x.res x.band.band x.block with
    | some e => r.add ⟨.codeBlock t x.comp x.res x.prec x.bandIdx x.block.geom.index, e⟩
    | none => r
  else r

/-- `scan` of a whole packet store, without a list of its code-blocks (task 9.3d). -/
def scanStore (data : ByteArray) (g : Layout) (reduce t : Nat) (x : TileCodeBlocks) (r : Report) :
    Report :=
  x.comps.toList.zipIdx.foldl (fun r (rs, i) =>
    rs.toList.zipIdx.foldl (fun r (ps, q) =>
      ps.foldl (fun r p =>
        p.bands.toList.zipIdx.foldl (fun r (b, bi) =>
          b.blocks.foldl (fun r cb => scanStep data g reduce t r
            { comp := i, res := q, prec := p.index, bandIdx := bi, band := b, block := cb }) r) r)
        r) r) r

/-- The traversal without the list finds the same damage. -/
theorem scanStore_eq (data : ByteArray) (g : Layout) (reduce t : Nat) (x : TileCodeBlocks)
    (r : Report) : scanStore data g reduce t x r = scan data g reduce t x.blocks r := by
  have step : (fun (r : Report) (x : BlockRef) =>
      if retained g reduce x then
        match blockError data (g.comp x.comp).params x.res x.band.band x.block with
        | some e => r.add ⟨.codeBlock t x.comp x.res x.prec x.bandIdx x.block.geom.index, e⟩
        | none => r
      else r) = scanStep data g reduce t := by
    funext r x
    unfold scanStep
    by_cases h : x.block.numPasses = 0
    · simp [h, retained]
    · simp only [h, ↓reduceIte]
  unfold scanStore scan TileCodeBlocks.blocks
  rw [step]
  simp only [List.foldl_flatMap, List.foldl_map, Array.foldl_toList]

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

/-- `tile` with one computation of the tile's geometry and with `scanStore` (task 9.3d). -/
def tileFast (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option TileCodeBlocks) : LM Decode.CenteredTile := fun r => do
  let (g, coding) ← Layout.ofHeader h t
  match tcb with
  | none =>
    let sources ← TileDispatch.tile L h data g coding none reduce
    return (⟨g, coding, sources, 0⟩, r)
  | some x =>
    let found := scanStore data g reduce t x {}
    if found.total = 0 then
      let sources ← TileDispatch.tile L h data g coding (some x) reduce
      return (⟨g, coding, sources, 0⟩, r)
    else
      let sources ← TileDispatch.tile L h data g coding (some (blank data g x)) reduce
      return (⟨g, coding, sources, 0⟩, r.append found)

/-- The compiled decoder runs `tileFast`. -/
@[csimp] theorem tile_eq_fast : @tile = @tileFast := by
  funext L h data reduce t tcb r
  unfold tile tileFast Decode.centeredTile
  simp only [scanStore_eq]
  have ok (p : Layout × Coding) {β : Type} (f : Layout × Coding → Except Error β) :
      (Except.ok p >>= f) = f p := rfl
  cases tcb <;> cases Layout.ofHeader h t with
  | error => rfl
  | ok p => simp only [ok, bind_assoc, pure_bind]

/-- Reconstruction needs the header entry of its own tile only. -/
theorem tile_onlyTile (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option TileCodeBlocks) :
    tile L (Decode.onlyTile (Decode.tileTable h) h t) data reduce t tcb =
      tile L h data reduce t tcb := by
  funext r
  unfold tile
  simp only [Decode.ofHeader_onlyTile, Decode.centeredTile_onlyTile]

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

/-- `readStep` with the tile's header entry taken from `Decode.tileTable h`. -/
def readStepAt (tbl : Array (Option TileParams)) (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) : Except Error (Job × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  match present with
  | some tp =>
    let (tcb, r) ← readTile L (Decode.onlyTile tbl h tp.index) data tp (idx.getD j #[]) passes {}
    return (((t, tcb), r), (match tcb with | some x => passes + x.passes | none => passes), j + 1)
  | none => return (((t, none), {}), passes, j)

/-- The table does not change a step, its report or its error. -/
theorem readStepAt_eq (L : Limits) (h : Header) (data : ByteArray) (idx : Array (Array Nat)) :
    readStepAt (Decode.tileTable h) L h data idx = readStep L h data idx := by
  funext s t
  unfold readStepAt readStep
  simp only [readTile_onlyTile]

/-- `readStepAt` with the main header's plan. -/
def readStepPlan (P : Plan) (tbl : Array (Option TileParams)) (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) (s : Nat × Nat) (t : Nat) : Except Error (Job × Nat × Nat) := do
  let (passes, j) := s
  let present := match h.tiles[j]? with
    | some tp => if tp.index = t then some tp else none
    | none => none
  match present with
  | some tp =>
    let (tcb, r) ← readTilePlan P L (Decode.onlyTile tbl h tp.index) data tp (idx.getD j #[]) passes {}
    return (((t, tcb), r), (match tcb with | some x => passes + x.passes | none => passes), j + 1)
  | none => return (((t, none), {}), passes, j)

/-- No plan changes a step, its report or its error. -/
theorem readStepPlan_eq (P : Plan) (L : Limits) (h : Header) (data : ByteArray)
    (idx : Array (Array Nat)) :
    readStepPlan P (Decode.tileTable h) L h data idx = readStep L h data idx := by
  rw [← readStepAt_eq]
  funext s t
  simp only [readStepPlan, readStepAt, readTilePlan_eq]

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

/-- `tiles` with the schedule of `Decode.withTilesPar` after task 9.16: one lookup of the header
entries for the image, and tasks only for tiles large enough to pay for them. -/
def tilesFast (L : Limits) (h : Header) (data : ByteArray) (reduce : Nat) (idx : Array (Array Nat))
    (initial : Array NativeOutput.OutputComponent) :
    LM (Array NativeOutput.OutputComponent × Nat) := fun r => do
  let tbl := Decode.tileTable h
  let plan := Plan.ofHeader h
  let w := Parallel.transformWidth L
  let grid := List.range (numTiles h.siz)
  let q ← if pos : (2 ≤ w ∧ 2 ≤ numTiles h.siz) ∧
      Parallel.worthTileTask (Decode.tileSamples h.siz) h.siz.csiz then
      Parallel.pipeline w (by omega) (readStepPlan plan tbl L h data idx)
        (fun (job : Job) => Task.spawn fun _ =>
          tile L (Decode.onlyTile tbl h job.1.1) data reduce job.1.1 job.1.2 job.2)
        (fun s job => job.get >>= commit L h reduce s) grid (0, 0) ((initial, 0), r)
    else
      Parallel.interleave (readStepPlan plan tbl L h data idx)
        (fun s job => tile L (Decode.onlyTile tbl h job.1.1) data reduce job.1.1 job.1.2 job.2 >>=
          commit L h reduce s)
        grid (0, 0) ((initial, 0), r)
  return q.2

/-- The compiled decoder runs `tilesFast`; it gives the same samples, report and first error. -/
@[csimp] theorem tiles_eq_fast : @tiles = @tilesFast := by
  funext L h data reduce idx initial r
  have pipe (w : Nat) (pos : 0 < w) :=
    Parallel.pipeline_eq w pos (readStep L h data idx)
      (fun (job : Job) => Task.spawn fun _ => tile L h data reduce job.1.1 job.1.2 job.2)
      (fun s job => job.get >>= commit L h reduce s)
      (fun s job => tile L h data reduce job.1.1 job.1.2 job.2 >>= commit L h reduce s)
      (fun _ _ => rfl)
  unfold tiles tilesFast
  simp only [readStepPlan_eq, tile_onlyTile, pipe, dite_eq_ite, ite_self]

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
