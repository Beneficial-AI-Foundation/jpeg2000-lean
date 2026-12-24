import JPEG2000.Image
import Encode.Encode
import Encode.Tier2
import Tests.Image

/-!
# Adversarial streams: one per OpenJPEG/JasPer CVE class (task 9.2)

Plan.md §3 rules 1–3, §8.7, §7 row 9 (M9: every CVE-class stream is rejected or bounded).
T.800 Annex A (marker segments), Annex B (tiles, precincts, packets, progression), Annex D,
Annex H (ROI), Annex I (JP2 boxes).

A regression suite for **this** decoder: each case is a malformed or extreme input of a class
that has a history of memory-safety, division-by-zero or resource bugs in C decoders. The
classes, the public CVE examples and the outcomes are tabulated in `docs/adversarial.md`.

* **Construction.** Everything is built here from the reference encoder and the marker
  serialisers (`Encode/`): `baseStream` encodes a small image and reads its header records
  back; a case changes the records (`Stream`) and `build` serialises them again. Nothing is
  derived from third-party files.
* **Outcome.** Every case runs `JPEG2000.decode` and, on success, `interleaved8` (which forces
  every lazily mapped sample) under `Limits.strict` and under the default limits. The exact
  outcome is asserted: the `Error` constructor, its stage, a fragment of its description (so
  that the intended check is the one that fired) or its `LimitKind` with the bound in force; or
  success with the exact size and channel count, optionally with the pixels of a reference
  stream.
* **Time.** Each run must finish within `timeBoundMs`, a generous bound against unbounded work.
  The time is the smaller of wall and CPU time, and the best of up to three runs (`timedWithin`),
  so that other work on the machine does not count.
* **Truncation.** Every proper prefix of a raw and of a JP2 stream is rejected, and the prefixes
  ending at a marker or box boundary with the exact constructor.

`JPEG2000_ADVERSARIAL_VERBOSE=1` prints every outcome with its time.
-/

namespace JPEG2000.Tests.Adversarial

open JPEG2000 JPEG2000.Marker JPEG2000.TilePart
open JPEG2000.Tests.Image (be box cdef jp2WithColour)

/-! ## Outcomes -/

/-- The asserted outcome of one decode. -/
inductive Expect where
  /-- Success: width, height and number of channels (with alpha). -/
  | image (w h channels : Nat)
  /-- `Error.malformed` at a stage; the description contains `what`. -/
  | malformed (s : Stage) (what : String)
  /-- `Error.truncated` at a stage; the description contains `what`. -/
  | truncated (s : Stage) (what : String)
  /-- `Error.unsupported` at a stage; the description contains `what`. -/
  | unsupported (s : Stage) (what : String)
  /-- `Error.limitExceeded` at a stage for a kind, with the bound of the limits in force. -/
  | limit (s : Stage) (k : LimitKind)
  /-- As `limit`, with the exact reported value. -/
  | limitAt (s : Stage) (k : LimitKind) (v : Nat)
  deriving Repr, Inhabited

/-- A successful decode: size, channel count (with alpha) and interleaved 8-bit samples. -/
structure Decoded where
  /-- Width. -/
  width : Nat
  /-- Height. -/
  height : Nat
  /-- Channels, alpha included. -/
  channels : Nat
  /-- The interleaved 8-bit samples (without alpha). -/
  bytes : ByteArray

/-- Decodes and renders, so that every sample is computed. -/
def run1 (L : Limits) (d : ByteArray) : Except Error Decoded := do
  let img ← decode L d
  let bytes ← img.interleaved8 L
  return { width := img.width, height := img.height,
           channels := img.channels.size + (if img.alpha.isSome then 1 else 0), bytes }

/-- Whether `s` contains `t`. -/
def contains (s t : String) : Bool := (s.splitOn t).length > 1

/-- Whether a result is the expected outcome under limits `L`. -/
def Expect.holds (L : Limits) : Expect → Except Error Decoded → Bool
  | .image w h c, .ok d => d.width == w && d.height == h && d.channels == c
  | .malformed s t, .error (.malformed l w) => l.stage == s && contains w t
  | .truncated s t, .error (.truncated l w) => l.stage == s && contains w t
  | .unsupported s t, .error (.unsupported l w) => l.stage == s && contains w t
  | .limit s k, .error (.limitExceeded l k' v b) =>
    l.stage == s && k' == k && b == L.bound k && b < v
  | .limitAt s k w, .error (.limitExceeded l k' v b) =>
    l.stage == s && k' == k && b == L.bound k && b < v && v == w
  | _, _ => false

/-- Rendering of a result for the report. -/
def describe : Except Error Decoded → String
  | .ok d => s!"ok {d.width}x{d.height}x{d.channels}"
  | .error e => toString e

/-- One adversarial case. -/
structure Case where
  /-- Name, as in `docs/adversarial.md`. -/
  name : String
  /-- The input. -/
  data : ByteArray
  /-- The outcome under `Limits.strict`. -/
  strict : Expect
  /-- The outcome under the default limits. -/
  dflt : Expect := strict
  /-- A stream whose pixels a successful decode must reproduce. -/
  ref : Option ByteArray := none
  /-- A time bound tighter than `timeBoundMs`, in milliseconds. -/
  ms : Option Nat := none

/-- Time bound of one decode, in milliseconds. -/
def timeBoundMs : Nat := 10000

/-! ## Building streams -/

/-- A marker segment: the marker and its body. -/
abbrev Seg := UInt16 × ByteArray

/-- One tile-part. -/
structure Part where
  /-- `Isot`. -/
  isot : Nat := 0
  /-- `Psot` (`none`: the true length). -/
  psot : Option Nat := none
  /-- `TPsot`. -/
  tpsot : Nat := 0
  /-- `TNsot`. -/
  tnsot : Nat := 1
  /-- Header segments between `SOT` and `SOD`. -/
  segs : List Seg := []
  /-- The bit-stream data. -/
  data : ByteArray := ByteArray.empty
  deriving Inhabited

/-- A codestream as records; the serialisers write them without any validity check. -/
structure Stream where
  /-- `SIZ`. -/
  siz : SIZ
  /-- `COD`. -/
  cod : COD
  /-- `QCD`. -/
  qcd : QCD
  /-- Further main-header segments. -/
  extra : List Seg := []
  /-- The tile-parts. -/
  parts : List Part := []
  /-- Whether `EOC` is written. -/
  eoc : Bool := true
  deriving Inhabited

/-- Bytes from a list. -/
def ba (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `n` copies of a byte array. -/
def times (n : Nat) (b : ByteArray) : ByteArray := n.fold (fun _ _ acc => acc ++ b) ByteArray.empty

/-- `n` zero bytes: as tile data, `n` empty packets (B.10.3). -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A parameterless marker. -/
def marker (c : UInt16) : ByteArray := ba (Encode.Marker.be16 c)

/-- Concatenated marker segments. -/
def segBytes (l : List Seg) : ByteArray :=
  l.foldl (fun a (c, b) => a ++ Encode.Marker.segment c b) ByteArray.empty

/-- Serialises a tile-part. -/
def Part.bytes (p : Part) : ByteArray :=
  let tail := segBytes p.segs ++ marker Code.SOD ++ p.data
  let sot : SOT := { isot := p.isot.toUInt16, psot := (p.psot.getD (12 + tail.size)).toUInt32,
                     tpsot := p.tpsot.toUInt8, tnsot := p.tnsot.toUInt8 }
  Encode.Marker.segment Code.SOT (Encode.TilePart.serializeSOT sot) ++ tail

/-- Serialises `SOC`, `SIZ` and the given main-header segments. -/
def mainOf (siz : ByteArray) (l : List Seg) : ByteArray :=
  marker Code.SOC ++ segBytes ((Code.SIZ, siz) :: l)

/-- The `COD` segment of a stream. -/
def Stream.codSeg (s : Stream) : Seg := (Code.COD, Encode.Marker.serializeCOD s.cod)

/-- The `QCD` segment of a stream. -/
def Stream.qcdSeg (s : Stream) : Seg := (Code.QCD, Encode.Marker.serializeQCD s.qcd)

/-- The bytes from the first `SOT` on. -/
def Stream.tail (s : Stream) : ByteArray :=
  s.parts.foldl (fun a p => a ++ p.bytes) ByteArray.empty ++
    (if s.eoc then marker Code.EOC else ByteArray.empty)

/-- Serialises a stream. -/
def build (s : Stream) : ByteArray :=
  mainOf (Encode.Marker.serializeSIZ s.siz) (s.codSeg :: s.qcdSeg :: s.extra) ++ s.tail

/-- The encoder's codestream of a 16 × 16 image of `nc` 8-bit components (2 levels). -/
def baseBytes (nc : Nat) : ByteArray :=
  let comp (c : Nat) : Encode.Component :=
    { depth := 8, samples := (Array.range 256).map fun i => Int.ofNat ((i * (7 + 4 * c) + i / 16 * 31) % 256) }
  ((Encode.encode { levels := 2 }
    { width := 16, height := 16, comps := (Array.range nc).map comp }).toOption).getD ByteArray.empty

/-- `baseBytes` read back into records (the controls check that `build` reproduces it). -/
def baseStream (nc : Nat) : Stream :=
  let d := baseBytes nc
  match Header.parse {} d with
  | .error _ => default
  | .ok h =>
    let rg := ((h.tiles[0]?.bind (·.tile.parts[0]?)).map (·.data)).getD default
    { siz := h.siz, cod := h.main.cod, qcd := h.main.qcd,
      parts := [{ data := d.extract rg.offset (rg.offset + rg.length) }] }

/-- Replaces the coding style of `COD`. -/
def Stream.style (s : Stream) (f : CodingStyle → CodingStyle) : Stream :=
  { s with cod := { s.cod with style := f s.cod.style } }

/-- Replaces the tile data by one tile-part holding `d`. -/
def Stream.data (s : Stream) (d : ByteArray) : Stream := { s with parts := [{ data := d }] }

/-- Changes the first tile-part. -/
def Stream.part (s : Stream) (f : Part → Part) : Stream :=
  { s with parts := match s.parts with
      | p :: ps => f p :: ps
      | [] => [] }

/-- Adds a main-header segment. -/
def Stream.add (s : Stream) (c : UInt16) (b : ByteArray) : Stream :=
  { s with extra := s.extra ++ [(c, b)] }

/-- A `w × h` image of `nc` 8-bit components in one tile, `nl` levels, 64 × 64 code-blocks,
one layer, no quantisation (`ε = 8`, two guard bits), with tile data `d`. -/
def plain (w h nc nl : Nat) (d : ByteArray) : Stream :=
  { siz := { rsiz := 0, xsiz := w.toUInt32, ysiz := h.toUInt32, xosiz := 0, yosiz := 0,
             xtsiz := w.toUInt32, ytsiz := h.toUInt32, xtosiz := 0, ytosiz := 0,
             components := Array.replicate nc { signed := false, depth := 8, dx := 1, dy := 1 } },
    cod := { sop := false, eph := false, progression := .lrcp, layers := 1, mct := false,
             style := { levels := nl.toUInt8, xcb := 4, ycb := 4, cbStyle := 0,
                        transform := .reversible53, precincts := none } },
    qcd := { guardBits := 2, quant := .none (Array.replicate (3 * nl + 1) 8) },
    parts := [{ data := d }] }

/-- Sets the tile size. -/
def Stream.tiles (s : Stream) (w h : Nat) : Stream :=
  { s with siz := { s.siz with xtsiz := w.toUInt32, ytsiz := h.toUInt32 } }

/-- Uses precincts of size `2^pp` at every resolution. -/
def Stream.precincts (s : Stream) (pp : Nat) : Stream :=
  s.style fun c => { c with precincts := some (Array.replicate (c.levels.toNat + 1)
    { ppx := pp.toUInt8, ppy := pp.toUInt8 }) }

/-- Packet-header bits (padded and stuffed as in B.10.1) followed by a packet body. -/
def packet (bits : List Bool) (body : ByteArray := ByteArray.empty) : ByteArray :=
  ⟨(({} : Encode.Tier2.BitWriter).bits bits).finish⟩ ++ body

/-- `n` equal bits. -/
def rep (n : Nat) (b : Bool) : List Bool := List.replicate n b

/-- A 16 × 16 one-block image whose only packet is `d`. -/
def oneBlock (d : ByteArray) : ByteArray := build (plain 16 16 1 0 d)

/-! ## The cases, by class -/

/-- Well-formed controls: the builders themselves are right. -/
def controls : List Case :=
  let g := baseStream 1
  let c := baseStream 3
  [ { name := "control: grey", data := build g, strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "control: colour", data := build c, strict := .image 16 16 3, ref := baseBytes 3 },
    { name := "control: empty packets", data := build (plain 16 16 1 2 (zeros 3)),
      strict := .image 16 16 1 },
    { name := "control: one block", strict := .image 16 16 1,
      data := oneBlock (packet ([true, true, true, false, false] ++ Encode.Tier2.natBits 2 3)
        (ba [0x12, 0x34])) } ]

/-- Class 1: huge tile counts and tile indices. -/
def tileCount : List Case :=
  let g := baseStream 1
  [ { name := "tiles: 1024x1024 image, 1x1 tiles", strict := .limit .marker .tiles,
      data := build ((plain 1024 1024 1 0 (zeros 1)).tiles 1 1) },
    { name := "tiles: 2^32-1 square, 1x1 tiles", strict := .limit .marker .imageSide,
      data := build ((plain 0xFFFFFFFF 0xFFFFFFFF 1 0 (zeros 1)).tiles 1 1) },
    { name := "tiles: 4096 declared, one present",
      data := build ((plain 256 256 1 0 (zeros 1)).tiles 4 4),
      strict := .limit .marker .tiles, dflt := .image 256 256 1 },
    { name := "tiles: 65025 tiles x 100 components",
      data := build ((plain 255 255 100 0 (zeros 1)).tiles 1 1),
      strict := .limit .marker .components, dflt := .limit .marker .codeBlocks },
    { name := "tiles: Isot = number of tiles", data := build (g.part ({ · with isot := 1 })),
      strict := .malformed .marker "number of tiles" },
    { name := "tiles: Isot = 65535", data := build (g.part ({ · with isot := 65535 })),
      strict := .malformed .marker "Isot = 65535" },
    { name := "tiles: 17 tile-parts of one tile",
      data := build { g with parts := (List.range 17).map fun i =>
        { tpsot := i, tnsot := 17, data := if i = 0 then (g.parts.headD default).data else .empty } },
      strict := .limit .marker .tilePartsPerTile, dflt := .image 16 16 1, ref := baseBytes 1 },
    { name := "tiles: first tile outside the image",
      data := build { g with siz := { g.siz with xsiz := 0xFFFFFFFF, xosiz := 0xFFFFFFEF, xtsiz := 1 } },
      strict := .malformed .marker "first tile does not meet" } ]

/-- Class 1, one-sample tiles (task 9.16): `n` tiles of 64 components in a row, of which the first
`present` have data, `body` for each component. -/
def tinyTiles (n present : Nat) (body : List UInt8) : ByteArray :=
  let data := ba (List.replicate 64 body).flatten
  build { (plain n 1 64 0 .empty).tiles 1 1 with
    parts := (List.range present).map fun i => { isot := i, data } }

/-- Tiles so small that everything but the samples dominates. The time bounds are less than half of
what the decoder took before task 9.16, and about four times or more what it takes now. The pixels must
be those of the same image sent as one empty tile. -/
def tinyTileCases : List Case :=
  [ { name := "tiles: 16384 one-sample tiles x 64 components, one present",
      data := tinyTiles 16384 1 [0], strict := .limit .marker .components,
      dflt := .image 16384 1 64, ms := some 4000,
      ref := build (plain 16384 1 64 0 (zeros 64)) },
    { name := "tiles: 8192 one-sample tiles x 64 components, all empty",
      data := tinyTiles 8192 8192 [0], strict := .limit .marker .components,
      dflt := .image 8192 1 64, ms := some 2000,
      ref := build (plain 8192 1 64 0 (zeros 64)) } ]

/-- Class 2: zero-sized, tiny and very many precincts. -/
def precinctCases : List Case :=
  [ { name := "precincts: exponent 0 above resolution 0",
      data := build ((plain 16 16 1 2 (zeros 64)).precincts 0),
      strict := .malformed .marker "precinct size exponent 0" },
    { name := "precincts: exponent 0 at resolution 0 only",
      data := build ((plain 16 16 1 2 (zeros 18)).style fun c =>
        { c with precincts := some #[⟨0, 0⟩, ⟨15, 15⟩, ⟨15, 15⟩] }),
      strict := .image 16 16 1 },
    { name := "precincts: exponent 0, no decomposition",
      data := build ((plain 16 16 1 0 (zeros 256)).precincts 0), strict := .image 16 16 1 },
    { name := "precincts: 2^20 one-sample precincts",
      data := build ((plain 1024 1024 1 0 (zeros 8)).precincts 0),
      strict := .limit .marker .codeBlocks, dflt := .truncated .tier2 "packet header" },
    { name := "precincts: 2^24 precincts",
      data := build ((plain 4096 4096 1 0 (zeros 8)).precincts 0),
      strict := .limit .marker .imageArea, dflt := .limit .marker .codeBlocks },
    { name := "precincts: array shorter than the levels",
      data := build ((plain 16 16 1 2 (zeros 3)).style fun c =>
        { c with precincts := some #[⟨15, 15⟩] }),
      strict := .truncated .marker "u8" } ]

/-- Class 3: overflowing or inconsistent code-block sizes. -/
def codeBlockCases : List Case :=
  let g := baseStream 1
  let cb (x y : UInt8) := build (g.style ({ · with xcb := x, ycb := y }))
  [ { name := "code-blocks: width exponent 11", data := cb 9 0,
      strict := .malformed .marker "code-block size exponents" },
    { name := "code-blocks: 1024x1024", data := cb 8 8,
      strict := .malformed .marker "code-block size exponents" },
    { name := "code-blocks: exponent bytes 255", data := cb 255 255,
      strict := .malformed .marker "code-block size exponents" },
    { name := "code-blocks: 1024x4 (largest width allowed)",
      data := build ((plain 2048 16 1 0 (zeros 1)).style ({ · with xcb := 8, ycb := 0 })),
      strict := .image 2048 16 1 },
    { name := "code-blocks: 65536 of 4x4",
      data := build ((plain 1024 1024 1 0 (zeros 1)).style ({ · with xcb := 0, ycb := 0 })),
      strict := .limit .marker .codeBlocks, dflt := .image 1024 1024 1 },
    { name := "code-blocks: COC with an invalid size",
      data := build (g.add Code.COC (Encode.Marker.serializeCOC 1
        { component := 0, style := { g.cod.style with xcb := 7, ycb := 7 } })),
      strict := .malformed .marker "code-block size exponents" },
    { name := "code-blocks: COC for component Csiz",
      data := build (g.add Code.COC (Encode.Marker.serializeCOC 1
        { component := 1, style := g.cod.style })),
      strict := .malformed .marker "component index 1" },
    { name := "code-blocks: high-throughput style bit",
      data := build (g.style ({ · with cbStyle := 0x40 })),
      strict := .unsupported .marker "HT" },
    { name := "code-blocks: reserved style bit",
      data := build (g.style ({ · with cbStyle := 0x80 })),
      strict := .malformed .marker "reserved code-block style" } ]

/-- Class 4: malformed tag trees and packet headers. Hand-written header bits of a one-block
packet: non-empty, included, zero bit-planes (tag tree, at most `Mb = 9`), passes, `Lblock`,
length. -/
def tagTreeCases : List Case :=
  let start := [true, true, true]
  [ { name := "tag tree: zero bit-planes run past Mb",
      data := oneBlock (packet ([true, true] ++ rep 200 false)),
      strict := .malformed .tier2 "tag-tree value exceeds" },
    { name := "tag tree: ends inside the zero bit-planes", data := oneBlock (ba [0xC0]),
      strict := .truncated .tier2 "packet header" },
    { name := "tag tree: three-level tree, runaway root",
      data := build ((plain 16 16 1 0 (packet (rep 4 true ++ rep 200 false))).style
        ({ · with xcb := 0, ycb := 0 })),
      strict := .malformed .tier2 "tag-tree value exceeds" },
    { name := "tag tree: header of 0xFF bytes",
      data := oneBlock (ba (List.replicate 64 0xFF)),
      strict := .malformed .tier2 "Lblock" },
    { name := "tag tree: header ends in a stuffing position", data := oneBlock (ba [0xFF]),
      strict := .truncated .tier2 "packet header" },
    { name := "packet: empty tile data", data := oneBlock .empty, strict := .truncated .tier2 "packet header" },
    { name := "packet: Lblock increment 40",
      data := oneBlock (packet (start ++ [false] ++ rep 40 true ++ [false])),
      strict := .malformed .tier2 "Lblock" },
    { name := "packet: 35-bit length field",
      data := oneBlock (packet (start ++ [false] ++ rep 32 true ++ [false] ++ rep 35 true)),
      strict := .malformed .tier2 "bit field of 35" },
    { name := "packet: segment length 2^32-1",
      data := oneBlock (packet (start ++ [false] ++ rep 29 true ++ [false] ++ rep 32 true)),
      strict := .truncated .tier2 "packet body" },
    { name := "packet: segment one byte past the data",
      data := oneBlock (packet (start ++ [false, false] ++ Encode.Tier2.natBits 3 3) (ba [1, 2])),
      strict := .truncated .tier2 "packet body" } ]

/-- An `n × n` image of three components with ICT and `nl` levels of 9/7, seven guard bits and `ε = 8`
(`Mb = 14`), `RGN` shift 255 in each component. One block of component 0 is coded, with one pass and
`zbp` zero bit-planes: its first bit is in plane `268 − zbp`. -/
def roiPlane (n nl zbp : Nat) : ByteArray :=
  let blk := packet ([true, true] ++ rep zbp false ++ [true] ++ Encode.Tier2.passBits 1 ++
    rep (Encode.Tier2.lblockInc 1 6) true ++ [false] ++
    Encode.Tier2.natBits 6 (3 + Encode.Tier2.lblockInc 1 6)) (zeros 6)
  let s := plain n n 3 nl (blk ++ zeros (3 * nl + 2))
  build { s with
    cod := { s.cod with mct := true, style := { s.cod.style with transform := .irreversible97 } }
    qcd := { guardBits := 7,
             quant := .expounded (Array.replicate (3 * nl + 1) { exponent := 8, mantissa := 0 }) }
    extra := (List.range 3).map fun c =>
      (Code.RGN, Encode.Marker.serializeRGN 3 { component := c.toUInt16, shift := 255 }) }

/-- Class 5: excess coding passes and tier-1 work. Passes beyond `3K − 2` code nothing and are
dropped (ledger decision 5.8, as OpenJPEG), so an excess is bounded, not rejected; more than 109
passes are read as two codeword segments (decision 4.9). -/
def passCases : List Case :=
  -- `n` passes with `zbp` zero bit-planes over the body `d` (empty when `n > 109`)
  let blk (n zbp : Nat) (d : ByteArray) : ByteArray :=
    let inc := Encode.Tier2.lblockInc n d.size
    let len := if n > 109 then rep (3 + Nat.log2 109 + 3 + Nat.log2 (n - 109)) false
      else Encode.Tier2.natBits d.size (3 + inc + Nat.log2 n)
    packet ([true, true] ++ rep zbp false ++ [true] ++ Encode.Tier2.passBits n ++
      rep inc true ++ [false] ++ len) d
  -- 37 bit-planes: the most that E-2 allows
  let deep (s : Stream) : Stream :=
    { s with qcd := { guardBits := 7, quant := .none (Array.replicate 1 31) } }
  [ { name := "passes: 164 in one block (Mb = 9)", data := oneBlock (blk 164 0 .empty),
      strict := .limit .tier2 .passesPerCodeBlock, dflt := .image 16 16 1 },
    { name := "passes: one more than 3K-2", data := oneBlock (blk 26 0 .empty),
      strict := .image 16 16 1 },
    { name := "passes: no coded bit-plane left", data := oneBlock (blk 1 9 .empty),
      strict := .image 16 16 1 },
    { name := "passes: 25 passes over a body of 0xFF",
      data := oneBlock (blk 25 0 (ba (List.replicate 100 0xFF))), strict := .image 16 16 1 },
    { name := "passes: 16 full blocks of 109 passes, no data",
      data := build ((deep (plain 256 256 1 0 (times 16 (blk 109 0 .empty)))).precincts 6),
      strict := .image 256 256 1 },
    -- Finding A2 (docs/adversarial.md, fixed by task 9.9): this stream took longer than
    -- `timeBoundMs` when blocks above 31 planes ran on boxed coefficients.
    { name := "passes: 1024 full blocks of 109 passes, no data",
      data := build ((deep (plain 2048 2048 1 0 (times 1024 (blk 109 0 .empty)))).precincts 6),
      strict := .limit .marker .imageArea, dflt := .image 2048 2048 1 },
    -- `RGN` shift 255 and two layers: 292 planes, 218 passes in each block, three limbs.
    { name := "passes: 64 full blocks of 218 passes at 292 planes",
      data :=
        let more := packet ([true, true] ++ Encode.Tier2.passBits 109 ++ rep 10 false)
        let s := (deep (plain 512 512 1 0 (times 64 (blk 109 0 .empty) ++ times 64 more))).precincts 6
        build { s with cod := { s.cod with layers := 2 }, extra := [(Code.RGN, ba [0, 0, 255])] },
      strict := .limit .tier2 .passesPerCodeBlock, dflt := .image 512 512 1 },
    { name := "passes: 4096 blocks of 109 passes",
      data := build (((deep (plain 256 256 1 0 (times 4096 (blk 109 0 .empty)))).precincts 2)),
      strict := .limit .tier2 .codingPasses, dflt := .image 256 256 1 },
    -- Task 9.17 (docs/adversarial.md, A7): seven guard bits take the 9/7 coefficients of the one
    -- coded block past 32 bits. Every sample then went through arbitrary-precision lifting, which
    -- took longer than `timeBoundMs`.
    { name := "passes: 9/7 coefficients above 32 bits, 4096x2048",
      data :=
        let s := plain 4096 2048 1 6 (blk 1 0 (zeros 6) ++ zeros 6)
        build { s.style ({ · with transform := .irreversible97 }) with
          qcd := { guardBits := 7, quant := .expounded (Array.replicate 19 { exponent := 8, mantissa := 0 }) } },
      strict := .limit .marker .imageArea, dflt := .image 4096 2048 1 },
    -- Task 9.18 (docs/adversarial.md, A7): `RGN` shift 255 and a first bit in plane 250, far above
    -- `Mb = 14`. H.1 discards that bit. When it was kept, the 2048 x 2048 x 3 image went through
    -- big-integer lifting, ICT and rounding for more than 30 s.
    { name := "passes: background bit in plane 250 under RGN shift 255, 2048x2048x3",
      data := roiPlane 2048 6 18, ms := some 6000,
      strict := .limit .marker .imageArea, dflt := .image 2048 2048 3 },
    -- Task 9.19 (docs/adversarial.md, A7): 37 bit-planes send the 5/3 coefficients to the wide path.
    -- Lifting in arbitrary precision took longer than the bound given here.
    -- The bound leaves room for slow CI machines: 1.5 to 2.1 s on the development machine, 4.4 s on
    -- GitHub's macOS runners. The old code took 6.4 to 7.6 s on the development machine.
    { name := "passes: 5/3 coefficients of 37 bits, 4096x4096",
      data :=
        let s := plain 4096 4096 1 6 (blk 1 0 (zeros 4) ++ zeros 6)
        build { s with qcd := { guardBits := 7, quant := .none (Array.replicate 19 31) } },
      strict := .limit .marker .imageArea, dflt := .image 4096 4096 1, ms := some 6000 } ]

/-- Class 6: truncated tile-parts and `Psot`/`TNsot` lies. -/
def tilePartCases : List Case :=
  let g := baseStream 1
  let d := (g.parts.headD default).data
  let true' := 14 + d.size
  let psot (n : Nat) := build (g.part ({ · with psot := some n }))
  [ { name := "Psot: 2^32-1", data := psot 0xFFFFFFFF,
      strict := .truncated .marker "extends past the end" },
    { name := "Psot: 3 bytes past the end", data := psot (true' + 3),
      strict := .truncated .marker "extends past the end" },
    { name := "Psot: swallows EOC", data := psot (true' + 2),
      strict := .truncated .marker "without EOC" },
    { name := "Psot: 4 bytes short", data := psot (true' - 4),
      strict := .malformed .marker "expected SOT or EOC" },
    { name := "Psot: 13", data := psot 13, strict := .malformed .marker "Psot = 13" },
    { name := "Psot: 12", data := psot 12, strict := .malformed .marker "Psot = 12" },
    { name := "Psot: 1", data := psot 1, strict := .malformed .marker "Psot = 1" },
    { name := "Psot: 0 without EOC",
      data := build { g.part ({ · with psot := some 0 }) with eoc := false },
      strict := .truncated .marker "does not end with EOC" },
    { name := "Psot: 0 with EOC", data := psot 0, strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "tile-part: data cut in half, Psot adjusted",
      data := build (g.data (d.extract 0 (d.size / 2))), strict := .truncated .tier2 "packet header" },
    { name := "tile-part: SOD missing",
      data := mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, g.qcdSeg] ++
        Encode.Marker.segment Code.SOT (Encode.TilePart.serializeSOT ⟨0, 0, 0, 1⟩) ++ marker Code.EOC,
      strict := .truncated .marker "no SOD" },
    { name := "tile-part: Lsot = 11",
      data := mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, g.qcdSeg] ++
        Encode.Marker.segment Code.SOT (zeros 9) ++ marker Code.SOD ++ marker Code.EOC,
      strict := .malformed .marker "Lsot = 11" },
    { name := "tile-part: TPsot starts at 1",
      data := build (g.part ({ · with tpsot := 1, tnsot := 2 })),
      strict := .malformed .marker "TPsot order" },
    { name := "tile-part: TPsot > TNsot",
      data := build (g.part ({ · with tpsot := 5, tnsot := 1 })),
      strict := .malformed .marker "TPsot = 5" },
    { name := "tile-part: TNsot = 3, one present", data := build (g.part ({ · with tnsot := 3 })),
      strict := .malformed .marker "TNsot = 3" },
    { name := "tile-part: repeated TPsot 0",
      data := build { g with parts := g.parts ++ g.parts },
      strict := .malformed .marker "TPsot order" },
    { name := "tile-part: COD in the second tile-part",
      data := build { g with parts := [{ tnsot := 2, data := d },
        { tpsot := 1, tnsot := 2, segs := [g.codSeg] }] },
      strict := .malformed .marker "other than the first" },
    { name := "tile-part: tile COD with more levels than QCD steps",
      data := build (g.part ({ · with segs := [(g.style ({ · with levels := 6 })).codSeg] })),
      strict := .malformed .marker "sub-bands" } ]

/-- A `POC` segment for one component. -/
def poc (es : List PocEntry) : ByteArray := Encode.Marker.serializePOC 1 ⟨es.toArray⟩

/-- `nc` components without samples in a 1 × 1 image (`XRsiz` = 255, image and tile at column 1). -/
def hollow (nc : Nat) : Stream :=
  let s := plain 2 1 nc 0 .empty
  let comps := s.siz.components.map ({ · with dx := 255 })
  { s with siz := { s.siz with xosiz := 1, components := comps } }

/-- `n` tiles of one column with `nc` components, one packet of one zero byte per component and
resolution, and a main-header `POC`. -/
def columns (n nc nl : Nat) (es : Array PocEntry) : ByteArray :=
  let s := (plain n 1 nc nl .empty).tiles 1 1
  build { s.add Code.POC (Encode.Marker.serializePOC nc ⟨es⟩) with
    parts := (List.range n).map fun t => { isot := t, data := zeros (nc * (nl + 1)) } }

/-- As `columns` for one resolution, with `nl` layers and other marker segments in the tile-parts. -/
def layered (n nc nl : Nat) (es : Array PocEntry) (segs : List Seg := []) (bytes : Nat := nc) :
    ByteArray :=
  let s := (plain n 1 nc 0 .empty).tiles 1 1
  build { s.add Code.POC (Encode.Marker.serializePOC nc ⟨es⟩) with
    cod := { s.cod with layers := nl.toUInt16 }
    parts := (List.range n).map fun t => { isot := t, segs, data := zeros bytes } }

/-- `POC` lists of a main header that applies to many tiles (docs/adversarial.md, "Tiles × `POC`
entries", task 9.21). Before that task each took longer than its time bound. -/
def pocTileCases : List Case :=
  let e : PocEntry := { resStart := 0, compStart := 0, layerEnd := 1, resEnd := 1,
                        compEndRaw := 1, order := .lrcp }
  let order (j : Nat) : Progression := #[.lrcp, .rlcp, .rpcl, .pcrl, .cprl].getD (j % 5) .lrcp
  let cod2 : Seg := (Code.COD, Encode.Marker.serializeCOD { (plain 1 1 64 0 .empty).cod with layers := 2 })
  let limited (k : LimitKind) : Expect := .limit .marker k
  [ { name := "POC: 4096 repeats, 16000 tiles",
      data := layered 16000 1 1 (Array.replicate 4096 e),
      strict := limited .pocEntries, dflt := .image 16000 1 1, ms := some 1500 },
    { name := "POC: 720 repeats in RPCL, 64 components, 1000 tiles",
      data := layered 1000 64 1 (Array.replicate 720 { e with compEndRaw := 64, order := .rpcl }),
      strict := limited .components, dflt := .image 1000 1 64, ms := some 700 },
    { name := "POC: two halves, then 900 overlapping volumes, 1000 tiles",
      data := layered 1000 64 1 (#[{ e with compEndRaw := 32, order := .rpcl },
          { e with compStart := 32, compEndRaw := 64, order := .rpcl }] ++
        (Array.range 900).map fun j => { e with
          compStart := (j % 32).toUInt16, compEndRaw := (64 - j / 32).toUInt16, order := order j }),
      strict := limited .components, dflt := .image 1000 1 64, ms := some 500 },
    { name := "POC: 365 volumes of one more layer each, 200 tiles",
      data := layered 200 1 365 ((Array.range 365).map fun j =>
        { e with layerEnd := (j + 1).toUInt16, order := order j }) (bytes := 365),
      strict := limited .layers, dflt := .image 200 1 1, ms := some 600 },
    { name := "POC: 4096 volumes, 1000 tiles with their own COD",
      data := layered 1000 64 1 (Array.replicate 700 { e with compEndRaw := 64, order := .rpcl } ++
        (Array.range 3396).map fun j => { e with
          resStart := 1, resEnd := 2, compStart := (j % 64).toUInt16, compEndRaw := 64 })
        (segs := [cod2]),
      strict := limited .components, dflt := .image 1000 1 64, ms := some 1200 } ]

/-- Class 7: progression-order-change loops. -/
def pocCases : List Case :=
  let g := baseStream 1
  let all : PocEntry := { resStart := 0, compStart := 0, layerEnd := 1, resEnd := 3,
                          compEndRaw := 1, order := .lrcp }
  let withPoc (es : List PocEntry) := build (g.add Code.POC (poc es))
  let wide (n : Nat) (o : Progression := .lrcp) := Encode.Marker.serializePOC 16384
    ⟨Array.replicate n { all with resEnd := 1, compEndRaw := 0, order := o }⟩
  [ { name := "POC: resolution end = start", data := withPoc [{ all with resEnd := 0 }],
      strict := .malformed .marker "POC resolutions" },
    { name := "POC: resolution end 255", data := withPoc [{ all with resEnd := 255 }],
      strict := .malformed .marker "POC resolutions" },
    { name := "POC: layer end 0", data := withPoc [{ all with layerEnd := 0 }],
      strict := .malformed .marker "POC layer end 0" },
    { name := "POC: component start past the end",
      data := withPoc [{ all with compStart := 5, compEndRaw := 2 }],
      strict := .malformed .marker "POC components" },
    { name := "POC: component start = Csiz",
      data := withPoc [{ all with compStart := 1, compEndRaw := 0 }],
      strict := .malformed .marker "CSpoc" },
    { name := "POC: ends far past the stream's",
      data := withPoc [{ all with layerEnd := 65535, resEnd := 33, compEndRaw := 0 }],
      strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "POC: progression order 5",
      data := build (g.add Code.POC (ba [0, 0, 0, 1, 3, 1, 5])),
      strict := .malformed .marker "progression order 5" },
    { name := "POC: body of 8 bytes", data := build (g.add Code.POC (zeros 8)),
      strict := .malformed .marker "POC body" },
    { name := "POC: empty body", data := build (g.add Code.POC .empty),
      strict := .malformed .marker "POC body" },
    { name := "POC: the same volume 32 times", data := withPoc (List.replicate 32 all),
      strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "POC: the same volume 4096 times", data := withPoc (List.replicate 4096 all),
      strict := .limit .marker .pocEntries, dflt := .limit .tier2 .packets },
    { name := "POC: 4097 entries", data := withPoc (List.replicate 4097 all),
      strict := .limit .marker .pocEntries },
    { name := "POC: 4097 entries over two segments",
      data := build ((g.add Code.POC (poc (List.replicate 4096 all))).add Code.POC (poc [all])),
      strict := .limit .marker .pocEntries },
    -- Finding A1 (docs/adversarial.md, fixed by task 9.8): each of the next seven streams took
    -- longer than `timeBoundMs` when the packet path scanned all components per volume or layer.
    { name := "POC: 32 volumes over 16384 components",
      data := build ((plain 1 1 16384 0 (zeros 16384)).add Code.POC (wide 32)),
      strict := .limit .marker .components, dflt := .image 1 1 16384 },
    { name := "POC: 4096 volumes over 16384 components",
      data := build ((plain 1 1 16384 0 (zeros 16384)).add Code.POC (wide 4096)),
      strict := .limit .marker .components, dflt := .limit .tier2 .packets },
    { name := "POC: 4096 volumes over 16384 empty components",
      data := build ((hollow 16384).add Code.POC (wide 4096)),
      strict := .limit .marker .components, dflt := .unsupported .color "no samples" },
    { name := "POC: 4096 position-driven volumes over 16384 empty components",
      data := build ((hollow 16384).add Code.POC (wide 4096 .rpcl)),
      strict := .limit .marker .components, dflt := .unsupported .color "no samples" },
    { name := "POC: none, 65535 layers over 16384 empty components",
      data := build { hollow 16384 with cod := { (hollow 16384).cod with layers := 65535 } },
      strict := .limit .marker .components, dflt := .unsupported .color "no samples" },
    { name := "POC: 2048 volumes sent, 2048 repeated, 2400 tiles",
      data := columns 2400 1 1 (Array.replicate 2048 { all with resEnd := 1 } ++
        Array.replicate 2048 { all with resStart := 1, resEnd := 2 }),
      strict := .limit .marker .pocEntries, dflt := .image 2400 1 1 },
    { name := "POC: 570 repeated position-driven volumes, 100 components, 250 tiles",
      data := columns 250 100 0 (Array.replicate 570
        { all with resEnd := 1, compEndRaw := 100, order := .rpcl }),
      strict := .limit .marker .components, dflt := .image 250 1 100 },
    { name := "POC: never reaches the last resolution", data := withPoc [{ all with resEnd := 2 }],
      strict := .image 16 16 1 } ]

/-- Class 8: image, tile and sample-size overflow in `SIZ`. -/
def sizCases : List Case :=
  let g := baseStream 1
  let siz (f : SIZ → SIZ) := build { g with siz := f g.siz }
  let raw (b : ByteArray) := mainOf b [g.codSeg, g.qcdSeg] ++ g.tail
  let good := Encode.Marker.serializeSIZ g.siz
  let far : UInt32 := 0xFFFFFFEF
  [ { name := "SIZ: zero size", data := siz ({ · with xsiz := 0, ysiz := 0 }),
      strict := .malformed .marker "image offset" },
    { name := "SIZ: offset = size", data := siz ({ · with xosiz := 16 }),
      strict := .malformed .marker "image offset" },
    { name := "SIZ: tile width 0", data := siz ({ · with xtsiz := 0 }),
      strict := .malformed .marker "tile size 0" },
    { name := "SIZ: tile height 0", data := siz ({ · with ytsiz := 0 }),
      strict := .malformed .marker "tile size 0" },
    { name := "SIZ: tile offset past the image offset", data := siz ({ · with xtosiz := 1 }),
      strict := .malformed .marker "tile offset" },
    { name := "SIZ: 65536x65536 (area 2^32)", data := build (plain 65536 65536 1 0 (zeros 1)),
      strict := .limit .marker .imageSide, dflt := .limit .marker .imageArea },
    { name := "SIZ: five 8192x8192 components",
      data := build (plain 8192 8192 5 0 (zeros 5)),
      strict := .limit .marker .components, dflt := .limit .decode .workSamples },
    { name := "SIZ: 4096x4096 image from one byte", data := build (plain 4096 4096 1 0 (zeros 1)),
      strict := .limit .marker .imageArea, dflt := .image 4096 4096 1 },
    { name := "SIZ: tile size 2^32-1", data := siz ({ · with xtsiz := 0xFFFFFFFF, ytsiz := 0xFFFFFFFF }),
      strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "SIZ: coordinates next to 2^32",
      data := build { plain 16 16 1 0 (zeros 1) with
        siz := { (plain 16 16 1 0 .empty).siz with
          xsiz := 0xFFFFFFFF, ysiz := 0xFFFFFFFF, xosiz := far, yosiz := far,
          xtosiz := far, ytosiz := far, xtsiz := 0xFFFFFFFF, ytsiz := 0xFFFFFFFF } },
      strict := .image 16 16 1 },
    { name := "SIZ: no component", data := siz ({ · with components := #[] }),
      strict := .malformed .marker "Csiz = 0" },
    { name := "SIZ: Csiz 16385",
      data := raw (good.extract 0 34 ++ ba [0x40, 0x01] ++ good.extract 36 39),
      strict := .malformed .marker "Csiz = 16385" },
    { name := "SIZ: Csiz larger than the segment",
      data := raw (good.extract 0 34 ++ ba [0, 3] ++ good.extract 36 39),
      strict := .malformed .marker "Lsiz" },
    { name := "SIZ: 4096 components", data := build (plain 16 16 4096 0 (zeros 4096)),
      strict := .limit .marker .components, dflt := .image 16 16 4096 },
    { name := "SIZ: depth 39",
      data := siz ({ · with components := #[{ signed := false, depth := 39, dx := 1, dy := 1 }] }),
      strict := .malformed .marker "bit depth 39" },
    { name := "SIZ: depth 128, signed",
      data := siz ({ · with components := #[{ signed := true, depth := 128, dx := 1, dy := 1 }] }),
      strict := .malformed .marker "bit depth 128" },
    { name := "SIZ: twice", data := build (g.add Code.SIZ good),
      strict := .malformed .marker "not allowed in the main header" } ]

/-- Class 9: zero, huge and inconsistent sub-sampling. -/
def subsamplingCases : List Case :=
  let c := baseStream 3
  let comp (dx dy : UInt8) : Component := { signed := false, depth := 8, dx, dy }
  let withComps (s : Stream) (cs : Array Component) : Stream := { s with siz := { s.siz with components := cs } }
  let ycc (w h xo yo : UInt32) (n : Nat) : ByteArray :=
    let s := withComps (plain 16 16 3 0 (zeros n)) #[comp 1 1, comp 2 2, comp 2 2]
    build { s with siz := { s.siz with xsiz := w, ysiz := h, xosiz := xo, yosiz := yo,
                                       xtsiz := w, ytsiz := h } }
  let sycc (w h : Nat) (cs : ByteArray) := jp2WithColour w h 3 7 (box "colr" ([1, 0, 0] ++ be 4 18)) cs
  [ { name := "sub-sampling: XRsiz = 0", data := build (withComps c #[comp 0 1, comp 1 1, comp 1 1]),
      strict := .malformed .marker "XRsiz = 0" },
    { name := "sub-sampling: YRsiz = 0", data := build (withComps c #[comp 1 1, comp 1 1, comp 1 0]),
      strict := .malformed .marker "YRsiz = 0" },
    { name := "sub-sampling: MCT over unequal grids",
      data := build (withComps c #[comp 1 1, comp 2 2, comp 2 2]),
      strict := .malformed .marker "different sub-sampling" },
    { name := "sub-sampling: 255 on every component",
      data := build (withComps (plain 16 16 1 0 (zeros 1)) #[comp 255 255]), strict := .image 16 16 1 },
    { name := "sub-sampling: 1 and 255 mixed, position progression",
      data := build { withComps (plain 300 300 3 2 (zeros 9)) #[comp 1 1, comp 255 3, comp 7 255] with
        cod := { (plain 1 1 1 2 .empty).cod with progression := .pcrl } },
      strict := .image 300 300 3 },
    { name := "sub-sampling: a component without samples",
      data := build (let s := withComps (plain 17 17 1 0 (zeros 1)) #[comp 255 255]
        { s with siz := { s.siz with xosiz := 1, yosiz := 1 } }),
      strict := .unsupported .color "no samples" },
    { name := "sub-sampling: sYCC 4:2:0, odd size", data := sycc 15 13 (ycc 15 13 0 0 3),
      strict := .image 15 13 3 },
    { name := "sub-sampling: sYCC 4:2:0, odd offset", data := sycc 15 13 (ycc 16 14 1 1 3),
      strict := .image 15 13 3 },
    { name := "sub-sampling: sYCC 4:2:0, one luma column", data := sycc 1 1 (ycc 1 1 0 0 3),
      strict := .image 1 1 3 } ]

/-- A `colr` box with an enumerated colour space (16 sRGB, 17 grey, 18 sYCC). -/
def colr (n : Nat) : List UInt8 := box "colr" ([1, 0, 0] ++ be 4 n)

/-- Class 10: component counts and formats that disagree between `SIZ` and the JP2 header. -/
def mismatchCases : List Case :=
  let g := baseBytes 1
  let c := baseBytes 3
  [ { name := "JP2: ihdr NC = 1, Csiz = 3", data := jp2WithColour 16 16 1 7 (colr 16) c,
      strict := .image 16 16 3, ref := c },
    { name := "JP2: ihdr NC = 4, Csiz = 1", data := jp2WithColour 16 16 4 7 (colr 17) g,
      strict := .image 16 16 1, ref := g },
    { name := "JP2: ihdr NC = 0", data := jp2WithColour 16 16 0 7 (colr 17) g,
      strict := .malformed .box "zero height, width or NC" },
    { name := "JP2: ihdr NC = 16385", data := jp2WithColour 16 16 16385 7 (colr 17) g,
      strict := .limit .box .components },
    { name := "JP2: ihdr size 2^32-1", data := jp2WithColour 0xFFFFFFFF 0xFFFFFFFF 1 7 (colr 17) g,
      strict := .image 16 16 1, ref := g },
    { name := "JP2: ihdr depth 128", data := jp2WithColour 16 16 1 127 (colr 17) g,
      strict := .malformed .box "depth > 38" },
    { name := "JP2: bpcc with 2 entries for NC = 3",
      data := jp2WithColour 16 16 3 255 (box "bpcc" [7, 7] ++ colr 16) c,
      strict := .malformed .box "bpcc of 2 entries" },
    { name := "JP2: sRGB with one component", data := jp2WithColour 16 16 1 7 (colr 16) g,
      strict := .image 16 16 1 },
    { name := "JP2: sYCC with one component", data := jp2WithColour 16 16 1 7 (colr 18) g,
      strict := .image 16 16 1 },
    { name := "JP2: ICC profile of 4 bytes",
      data := jp2WithColour 16 16 1 7 (box "colr" [2, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF]) g,
      strict := .image 16 16 1, ref := g },
    { name := "JP2: colr of 2 bytes", data := jp2WithColour 16 16 1 7 (box "colr" [1, 0]) g,
      strict := .malformed .box "colr shorter" },
    { name := "JP2: colr without EnumCS", data := jp2WithColour 16 16 1 7 (box "colr" [1, 0, 0, 0]) g,
      strict := .malformed .box "without EnumCS" } ]

/-- Class 11: palette, component-mapping and channel-definition indices. -/
def paletteCases : List Case :=
  let g := baseBytes 1
  let c := baseBytes 3
  let pclr (ne npc : Nat) (entries : Nat) : List UInt8 :=
    box "pclr" (be 2 ne ++ [npc.toUInt8] ++ List.replicate npc 7 ++ List.replicate entries 9)
  let cmap (es : List (Nat × Nat × Nat)) : List UInt8 :=
    box "cmap" (es.flatMap fun (a, m, p) => be 2 a ++ [m.toUInt8, p.toUInt8])
  let grey (x : List UInt8) := jp2WithColour 16 16 1 7 (colr 16 ++ x) g
  let rgb (x : List UInt8) := jp2WithColour 16 16 3 7 (colr 16 ++ x) c
  let ok3 := cmap [(0, 1, 0), (0, 1, 1), (0, 1, 2)]
  -- `n` palette channels over a grey 1024 × 1024 image (task 9.10).
  let mapped (n : Nat) := jp2WithColour 1024 1024 1 7
    (colr 16 ++ pclr 2 3 6 ++ cmap (List.replicate n (0, 1, 0))) (build (plain 1024 1024 1 0 (zeros 1)))
  -- `n` palette channels over a grey `w × w` component with `XRsiz = YRsiz = 2` (task 9.15).
  let halved (w n cs : Nat) : ByteArray :=
    let s := plain (2 * w) (2 * w) 1 0 (zeros 1)
    let s := { s with siz := { s.siz with
      components := #[{ signed := false, depth := 8, dx := 2, dy := 2 }] } }
    jp2WithColour (2 * w) (2 * w) 1 7
      (colr cs ++ pclr 2 3 6 ++ cmap (List.replicate n (0, 1, 0))) (build s)
  -- `n` palette channels of a two-entry column of `depth` bits over a grey 1024 × 1024 image.
  let deep (n depth : Nat) := jp2WithColour 1024 1024 1 7
    (colr 16 ++ box "pclr" (be 2 2 ++ [1, (depth - 1).toUInt8] ++ List.replicate (2 * ((depth + 7) / 8)) 0) ++
      cmap (List.replicate n (0, 1, 0))) (build (plain 1024 1024 1 0 (zeros 1)))
  [ { name := "palette: indices past the last entry", data := grey (pclr 2 3 6 ++ ok3),
      strict := .image 16 16 3 },
    { name := "palette: NE = 0", data := grey (pclr 0 3 0 ++ ok3), strict := .malformed .box "NE 0" },
    { name := "palette: NE = 1025", data := grey (pclr 1025 1 1025 ++ ok3),
      strict := .malformed .box "NE 1025" },
    { name := "palette: NE = 1024", data := grey (pclr 1024 3 3072 ++ ok3),
      strict := .limit .box .paletteEntries, dflt := .image 16 16 3 },
    { name := "palette: NPC = 0", data := grey (pclr 4 0 0 ++ ok3), strict := .malformed .box "NPC = 0" },
    { name := "palette: entries missing", data := grey (pclr 256 3 767 ++ ok3),
      strict := .truncated .box "pclr: entries" },
    { name := "palette: cmap without pclr", data := grey ok3,
      strict := .malformed .box "cmap without pclr" },
    { name := "palette: cmap component 65535", data := grey (pclr 2 3 6 ++ cmap [(65535, 1, 0)]),
      strict := .malformed .color "cmap: component 65535" },
    { name := "palette: cmap column = NPC", data := grey (pclr 2 3 6 ++ cmap [(0, 1, 3)]),
      strict := .malformed .color "palette column 3" },
    { name := "palette: cmap columns repaired", data := grey (pclr 2 3 6 ++ cmap (List.replicate 3 (0, 1, 9))),
      strict := .image 16 16 3 },
    { name := "palette: cmap MTYP 2", data := grey (pclr 2 3 6 ++ cmap [(0, 2, 0)]),
      strict := .malformed .color "MTYP 2" },
    { name := "palette: cmap of 5 bytes", data := grey (pclr 2 3 6 ++ box "cmap" (List.replicate 5 0)),
      strict := .malformed .box "cmap of 5 bytes" },
    { name := "palette: empty cmap", data := grey (pclr 2 3 6 ++ box "cmap" []),
      strict := .malformed .color "no entries" },
    { name := "palette: 16384 mapped channels of 1024x1024",
      data := mapped 16384,
      strict := .limit .color .components, dflt := .limitAt .color .workSamples (16384 <<< 20) },
    { name := "palette: 257 mapped channels of 1024x1024, one above the limit", data := mapped 257,
      strict := .limit .color .components, dflt := .limitAt .color .workSamples (257 <<< 20) },
    -- 2²² samples: exactly `maxWorkSamples` of the strict limits.
    { name := "palette: 4 mapped channels of 1024x1024, at the strict limit", data := mapped 4,
      strict := .image 1024 1024 3 },
    -- A5: the palette area is at the limit, the up-sampled cells are four times above it.
    { name := "palette: 256 mapped channels of 1024x1024, sub-sampled by 2", data := halved 1024 256 16,
      strict := .limit .marker .imageArea, dflt := .limitAt .color .workSamples (256 <<< 22) },
    { name := "palette: the same, declared sYCC", data := halved 1024 256 18,
      strict := .limit .marker .imageArea, dflt := .limitAt .color .workSamples (256 <<< 22) },
    { name := "palette: 65 mapped channels, sub-sampled by 2, one above the limit",
      data := halved 1024 65 16,
      strict := .limit .marker .imageArea, dflt := .limitAt .color .workSamples (65 <<< 22) },
    -- 2²² up-sampled cells and bytes: exactly both strict limits.
    { name := "palette: 4 mapped channels of 512x512, sub-sampled by 2, at the strict limit",
      data := halved 512 4 16, strict := .image 1024 1024 3 },
    { name := "palette: 256 mapped channels of 38 bits", data := deep 256 38,
      strict := .limit .color .components, dflt := .limitAt .color .decodedBytes (256 <<< 23) },
    { name := "palette: 4 mapped channels of 16 bits, twice the strict bytes", data := deep 4 16,
      strict := .limitAt .color .decodedBytes (4 <<< 21), dflt := .image 1024 1024 3 },
    { name := "cdef: N = 0", data := rgb (box "cdef" [0, 0]), strict := .malformed .box "N = 0" },
    { name := "cdef: N = 65535, one entry", data := rgb (box "cdef" ([0xFF, 0xFF] ++ be 6 1)),
      strict := .truncated .box "cdef" },
    { name := "cdef: channel 3 of 3", data := rgb (cdef [(0, 0, 1), (1, 0, 2), (3, 0, 3)]),
      strict := .malformed .color "channel 3" },
    { name := "cdef: association 4 of 3", data := rgb (cdef [(0, 0, 1), (1, 0, 2), (2, 0, 4)]),
      strict := .malformed .color "association 4" },
    { name := "cdef: a channel defined twice", data := rgb (cdef [(0, 0, 1), (0, 0, 2), (2, 0, 3)]),
      strict := .malformed .color "exactly once" },
    { name := "cdef: two channels for one colour", data := rgb (cdef [(0, 0, 1), (1, 0, 1), (2, 0, 3)]),
      strict := .malformed .color "several channels" },
    { name := "cdef: a colour without a channel", data := rgb (cdef [(0, 0, 1), (1, 0, 2), (2, 1, 0)]),
      strict := .malformed .color "no channel" } ]

/-- Class 12: JP2 box lengths, order, count and nesting. -/
def boxCases : List Case :=
  let g := baseBytes 1
  let sig := box "jP  " [0x0D, 0x0A, 0x87, 0x0A]
  let ftyp := box "ftyp" (be 4 0x6A703220 ++ be 4 0 ++ be 4 0x6A703220)
  let ihdr := box "ihdr" (be 4 16 ++ be 4 16 ++ be 2 1 ++ [7, 7, 0, 0])
  let jp2h := box "jp2h" (ihdr ++ colr 17)
  let jp2c := box "jp2c" g.data.toList
  let file (l : List UInt8) : ByteArray := ba (sig ++ ftyp ++ l)
  let named (len : Nat) (t : String) : List UInt8 := be 4 len ++ t.toList.map (·.toNat.toUInt8)
  let free := box "free" []
  let nest (n : Nat) : List UInt8 := n.fold (fun _ _ b => box "jp2h" b) []
  [ { name := "boxes: LBox = 7", data := file (named 7 "free" ++ jp2h ++ jp2c),
      strict := .malformed .box "LBox 7" },
    { name := "boxes: LBox = 2^32-1", data := file (named 0xFFFFFFFF "free" ++ jp2h ++ jp2c),
      strict := .truncated .box "box 'free' body" },
    { name := "boxes: XLBox = 15", data := file (named 1 "free" ++ be 8 15 ++ jp2h ++ jp2c),
      strict := .malformed .box "XLBox 15" },
    { name := "boxes: XLBox = 2^64-1",
      data := file (named 1 "free" ++ be 8 0xFFFFFFFFFFFFFFFF ++ jp2h ++ jp2c),
      strict := .truncated .box "box 'free' body" },
    { name := "boxes: ihdr longer than jp2h",
      data := file (box "jp2h" (named 200 "ihdr" ++ ihdr.drop 8) ++ jp2c),
      strict := .truncated .box "ihdr" },
    { name := "boxes: ihdr of 13 bytes",
      data := file (box "jp2h" (box "ihdr" (List.replicate 13 1)) ++ jp2c),
      strict := .malformed .box "ihdr of 13 bytes" },
    { name := "boxes: jp2h without ihdr", data := file (box "jp2h" (colr 17) ++ jp2c),
      strict := .malformed .box "without ihdr" },
    { name := "boxes: jp2c before jp2h", data := file (jp2c ++ jp2h),
      strict := .malformed .box "jp2c before jp2h" },
    { name := "boxes: no jp2c", data := file jp2h, strict := .malformed .box "no jp2c" },
    { name := "boxes: jp2h with LBox = 0 swallows jp2c",
      data := file (named 0 "jp2h" ++ ihdr ++ colr 17 ++ jp2c), strict := .malformed .box "no jp2c" },
    { name := "boxes: jp2c with LBox = 0", data := file (jp2h ++ named 0 "jp2c" ++ g.data.toList),
      strict := .image 16 16 1, ref := g },
    { name := "boxes: jp2c cuts the codestream",
      data := file (jp2h ++ box "jp2c" (g.data.toList.take (g.size - 2))),
      strict := .truncated .marker "without EOC" },
    { name := "boxes: jp2c of 0 bytes", data := file (jp2h ++ box "jp2c" []),
      strict := .truncated .marker "u16" },
    { name := "boxes: 100 free boxes", data := file ((List.replicate 100 free).flatten ++ jp2h ++ jp2c),
      strict := .limit .box .boxes, dflt := .image 16 16 1, ref := g },
    { name := "boxes: 5000 boxes inside jp2h",
      data := file (box "jp2h" (ihdr ++ (List.replicate 5000 free).flatten) ++ jp2c),
      strict := .limit .box .boxes },
    { name := "boxes: 1000 nested jp2h", data := file (box "jp2h" (ihdr ++ nest 1000) ++ jp2c),
      strict := .image 16 16 1, ref := g },
    { name := "boxes: ftyp missing", data := ba (sig ++ jp2h ++ jp2c),
      strict := .malformed .box "ftyp must be" },
    { name := "boxes: ftyp of 9 bytes", data := ba (sig ++ box "ftyp" (List.replicate 9 0) ++ jp2h ++ jp2c),
      strict := .malformed .box "ftyp of 9" } ]

/-- Class 13: packed packet headers. The base is a 2-level image of 3 empty packets, whose
headers are three zero bytes. -/
def packedCases : List Case :=
  let s := plain 16 16 1 2 .empty
  let ppm (z : UInt8) (n : Nat) (d : ByteArray) : Seg := (Code.PPM, ba (z :: be 4 n) ++ d)
  let ppt (z : UInt8) (d : ByteArray) : Seg := (Code.PPT, ba [z] ++ d)
  let main (l : List Seg) := build { s with extra := l }
  let tile (l : List Seg) := build (s.part ({ · with segs := l }))
  [ { name := "PPM: control", data := main [ppm 0 3 (zeros 3)], strict := .image 16 16 1 },
    { name := "PPT: control", data := tile [ppt 0 (zeros 3)], strict := .image 16 16 1 },
    { name := "PPM: Nppm = 2^32-1", data := main [ppm 0 0xFFFFFFFF (zeros 3)],
      strict := .malformed .marker "exceeds the PPM data" },
    { name := "PPM: Nppm cut", data := main [(Code.PPM, ba [0, 0, 0])],
      strict := .malformed .marker "truncated Nppm" },
    { name := "PPM: no data", data := main [(Code.PPM, ba [0])], strict := .malformed .marker "PPM without data" },
    { name := "PPM: repeated Zppm", data := main [ppm 0 3 (zeros 3), ppm 0 3 (zeros 3)],
      strict := .malformed .marker "duplicate Zppm" },
    { name := "PPM: two chunks for one tile-part", data := main [ppm 0 3 (zeros 3), ppm 1 3 (zeros 3)],
      strict := .malformed .tier2 "2 Nppm/Ippm chunks for 1 tile-parts" },
    { name := "PPM: 5000 empty chunks", data := main [(Code.PPM, ba [0] ++ zeros 20000)],
      strict := .limit .marker .tileParts, dflt := .malformed .tier2 "5000 Nppm/Ippm chunks" },
    { name := "PPM: headers cut", data := main [ppm 0 2 (zeros 2)], strict := .truncated .tier2 "packet header" },
    { name := "PPM: headers left over", data := main [ppm 0 4 (zeros 4)],
      strict := .malformed .tier2 "left over" },
    { name := "PPM and PPT together",
      data := build { s.part ({ · with segs := [ppt 0 (zeros 3)] }) with extra := [ppm 0 3 (zeros 3)] },
      strict := .malformed .marker "main header has PPM" },
    { name := "PPT: no data", data := tile [ppt 0 .empty], strict := .malformed .marker "PPT without data" },
    { name := "PPT: repeated Zppt", data := tile [ppt 7 (zeros 1), ppt 7 (zeros 2)],
      strict := .malformed .marker "duplicate Zppt" },
    { name := "PPT: headers cut", data := tile [ppt 0 (zeros 2)], strict := .truncated .tier2 "packet header" },
    { name := "PPT: headers left over", data := tile [ppt 0 (zeros 9)],
      strict := .malformed .tier2 "left over" },
    { name := "PPT: in the main header", data := main [ppt 0 (zeros 3)],
      strict := .malformed .marker "not allowed in the main header" } ]

/-- Class 14: lies in the pointer segments `TLM` and `PLT` and in segment lengths. -/
def pointerCases : List Case :=
  let g := baseStream 1
  let b := baseBytes 1
  let tlm (st : UInt8) (sp : Bool) (es : List TlmEntry) : ByteArray :=
    Encode.TilePart.serializeTLM { ztlm := 0, st, sp, entries := es.toArray }
  let plt (d : List UInt8) := build (g.part ({ · with segs := [(Code.PLT, ba d)] }))
  let head := mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, g.qcdSeg]
  [ { name := "TLM: tile 65535, length 2^32-1",
      data := build (g.add Code.TLM (tlm 2 true [⟨some 65535, 0xFFFFFFFF⟩])),
      strict := .image 16 16 1, ref := b },
    { name := "TLM: length 0 for every tile-part",
      data := build (g.add Code.TLM (tlm 0 false (List.replicate 100 ⟨none, 0⟩))),
      strict := .image 16 16 1, ref := b },
    { name := "TLM: ST = 3", data := build (g.add Code.TLM (ba [0, 0x30, 0, 0])),
      strict := .malformed .marker "ST = 3" },
    { name := "TLM: reserved bits", data := build (g.add Code.TLM (ba [0, 0x8F, 0, 0])),
      strict := .malformed .marker "reserved bits" },
    { name := "TLM: a partial entry", data := build (g.add Code.TLM (ba [0, 0x40, 0, 0, 0])),
      strict := .malformed .marker "TLM body" },
    { name := "TLM: repeated Ztlm",
      data := build ((g.add Code.TLM (tlm 0 false [⟨none, 1⟩])).add Code.TLM (tlm 0 false [⟨none, 1⟩])),
      strict := .malformed .marker "duplicate Ztlm" },
    { name := "PLT: lengths of 2^32-1",
      data := plt (0 :: (List.replicate 3 (Encode.TilePart.encodeVarint 0xFFFFFFFF)).flatten),
      strict := .image 16 16 1, ref := b },
    { name := "PLT: length 2^32", data := plt (0 :: Encode.TilePart.encodeVarint 0x100000000),
      strict := .malformed .marker "PLT packet length" },
    { name := "PLT: unfinished length", data := plt [0, 0x81], strict := .malformed .marker "inside a packet length" },
    { name := "PLT: more lengths than packets", data := plt (0 :: List.replicate 60000 1),
      strict := .image 16 16 1, ref := b },
    { name := "CRG: shorter than Csiz pairs", data := build (g.add Code.CRG (zeros 2)),
      strict := .malformed .marker "CRG body" },
    { name := "segment: length 0", data := head ++ marker Code.COM ++ ba [0, 0] ++ g.tail,
      strict := .malformed .marker "segment length 0" },
    { name := "segment: length 1", data := head ++ marker Code.COM ++ ba [0, 1] ++ g.tail,
      strict := .malformed .marker "segment length 1" },
    { name := "segment: length 65535 past the end", data := head ++ marker Code.COM ++ ba [0xFF, 0xFF] ++ g.tail,
      strict := .truncated .marker "take 65533" },
    { name := "segment: COM without Rcom", data := build (g.add Code.COM .empty),
      strict := .truncated .marker "u16" },
    { name := "segment: Part 2 MCT, MCC and MCO", strict := .image 16 16 1, ref := b,
      data := build (((g.add 0xFF74 (ba [0xFF, 0xFF])).add 0xFF75 (zeros 9)).add 0xFF77 (ba [200])) } ]

/-- 40000 pointer segments of 6 bytes (240 KB) whose indices repeat 255, 254, …, 0. The error names the
smallest one. An insertion sort of all segments before the search for a repeated index takes about 2 s
of CPU time, and counting the indices a few milliseconds (task 9.20). `Limits.strict` admits 4096
markers and does not get that far (task 9.23). -/
def repeatedPointerCases : List Case :=
  let g := plain 16 16 1 2 (zeros 3)
  let run (c : UInt16) : ByteArray :=
    (times 157 (segBytes ((List.range 256).map fun i => (c, ba [(255 - i).toUInt8, 0])))).extract 0 240000
  let inMain (c : UInt16) : ByteArray :=
    mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, g.qcdSeg] ++ run c ++ g.tail
  let inTile (c : UInt16) : ByteArray :=
    let segs := run c
    let sot : SOT := { isot := 0, psot := (14 + segs.size + 3).toUInt32, tpsot := 0, tnsot := 1 }
    mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, g.qcdSeg] ++
      Encode.Marker.segment Code.SOT (Encode.TilePart.serializeSOT sot) ++ segs ++
      marker Code.SOD ++ zeros 3 ++ marker Code.EOC
  let case (name what : String) (d : ByteArray) : Case :=
    { name := s!"{name}: 40000 segments, repeated indices", data := d,
      strict := .limitAt .marker .markerSegments 4097,
      dflt := .malformed .marker s!"duplicate {what} = 0", ms := some 1000 }
  [ case "TLM" "Ztlm" (inMain Code.TLM), case "PPM" "Zppm" (inMain Code.PPM),
    case "PPT" "Zppt" (inTile Code.PPT), case "PLT" "Zplt" (inTile Code.PLT) ]

/-- Class 15: excess decomposition levels, layers and quantisation mismatches. -/
def levelCases : List Case :=
  let g := baseStream 1
  let layers (s : Stream) (n : UInt16) : Stream := { s with cod := { s.cod with layers := n } }
  [ { name := "levels: 33", data := build (plain 16 16 1 33 (zeros 34)),
      strict := .malformed .marker "decomposition levels 33" },
    { name := "levels: 255", data := build (g.style ({ · with levels := 255 })),
      strict := .malformed .marker "decomposition levels 255" },
    { name := "levels: 32 on 16x16", data := build (plain 16 16 1 32 (zeros 33)),
      strict := .limit .marker .decompLevels, dflt := .image 16 16 1 },
    { name := "levels: 32 on 1x1, 9/7",
      data := build ((plain 1 1 1 32 (zeros 33)).style ({ · with transform := .irreversible97 })),
      strict := .limit .marker .decompLevels, dflt := .image 1 1 1 },
    { name := "levels: more than the QCD step sizes", data := build (g.style ({ · with levels := 5 })),
      strict := .malformed .marker "sub-bands" },
    { name := "levels: derived exponent too small",
      data := build { plain 16 16 1 5 (zeros 6) with
        qcd := { guardBits := 2, quant := .derived { exponent := 3, mantissa := 0 } } },
      strict := .malformed .marker "derived exponent" },
    { name := "levels: QCD without step sizes",
      data := build { g with qcd := { guardBits := 2, quant := .none #[] } },
      strict := .malformed .marker "0 sub-band exponents" },
    { name := "levels: quantisation style 31",
      data := mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg, (Code.QCD, ba [0x5F, 0])] ++ g.tail,
      strict := .malformed .marker "quantisation style 31" },
    { name := "layers: 0", data := build (layers g 0), strict := .malformed .marker "0 layers" },
    { name := "layers: 65535, all empty", data := build (layers (plain 16 16 1 2 (zeros 196605)) 65535),
      strict := .limit .marker .layers, dflt := .image 16 16 1 },
    { name := "layers: 65535, data for one", data := build (layers g 65535),
      strict := .limit .marker .layers, dflt := .truncated .tier2 "packet header" },
    { name := "layers: 65535 x 1024 precincts",
      data := build (layers ((plain 512 512 1 0 (zeros 8)).precincts 4) 65535),
      strict := .limit .marker .layers, dflt := .limit .marker .packets },
    { name := "layers: 16 x 16384 precincts",
      data := build (layers ((plain 512 512 1 0 (zeros 8)).precincts 2) 16),
      strict := .limit .marker .packets, dflt := .truncated .tier2 "packet header" },
    { name := "header: no COD", data := mainOf (Encode.Marker.serializeSIZ g.siz) [g.qcdSeg] ++ g.tail,
      strict := .malformed .marker "without COD" },
    { name := "header: no QCD", data := mainOf (Encode.Marker.serializeSIZ g.siz) [g.codSeg] ++ g.tail,
      strict := .malformed .marker "without QCD" },
    { name := "header: two CODs", data := build { g with extra := [g.codSeg] },
      strict := .malformed .marker "second COD" } ]

/-- `nx × ny` tiles of one reference-grid point and `nc` components sub-sampled by 255, so that
every tile-component is empty and no packet exists. The main header has `nl` levels and step sizes
for 32; tile `t` is present, without data, with the header segments `segs t`, when `t < present`. -/
def emptyTiles (nx ny nc nl present : Nat) (segs : Nat → List Seg := fun _ => []) : Stream :=
  let s := plain nx ny nc 32 .empty
  { s.style ({ · with levels := nl.toUInt8 }) with
    siz := { s.siz with
      xosiz := 1, yosiz := 1, xsiz := (nx + 1).toUInt32, ysiz := (ny + 1).toUInt32,
      xtosiz := 1, ytosiz := 1, xtsiz := 1, ytsiz := 1,
      components := Array.replicate nc { signed := false, depth := 8, dx := 255, dy := 255 } }
    parts := (List.range present).map fun t => { isot := t, segs := segs t } }

/-- Class 15, finding A4 (`docs/adversarial.md`): tiles × components × resolutions, all empty.
A refusal must come before the tiles' parameters are merged: with the levels in the tile headers
the merged arrays alone took about 12 GB. -/
def resolutionCases : List Case :=
  let refused (name : String) (s : Stream) : Case :=
    { name := "resolutions: " ++ name, data := build s,
      strict := .limit .marker .components, dflt := .limit .marker .codeBlocks }
  let deep := (emptyTiles 1 1 1 32 0).codSeg
  let coc : Seg := (Code.COC, Encode.Marker.serializeCOC 16384
    { component := 16383, style := { (emptyTiles 1 1 1 1 0).cod.style with levels := 1 } })
  [ refused "256 tiles x 16384 components x 33" (emptyTiles 128 2 16384 32 256),
    refused "256 x 16384 x 33, one tile present" (emptyTiles 128 2 16384 32 1),
    refused "256 x 16384 x 33 by tile CODs" (emptyTiles 128 2 16384 0 256 fun _ => [deep]),
    refused "one above the limit, by one tile COC"
      (emptyTiles 128 2 16384 0 256 fun t => if t = 255 then [coc] else []),
    { name := "resolutions: 16 tiles x 100 components x 33", data := build (emptyTiles 16 1 100 32 16),
      strict := .limit .marker .components,
      -- past the header and the native decode; `decode` does not display a component without samples
      dflt := .unsupported .color "no samples inside the image area" } ]

/-- Class 16: region-of-interest shifts. -/
def roiCases : List Case :=
  let g := baseStream 1
  let rgn (c : UInt16) (s : UInt8) : ByteArray := Encode.Marker.serializeRGN 1 { component := c, shift := s }
  [ { name := "ROI: shift 0", data := build (g.add Code.RGN (rgn 0 0)), strict := .image 16 16 1, ref := baseBytes 1 },
    { name := "ROI: shift 37 on ordinary data", data := build (g.add Code.RGN (rgn 0 37)), strict := .image 16 16 1 },
    { name := "ROI: shift 255 on ordinary data", data := build (g.add Code.RGN (rgn 0 255)), strict := .image 16 16 1 },
    { name := "ROI: shift 255, nothing coded",
      data := build ((plain 16 16 1 2 (zeros 3)).add Code.RGN (rgn 0 255)), strict := .image 16 16 1 },
    { name := "ROI: shift 255, 255 zero bit-planes", strict := .image 16 16 1,
      data := build ((plain 16 16 1 0 (packet ([true, true] ++ rep 255 false ++ [true, false, false] ++
        rep 3 false))).add Code.RGN (rgn 0 255)) },
    { name := "ROI: component Csiz", data := build (g.add Code.RGN (rgn 1 7)),
      strict := .malformed .marker "component index 1" },
    { name := "ROI: style 1", data := build (g.add Code.RGN (ba [0, 1, 7])),
      strict := .unsupported .marker "ROI style 1" },
    { name := "ROI: twice for one component",
      data := build ((g.add Code.RGN (rgn 0 7)).add Code.RGN (rgn 0 7)),
      strict := .malformed .marker "second RGN" } ]

/-- Class 17: input that is not a JPEG 2000 file at all, or stops at once. -/
def shortCases : List Case :=
  let none' : Expect := .malformed .box "neither a JP2"
  [ { name := "input: empty", data := .empty, strict := none' },
    { name := "input: SOC only", data := marker Code.SOC, strict := none' },
    { name := "input: SOC and SIZ markers only", data := marker Code.SOC ++ marker Code.SIZ,
      strict := .truncated .marker "u16" },
    { name := "input: 12 zero bytes", data := zeros 12, strict := none' },
    { name := "input: larger than strict allows",
      data := baseBytes 1 ++ zeros (1 <<< 22), strict := .limit .box .inputBytes,
      dflt := .image 16 16 1, ref := baseBytes 1 } ]

/-- Every case, by class. -/
def classes : List (String × List Case) :=
  [ ("controls", controls), ("tile counts", tileCount), ("tiny tiles", tinyTileCases),
    ("precincts", precinctCases),
    ("code-block sizes", codeBlockCases), ("tag trees", tagTreeCases), ("passes", passCases),
    ("tile-parts", tilePartCases), ("POC", pocCases ++ pocTileCases), ("SIZ", sizCases),
    ("sub-sampling", subsamplingCases), ("component mismatch", mismatchCases),
    ("palette", paletteCases), ("boxes", boxCases), ("PPM/PPT", packedCases),
    ("pointers", pointerCases ++ repeatedPointerCases), ("levels and layers", levelCases ++ resolutionCases),
    ("ROI", roiCases),
    ("short input", shortCases) ]

/-! ## Truncation -/

/-- Offsets just after each marker segment of a codestream at `start` in `d` (main header, tile-part
headers, tile data), excluding the end of the stream. -/
def markerEnds (d : ByteArray) : List Nat :=
  match Header.parse {} d with
  | .error _ => []
  | .ok h =>
    let ends (ms : Array MarkerPos) := ms.toList.map fun m => m.pos + m.len
    let tiles := h.tiles.toList.flatMap fun t => t.tile.parts.toList.flatMap fun p =>
      ends p.markers ++ [p.data.offset + p.data.length]
    ends h.main.markers ++ tiles

/-- The two streams that are cut: a colour codestream with every optional segment kind in its
headers and two tile-parts, and a palette JP2 file. -/
def cutRaw : ByteArray :=
  let c := baseStream 3
  let d := (c.parts.headD default).data
  let sg (code : UInt16) (b : ByteArray) : Seg := (code, b)
  build { c with
    extra := [sg Code.COC (Encode.Marker.serializeCOC 3 { component := 1, style := c.cod.style }),
      sg Code.QCC (Encode.Marker.serializeQCC 3 { component := 1, params := c.qcd }),
      sg Code.RGN (Encode.Marker.serializeRGN 3 { component := 2, shift := 0 }),
      sg Code.POC (Encode.Marker.serializePOC 3 ⟨#[⟨0, 0, 1, 3, 3, .lrcp⟩]⟩),
      sg Code.TLM (Encode.TilePart.serializeTLM { ztlm := 0, st := 0, sp := true, entries := #[⟨none, 9⟩] }),
      sg Code.CRG (zeros 12), sg Code.COM (ba [0, 1, 65, 66])],
    parts := [{ tnsot := 2, segs := [sg Code.PLT (ba [0, 1, 2, 3])], data := d.extract 0 (d.size / 2) },
      { tpsot := 1, tnsot := 2, segs := [sg Code.COM (ba [0, 1, 67])],
        data := d.extract (d.size / 2) d.size }] }

/-- The JP2 file that is cut. -/
def cutJp2 : ByteArray :=
  jp2WithColour 16 16 1 7
    (colr 16 ++ box "pclr" (be 2 2 ++ [3, 7, 7, 7, 1, 2, 3, 4, 5, 6]) ++
      box "cmap" [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 2] ++ cdef [(0, 0, 1), (1, 0, 2), (2, 0, 3)])
    (baseBytes 1)

/-- The first cut that succeeds or whose error fails `ok`, over the cuts `ns` of `d`. -/
def badCut (L : Limits) (d : ByteArray) (ok : Error → Bool) (ns : List Nat) : Option (Nat × String) :=
  ns.findSome? fun n =>
    match run1 L (d.extract 0 n) with
    | .error e => if ok e then none else some (n, toString e)
    | .ok x => some (n, describe (.ok x))

/-! ## Runner -/

/-- Prints a failure line and returns 1 when `ok` is false. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL adversarial: {name}"
  return 1

/-- CPU time of this process in milliseconds (all threads, 10 ms steps); `none` without `/proc`. -/
def cpuMs? : IO (Option Nat) := do
  try
    let l ← IO.FS.readFile "/proc/self/stat"
    -- the fields after the parenthesised command name start with field 3; 14 is utime, 15 stime
    let fs := (((l.splitOn ")").getLast?.getD "").splitOn " ").filter (· != "") |>.toArray
    return do return ((← (← fs[11]?).toNat?) + (← (← fs[12]?).toNat?)) * 10
  catch _ => return none

/-- Runs `f` and returns its value with its time in milliseconds: the wall time, or the CPU time of
all threads if that is shorter (one 10 ms step is added for its resolution). On a machine busy with
other work the wall time also counts the waiting; the CPU time does not. On an idle machine the
CPU time is not shorter than the wall time, so the bounds mean the same as before. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let c0 ← cpuMs?
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let wall := (← IO.monoMsNow) - t0
  match c0, ← cpuMs? with
  | some a, some b => return (r, min wall (b - a + 10))
  | _, _ => return (r, wall)

/-- `timed`, repeated while the time is over `bound`, up to three runs in all; the shortest time
counts. A single run can exceed a bound by chance on a busy machine; code that is too slow exceeds
it every time. -/
def timedWithin {α : Type} (bound : Nat) (f : Unit → α) : IO (α × Nat) := do
  let mut best ← timed f
  for _ in [0:2] do
    if best.2 ≤ bound then break
    let next ← timed f
    if next.2 < best.2 then best := next
  return best

/-- Runs one case under one set of limits. -/
def runCase (verbose : Bool) (c : Case) (lname : String) (L : Limits) (e : Expect) : IO Nat := do
  let bound := c.ms.getD timeBoundMs
  let (r, ms) ← timedWithin bound fun _ => run1 L c.data
  if verbose then IO.println s!"    {c.name} [{lname}]: {describe r} ({c.data.size} bytes, {ms} ms)"
  let mut f := 0
  f := f + (← expect s!"{c.name} [{lname}]: got {describe r}, expected {repr e}" (e.holds L r))
  f := f + (← expect s!"{c.name} [{lname}]: {ms} ms > {bound} ms" (ms ≤ bound))
  match c.ref, r with
  | some ref, .ok d =>
    let same := match run1 {} ref with
      | .ok d' => d.bytes == d'.bytes
      | .error _ => false
    f := f + (← expect s!"{c.name} [{lname}]: pixels differ from the reference" same)
  | _, _ => pure ()
  return f

/-- Truncation: every proper prefix fails, those at a boundary with the exact constructor. -/
def truncation (lname : String) (L : Limits) : IO Nat := do
  let mut f := 0
  let raw := cutRaw
  let jp2 := cutJp2
  f := f + (← expect s!"cut: the raw stream decodes [{lname}]"
    (Expect.holds L (.image 16 16 3) (run1 L raw)))
  f := f + (← expect s!"cut: the JP2 file decodes [{lname}]"
    (Expect.holds L (.image 16 16 3) (run1 L jp2)))
  let report (what : String) (r : Option (Nat × String)) : IO Nat :=
    expect s!"cut: {what} [{lname}]: {repr r}" r.isNone
  -- Markers: 11 in the main header (SOC … COM), SOT, PLT, SOD, data, SOT, COM, SOD, data.
  let ends := markerEnds raw
  f := f + (← expect s!"cut: {ends.length} marker boundaries, expected 19" (ends.length == 19))
  f := f + (← report "after SOC" (badCut L raw (fun e => !e.isTruncated && e.stage == .box) (ends.take 1)))
  f := f + (← report "after a marker segment"
    (badCut L raw (fun e => e.isTruncated && e.stage == .marker) (ends.drop 1)))
  f := f + (← report "raw, every length"
    (badCut L raw (fun e => e.isTruncated && e.stage == .marker) ((List.range raw.size).drop 4)))
  f := f + (← report "JP2, every length" (badCut L jp2 (fun e => !e.isLimit) (List.range jp2.size)))
  -- Top-level box boundaries: jP, ftyp, jp2h; then the inside of jp2c.
  let body := jp2.size - (baseBytes 1).size
  let b0 := 12
  let b1 := b0 + 20
  f := f + (← report "JP2 after ftyp and after jp2h"
    (badCut L jp2 (fun e => !e.isTruncated && !e.isLimit && contains (toString e) "no jp2c") [b1, body - 8]))
  f := f + (← report "JP2 inside a box"
    (badCut L jp2 (fun e => e.isTruncated && e.stage == .box)
      ((List.range jp2.size).filter fun n => n == b0 || (b1 < n && n != body - 8))))
  return f

/-- The packets of a tile as the compiled decoder finds them with a plan, and as the reference
defines them, for pseudo-random `POC` lists of 9 to 40 entries on tiles with two resolutions and
sub-sampled components. The plan is the tile's own, one for more layers, or one for another list. -/
def packetRoutes : IO Nat := do
  let mut f := 0
  let mut x := 12345
  for round in [0:120] do
    let mut es : Array PocEntry := #[]
    for _ in [0:9 + round % 32] do
      let mut d : Array Nat := #[]
      for _ in [0:6] do
        x := (x * 1103515245 + 12345) % 2147483648
        d := d.push (x / 65536)
      let at' (i : Nat) := d.getD i 0
      let rs := at' 0 % 3
      let cs := at' 1 % 4
      es := es.push { resStart := rs.toUInt8, resEnd := (rs + 1 + at' 2 % 3).toUInt8,
                      compStart := cs.toUInt16, compEndRaw := (cs + 1 + at' 3 % 4).toUInt16,
                      layerEnd := (1 + at' 4 % 5).toUInt16,
                      order := #[.lrcp, .rlcp, .rpcl, .pcrl, .cprl].getD (at' 5 % 5) .lrcp }
    let base := (plain 24 24 4 2 .empty).precincts (1 + round % 3)
    let comps := base.siz.components.mapIdx fun i c => if i % 2 = 1 then { c with dx := 2, dy := 3 } else c
    let s := { base with siz := { base.siz with components := comps }, cod := { base.cod with layers := 4 } }
    let bytes := build { (s.tiles 7 9).add Code.POC (Encode.Marker.serializePOC 4 ⟨es⟩) with
      parts := [{ isot := 0, data := .empty }] }
    match Header.parse {} bytes with
    | .error e => f := f + (← expect s!"packet routes: header {toString e}" false)
    | .ok h =>
      for t in [0, 1, numTiles h.siz - 1] do
        let .ok (g, c) := Progression.Layout.ofHeader h t
          | f := f + (← expect s!"packet routes: layout of tile {t}" false)
        let push (a : Array Progression.PacketId) (p : Progression.PacketId) := (pure (a.push p) : Id _)
        let want := Id.run (Progression.forPackets g c.progression c.poc push #[])
        for P in [Progression.Plan.ofHeader h, .make c.poc 4 9 2, .make (c.poc.push default) 4 4 2, .none] do
          let r := P.route g c.progression c.poc
          let same := Id.run (r.forPackets g c.poc push #[]) == want &&
            r.work g == Progression.iterationWork g c.progression c.poc
          f := f + (← expect s!"packet routes: round {round}, tile {t}" same)
        f := f + (← expect s!"packet routes: no packets in round {round}" (!want.isEmpty))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let verbose := (← IO.getEnv "JPEG2000_ADVERSARIAL_VERBOSE").isSome
  let mut f := 0
  let mut n := 0
  for (cls, cs) in classes do
    let t0 ← IO.monoMsNow
    for c in cs do
      f := f + (← runCase verbose c "strict" Limits.strict c.strict)
      f := f + (← runCase verbose c "default" Limits.default c.dflt)
      n := n + 1
    if verbose then IO.println s!"  {cls}: {cs.length} cases, {(← IO.monoMsNow) - t0} ms"
  f := f + (← packetRoutes)
  let t0 ← IO.monoMsNow
  f := f + (← truncation "strict" Limits.strict)
  f := f + (← truncation "default" Limits.default)
  if verbose then IO.println s!"  truncation: {(← IO.monoMsNow) - t0} ms"
  IO.println s!"  adversarial: {n} streams under strict and default limits, all prefixes of 2 files"
  return f

end JPEG2000.Tests.Adversarial
