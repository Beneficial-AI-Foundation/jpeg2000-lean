import JPEG2000.LenientImage
import Tests.Adversarial
import Tests.Decode

/-!
# Lenient decoding (tasks 9.3, 9.3b and 9.3d; Plan.md §4 S5, §12)

* valid streams, encoder-made and from the corpus: the strict image and an empty report;
* one corrupt tile among four, in its packets, its tile-part header and its `Psot`: the other
  tiles keep their samples, and the report names the tile;
* every truncation of a four-tile stream and of a JP2 file after its headers;
* a corrupt code-block in a packet store;
* packed packet headers (`PPM`, `PPT`) and packet lengths (`PLT`) with each kind of damage;
* `decodeLenient`: the image of `decode` for JP2, palette, sYCC, ICC and opacity inputs, one damaged
  tile in a JP2 file, and on the streams of `Tests/Adversarial.lean` the strict result or error
  wherever only the codestream may be repaired;
* many tiny tiles, intact or all damaged, and many pointer segments with one index, within a time
  bound (task 9.3d);
* the count of the resolutions with tiles that fall back to the main header's coding (task 9.22);
* limit violations and main-header errors stay errors.

Streams are built from the records of `Tests/Adversarial.lean`. The checks compare against
strict decodes of the undamaged stream, which `Tests/Decode.lean` compares with OpenJPEG.
-/

namespace JPEG2000.Tests.Lenient

open JPEG2000 JPEG2000.Marker JPEG2000.Header
open JPEG2000.Lenient (Region Damage)
open JPEG2000.Tests.Adversarial
open JPEG2000.Tests.Image (be box cdef jp2WithColour)

/-- All samples of an image, component by component. -/
def samples (img : CodestreamImage) : Array (Array Int) := img.comps.map Decode.samplesOf

/-- A 32 × 32 image of four 16 × 16 tiles, each with the packets of `baseStream nc`. -/
def four (nc : Nat) (change : Nat → Part → Part := fun _ p => p) : Stream :=
  let s := baseStream nc
  let d := (s.parts.headD default).data
  { s with
    siz := { s.siz with xsiz := 32, ysiz := 32 }
    parts := (List.range 4).map fun t => change t { isot := t, data := d } }

/-- Report a failed check. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.println s!"  FAIL {name}"
  return 1

/-- Lenient decoding returns the strict image and an empty report. -/
def same (name : String) (L : Limits) (d : ByteArray) (reduce : Nat := 0) : IO Nat := do
  match decodeCodestream L d reduce, decodeCodestreamLenient L d reduce with
  | .ok a, .ok b =>
    expect s!"{name}: lenient = strict"
      (b.damage.clean && b.damage.regions.isEmpty && samples a == samples b.image)
  | .error e, _ =>
    IO.println s!"  FAIL {name}: strict {repr e}"
    return 1
  | _, .error e =>
    IO.println s!"  FAIL {name}: lenient {repr e}"
    return 1

/-- The tiles (of the 2 × 2 grid of `four`) in which two images agree on all components. -/
def agreeing (a b : CodestreamImage) : List Nat :=
  let (sa, sb) := (samples a, samples b)
  (List.range 4).filter fun t =>
    sa.size == sb.size && (List.range sa.size).all fun c =>
      (List.range 256).all fun i =>
        let k := (t / 2 * 16 + i / 16) * 32 + (t % 2 * 16 + i % 16)
        (sa.getD c #[])[k]? == (sb.getD c #[])[k]? && ((sa.getD c #[])[k]?).isSome

/-- Strict decoding fails without a limit error. Lenient decoding succeeds, reports exactly
these regions, and keeps the tiles `kept` of the undamaged image. -/
def damaged (name : String) (nc : Nat) (d : ByteArray) (kept : List Nat)
    (regions : List Region → Bool) : IO Nat := do
  let L : Limits := {}
  let .ok good := decodeCodestream L (build (four nc)) | expect s!"{name}: reference" false
  match decodeCodestream L d with
  | .ok _ => expect s!"{name}: strict accepts" false
  | .error e =>
    match decodeCodestreamLenient L d with
    | .error e' =>
    IO.println s!"  FAIL {name}: lenient {repr e'}"
    return 1
    | .ok out =>
      let rs := out.damage.regions.toList
      let ok := regions (rs.map (·.region)) && agreeing good out.image == kept &&
        !out.damage.clean && !e.isLimit && (rs.map (·.error)).head? == some e
      if !ok then
        IO.println s!"  strict {repr e}\n  report {repr rs}\n  kept {agreeing good out.image}"
      expect name ok

/-- Both decoders fail, and `ok` accepts both errors. -/
def fatal (name : String) (L : Limits) (d : ByteArray) (ok : Error → Bool) : IO Nat := do
  match decodeCodestream L d, decodeCodestreamLenient L d with
  | .error a, .error b =>
    if !(ok a && ok b) then IO.println s!"  strict {repr a}\n  lenient {repr b}"
    expect name (ok a && ok b)
  | a, b => expect s!"{name}: strict ok {a.isOk}, lenient ok {b.isOk}" false

/-- The first `n` bytes. -/
def cut (d : ByteArray) (n : Nat) : ByteArray := d.extract 0 n

/-- One corrupt tile among four. -/
def tileCases : IO Nat := do
  let on (t : Nat) (f : Part → Part) (u : Nat) (p : Part) : Part := if u = t then f p else p
  let mut fails := 0
  for nc in [1, 3] do
    -- The last packets of tile 2 are missing (its tile-part is consistent).
    fails := fails + (← damaged s!"{nc}: tile 2 lost its last bytes" nc
      (build (four nc (on 2 fun p => { p with data := cut p.data (p.data.size - 5) }))) [0, 1, 3]
      fun | [.packets 2 _] => true | _ => false)
    fails := fails + (← damaged s!"{nc}: tile 1 has no data" nc
      (build (four nc (on 1 fun p => { p with data := .empty }))) [0, 2, 3] (· == [.packets 1 0]))
    -- Strict mode accepts bytes after the last packet, so lenient mode does not report them.
    fails := fails + (← same s!"{nc}: tile 1 has trailing bytes" {}
      (build (four nc (on 1 fun p => { p with data := p.data ++ zeros 7 }))))
    -- A tile-part index outside the grid: the part is skipped and its tile is missing.
    fails := fails + (← damaged s!"{nc}: tile 3 has a bad index" nc
      (build (four nc (on 3 fun p => { p with isot := 9 }))) [0, 1, 2]
      fun | [.tilePart _] => true | _ => false)
    -- An unknown coding style in a tile-part header.
    fails := fails + (← damaged s!"{nc}: tile 0 has a bad COD" nc
      (build (four nc (on 0 fun p => { p with segs := [(Code.COD, ba [0, 9])] }))) [1, 2, 3]
      fun | [.tilePart _] => true | _ => false)
  return fails

/-- Truncated four-tile stream: every cut after the main header decodes with a report, and the
tiles before the cut are right. -/
def truncation : IO Nat := do
  let L : Limits := {}
  let d := build (four 1)
  let part := (four 1).parts.headD default |>.bytes.size
  let start := d.size - 2 - 4 * part
  let .ok good := decodeCodestream L d | expect "truncation: reference" false
  let mut fails := 0
  for n in [start:d.size] do
    match decodeCodestream L (cut d n), decodeCodestreamLenient L (cut d n) with
    | .error e, .ok out =>
      let whole := (n - start) / part
      let ok := !e.isLimit && !out.damage.clean &&
        (List.range (min whole 4)).all (agreeing good out.image).contains
      if !ok then fails := fails + (← expect s!"truncation at {n}" false)
    | _, .error e =>
      -- Without any tile-part strict decoding fails as well, and so does the lenient parser.
      if n ≥ start + 14 then fails := fails + (← expect s!"truncation at {n}: {repr e}" false)
    | .ok _, _ => fails := fails + (← expect s!"truncation at {n}: strict accepts" false)
  -- A cut in the main header is fatal.
  for n in [0:start - 1] do
    if (decodeCodestreamLenient L (cut d n)).isOk then
      fails := fails + (← expect s!"truncated main header at {n}" false)
  -- The same for a JP2 file, whose `jp2c` box then ends after the file.
  let jp2 := cutJp2
  fails := fails + (← same "jp2" L jp2)
  let mut seen := 0
  for k in [1:40] do
    match decodeCodestreamLenient L (cut jp2 (jp2.size - k)) with
    | .ok out =>
      seen := seen + 1
      if out.damage.clean then fails := fails + (← expect s!"jp2 cut by {k}: clean" false)
    | .error _ => pure ()
  fails := fails + (← expect "jp2 cuts decode" (seen ≥ 20))
  return fails

/-- A code-block whose byte range leaves the input, in the packet store of a valid stream. No
known stream leads to a store like this: the packet decoder checks the ranges first. -/
def blockCase : IO Nat := do
  let L : Limits := {}
  let d := baseBytes 1
  let .ok h := Header.parse L d | expect "code-block: header" false
  let some tp := h.tiles[0]? | expect "code-block: tile" false
  let .ok store := Tier2.Packet.decodeTilePackets L h d tp | expect "code-block: packets" false
  let far (cb : Tier2.Packet.CodeBlock) : Tier2.Packet.CodeBlock :=
    { cb with segments := cb.segments.map fun s =>
        { s with ranges := s.ranges.map fun r => { r with offset := r.offset + d.size } } }
  -- Damage the blocks of the diagonal band of the finest resolution.
  let broken := { store with comps := store.comps.map fun rs => rs.mapIdx fun r ps => ps.map fun p =>
    { p with bands := p.bands.mapIdx fun b bo =>
        if r = 2 ∧ b = 2 then { bo with blocks := bo.blocks.map far } else bo } }
  let erased := { store with comps := store.comps.map fun rs => rs.mapIdx fun r ps => ps.map fun p =>
    { p with bands := p.bands.mapIdx fun b bo =>
        if r = 2 ∧ b = 2 then { bo with blocks := bo.blocks.map Lenient.CodeBlock.erase } else bo } }
  let read (t : Decode.CenteredTile) := t.sources.map fun s =>
    (Array.range (s.width * s.height)).map s.get?
  match Decode.centeredTile L h d 0 0 (some broken), Decode.centeredTile L h d 0 0 (some erased),
      Lenient.tile L h d 0 0 (some broken) {} with
  | .error e, .ok ref, .ok (out, rep) =>
    expect "code-block: one damaged block" (read ref == read out && !rep.clean &&
      rep.regions.all fun x => x.error == e &&
        (match x.region with | .codeBlock 0 0 2 _ 2 _ => true | _ => false))
  | _, _, _ => expect "code-block: outcomes" false

/-! ## Tiles that fall back to the main header's coding -/

/-- A `POC` segment for `nc` components that starts behind the last one. A tile with it is left out. -/
def badPoc (nc : Nat) : Seg :=
  let e : PocEntry :=
    { resStart := 0, compStart := nc.toUInt16, layerEnd := 1, resEnd := 1,
      compEndRaw := (nc + 1).toUInt16, order := .lrcp }
  (Code.POC, Encode.Marker.serializePOC nc ⟨#[e]⟩)

/-- Resolutions of tiles that are left out (task 9.22). Their headers declare no decomposition level,
and the main header has many. The tiles then count with the main header's levels. -/
def fallback : IO Nat := do
  let flat : Seg := (emptyTiles 1 1 1 0 0).codSeg
  let coc (nc : Nat) : Seg := (Code.COC, Encode.Marker.serializeCOC nc
    { component := 0, style := (emptyTiles 1 1 1 0 0).cod.style })
  let mut fails := 0
  -- 256000 resolutions are declared, and 8448000 would be used. With a repeated `COC` the count from
  -- the segments is 0.
  for (name, segs) in [("bad POC", [flat, badPoc 16000]), ("two COCs", [coc 16000, coc 16000])] do
    let d := build (emptyTiles 16 1 16000 32 16 fun _ => segs)
    fails := fails + (← expect s!"fallback, {name}: strict" (match decodeCodestream {} d with
      | .error e => !e.isLimit
      | .ok _ => false))
    match decodeCodestreamLenient {} d with
    | .error e => fails := fails + (← expect s!"fallback, {name}: {e}"
        (e matches .limitExceeded ⟨.marker, some 2⟩ .codeBlocks 8448000 4194304))
    | .ok out => fails := fails + (← expect
        s!"fallback, {name}: accepted, {out.damage.total} damaged" false)
  -- Four tiles of three components. The main header has 6 resolutions, the tile headers have 1.
  let small (bad : Nat → Bool) := build (emptyTiles 4 1 3 5 4 fun t =>
    if bad t then [flat, badPoc 3] else [flat])
  let at_ (n : Nat) : Limits := { maxCodeBlocks := n }
  fails := fails + (← same "fallback: no tile left out, at the limit" (at_ 12) (small fun _ => false))
  fails := fails + (← fatal "fallback: no tile left out, above the limit" (at_ 11) (small fun _ => false)
    (· matches .limitExceeded _ .codeBlocks 12 11))
  for (bad, total) in [([1], 27), ([0, 3], 42), ([0, 1, 2, 3], 72)] do
    let d := small bad.contains
    fails := fails + (← expect s!"fallback: tiles {bad} left out, at the limit"
      (match decodeCodestreamLenient (at_ total) d with
        | .ok out => out.damage.regions.toList.map (·.region) == bad.map .tile &&
            out.image.header.tiles.size + bad.length == 4
        | .error _ => false))
    fails := fails + (← expect s!"fallback: tiles {bad} left out, above the limit"
      (match decodeCodestreamLenient (at_ (total - 1)) d with
        | .error (.limitExceeded _ .codeBlocks n m) => n == total && m + 1 == total
        | _ => false))
  -- With samples: the other tiles are decoded as before.
  for nc in [1, 3] do
    fails := fails + (← damaged s!"{nc}: fallback, tile 1 left out" nc
      (build (four nc fun t p => if t = 1 then { p with segs := [flat, badPoc nc] } else p)) [0, 2, 3]
      (· == [.tile 1]))
  return fails

/-! ## Packed packet headers and packet lengths -/

/-- The packet headers and the packet bodies of the single tile of `baseStream nc`. -/
def splitPackets (nc : Nat) : Option (ByteArray × ByteArray) := do
  let d := baseBytes nc
  let L : Limits := {}
  let h ← (Header.parse L d).toOption
  let tp ← h.tiles[0]?
  let (g, c) ← (Progression.Layout.ofHeader h 0).toOption
  let (precs, base, _) ← (Tier2.Packet.initPrecincts L g).toOption
  let (buf, _) ← (Tier2.Packet.tileData d tp.tile).toOption
  let body := Bytes.Reader.ofByteArray buf .tier2
  let step (s : Tier2.Packet.LoopState × ByteArray × ByteArray) (p : Progression.PacketId) :
      Except (Error × Tier2.Packet.LoopState) _ := do
    let t ← Lenient.packetStep L c base true 0 s.1 p
    let mid := s.1.body.pos + (t.hdrBytes - s.1.hdrBytes)
    return (t, s.2.1 ++ buf.extract s.1.body.pos mid, s.2.2 ++ buf.extract mid t.body.pos)
  let (_, heads, bodies) ← (Progression.forPackets g c.progression c.poc step
    ({ precs, hdr := body, body }, .empty, .empty)).toOption
  return (heads, bodies)

/-- `PPM`, `PPT` and `PLT` streams with the packets of `four nc`. -/
def packedHeaders : IO Nat := do
  let mut fails := 0
  for nc in [1, 3] do
    let some (heads, bodies) := splitPackets nc | return ← expect "packed: split" false
    let chunk (d : ByteArray) : ByteArray := ba (be 4 d.size) ++ d
    -- A stream whose `PPM` chunks are `cs`, one per tile-part.
    let ppm (cs : List ByteArray) (change : Nat → Part → Part := fun _ p => p) : Stream :=
      { four nc (fun t p => change t { p with data := bodies }) with
        extra := [(Code.PPM, ba [0] ++ cs.foldl (fun a c => a ++ chunk c) .empty)] }
    let ppt (z : UInt8) (d : ByteArray) : Seg := (Code.PPT, ba [z] ++ d)
    let at_ (t : Nat) (f : Part → Part) (u : Nat) (p : Part) : Part := if u = t then f p else p
    -- A stream with one `PPT` per tile-part, then changed.
    let pptS (change : Nat → Part → Part := fun _ p => p) : Stream :=
      four nc fun t p => change t { p with data := bodies, segs := [ppt 0 heads] }
    let all := List.replicate 4 heads
    let short := heads.extract 0 (heads.size - 1)
    let some good := (decodeCodestream {} (build (four nc))).toOption
      | return ← expect "packed: reference" false
    for (name, d) in [("PPM", build (ppm all)), ("PPT", build pptS)] do
      fails := fails + (← same s!"{nc}: {name}" {} d)
      fails := fails + (← expect s!"{nc}: {name} has the samples of the plain stream"
        ((decodeCodestream {} d).toOption.any fun i => agreeing good i == [0, 1, 2, 3]))
    -- PPM: the last two tile-parts are lost, so there are more chunks than tile-parts.
    let two := { ppm all with parts := (ppm all).parts.take 2 }
    fails := fails + (← damaged s!"{nc}: PPM, two tile-parts missing" nc (build two) [0, 1]
      (· == [.codestream]))
    fails := fails + (← damaged s!"{nc}: PPM, cut after two tile-parts" nc
      (build { two with eoc := false }) [0, 1] (· == [.codestream, .codestream]))
    -- PPM: a broken tile-part ends the codestream, because chunks belong to positions.
    fails := fails + (← damaged s!"{nc}: PPM, tile 2 has a bad index" nc
      (build (ppm all (at_ 2 ({ · with isot := 9 })))) [0, 1]
      fun | [.tilePart _, .codestream] => true | _ => false)
    fails := fails + (← damaged s!"{nc}: PPM, tile 1 has a PPT" nc
      (build (ppm all (at_ 1 ({ · with segs := [ppt 0 heads] })))) [0]
      fun | [.tilePart _, .codestream] => true | _ => false)
    -- PPM: headers or bodies of one tile are damaged.
    fails := fails + (← damaged s!"{nc}: PPM, headers of tile 2 cut" nc
      (build (ppm [heads, heads, short, heads])) [0, 1, 3]
      fun | [.packets 2 k] => k > 0 | _ => false)
    fails := fails + (← damaged s!"{nc}: PPM, no headers for tile 0" nc
      (build (ppm [.empty, heads, heads, heads])) [1, 2, 3] (· == [.packets 0 0]))
    fails := fails + (← damaged s!"{nc}: PPM, headers left over in tile 2" nc
      (build (ppm [heads, heads, heads ++ zeros 2, heads])) [0, 1, 2, 3]
      (· == [.packets 2 (3 * nc)]))
    fails := fails + (← damaged s!"{nc}: PPM, bodies of tile 1 cut" nc
      (build (ppm all (at_ 1 ({ · with data := cut bodies (bodies.size - 5) })))) [0, 2, 3]
      fun | [.packets 1 _] => true | _ => false)
    -- PPM: chunks are missing or a tile cannot be left out.
    fails := fails + (← fatal s!"{nc}: PPM, three chunks for four tile-parts" {}
      (build (ppm (all.take 3))) (fun e => !e.isLimit && contains (toString e) "3 Nppm/Ippm chunks"))
    let deeper : Seg := (Code.COD, Encode.Marker.serializeCOD
      { (four nc).cod with style := { (four nc).cod.style with levels := 5 } })
    fails := fails + (← fatal s!"{nc}: PPM, tile 1 has bad parameters" {}
      (build (ppm all (at_ 1 ({ · with segs := [deeper] })))) (!·.isLimit))
    -- Without PPM the same tile is left out.
    fails := fails + (← damaged s!"{nc}: tile 1 has bad parameters" nc
      (build (four nc (at_ 1 ({ · with segs := [deeper] })))) [0, 2, 3] (· == [.tile 1]))
    -- PPT: an ambiguous order makes the tile unusable.
    fails := fails + (← damaged s!"{nc}: PPT, repeated Zppt in tile 1" nc
      (build (pptS (at_ 1 ({ · with segs := [ppt 3 heads, ppt 3 heads] })))) [0, 2, 3] (· == [.tile 1]))
    -- PPT: other errors of the tile-part count keep the headers.
    fails := fails + (← damaged s!"{nc}: PPT, tile 1 declares three tile-parts" nc
      (build (pptS (at_ 1 ({ · with tnsot := 3 })))) [0, 1, 2, 3] (· == [.tile 1]))
    fails := fails + (← damaged s!"{nc}: PPT, headers of tile 3 cut" nc
      (build (pptS (at_ 3 ({ · with segs := [ppt 0 short] })))) [0, 1, 2]
      fun | [.packets 3 k] => k > 0 | _ => false)
    fails := fails + (← damaged s!"{nc}: PPT, headers left over in tile 0" nc
      (build (pptS (at_ 0 ({ · with segs := [ppt 1 (zeros 1), ppt 0 heads] })))) [0, 1, 2, 3]
      (· == [.packets 0 (3 * nc)]))
    fails := fails + (← damaged s!"{nc}: PPT without data in tile 2" nc
      (build (pptS (at_ 2 ({ · with segs := [ppt 0 .empty] })))) [0, 1, 3]
      fun | [.tilePart _] => true | _ => false)
    -- PLT data is not needed for decoding.
    let plt (l : List UInt8) : Seg := (Code.PLT, ba l)
    let withPlt (l : List Seg) := build (four nc (at_ 2 ({ · with segs := l })))
    fails := fails + (← same s!"{nc}: PLT" {} (withPlt [plt [1, 7], plt [0, 5, 6]]))
    fails := fails + (← damaged s!"{nc}: PLT, repeated Zplt" nc (withPlt [plt [0, 5], plt [0, 6]])
      [0, 1, 2, 3] (· == [.tile 2]))
    fails := fails + (← fatal s!"{nc}: PLT, more lengths than the packet limit" { maxPackets := 200 }
      (withPlt [plt (0 :: List.replicate 201 1)])
      (· matches .limitExceeded ⟨.marker, _⟩ .packets 201 200))
  -- `readTile` gives the tile up if its header stream cannot be assembled. Header parsing refuses
  -- such streams earlier, so the check calls it without the chunk indices.
  let some (heads, bodies) := splitPackets 1 | return fails + 1
  let s := { four 1 (fun _ p => { p with data := bodies }) with
    extra := [(Code.PPM, (List.replicate 4 heads).foldl (fun a c => a ++ ba (be 4 c.size) ++ c) (ba [0]))] }
  let d := build s
  let .ok h := Header.parse {} d | return fails + (← expect "readTile: header" false)
  let some tp := h.tiles[1]? | return fails + (← expect "readTile: tile" false)
  fails := fails + (← expect "readTile without chunk indices"
    (match Lenient.readTile {} h d tp #[] 0 {} with
      | .ok (none, r) => r.regions.map (·.region) == #[.tile 1]
      | _ => false))
  return fails

/-! ## Display -/

/-- The samples of a display channel, with depth and sign. -/
def channelSamples (c : Channel) : Nat × Bool × Array (Option Int) :=
  (c.depth, c.signed, (Array.range (c.plane.width * c.plane.height)).map c.get?)

/-- Everything in a display image except the raw planes. -/
def shown (i : Image) :=
  ((i.width, i.height, i.x0, i.y0), i.space, i.channels.map channelSamples,
    i.alpha.map channelSamples, i.premultiplied, i.other.map channelSamples,
    i.iccProfile.map (·.data))

/-- `decodeLenient` returns the image of `decode` and an empty report. -/
def sameDisplay (name : String) (d : ByteArray) (opts : DecodeOptions := {}) (L : Limits := {}) :
    IO Nat := do
  match decode L d opts, decodeLenient L d opts with
  | .ok a, .ok b =>
    expect s!"{name}: display, lenient = strict"
      (b.damage.clean && shown a == shown b.image && samples a.decoded == samples b.image.decoded)
  | a, b => expect s!"{name}: display, strict ok {a.isOk}, lenient ok {b.isOk}" false

/-- Both display decoders fail with the same error, which `ok` accepts. -/
def sameError (name : String) (d : ByteArray) (ok : Error → Bool) (L : Limits := {})
    (opts : DecodeOptions := {}) : IO Nat := do
  match decode L d opts, decodeLenient L d opts with
  | .error a, .error b =>
    if !(a == b && ok a) then IO.println s!"  strict {a}\n  lenient {b}"
    expect name (a == b && ok a)
  | a, b => expect s!"{name}: strict ok {a.isOk}, lenient ok {b.isOk}" false

/-- The tiles of a 32 × 32 display image of 2 × 2 tiles in which all channels agree. -/
def agreeingDisplay (a b : Image) : List Nat :=
  let (ca, cb) := (a.channels ++ a.alpha.toArray, b.channels ++ b.alpha.toArray)
  (List.range 4).filter fun t => ca.size == cb.size && (ca.zip cb).all fun (x, y) =>
    (List.range 256).all fun i =>
      let k := (t / 2 * 16 + i / 16) * 32 + (t % 2 * 16 + i % 16)
      x.get? k == y.get? k && (x.get? k).isSome

/-- `decodeLenient` on JP2 files. -/
def display : IO Nat := do
  let mut fails := 0
  -- A palette that maps the 8-bit samples to three different columns.
  let table := (List.range 256).flatMap fun i => [255 - i, i, i * 7 % 256].map (·.toUInt8)
  let palette := box "pclr" (be 2 256 ++ [3, 7, 7, 7] ++ table) ++
    box "cmap" [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 2]
  let opacity := cdef [(0, 0, 1), (1, 0, 2), (2, 1, 0)]
  let icc := box "colr" ([2, 0, 0] ++ List.replicate 40 7)
  let kinds : List (String × Nat × List UInt8 × Nat) :=
    [("grey", 1, colr 17, 1), ("sRGB", 3, colr 16, 3), ("sYCC", 3, colr 18, 3),
      ("palette", 1, colr 16 ++ palette, 3), ("palette, sYCC", 1, colr 18 ++ palette, 3),
      ("opacity", 3, icc ++ opacity, 2)]
  for (name, nc, colour, channels) in kinds do
    let file (cs : ByteArray) := jp2WithColour 32 32 nc 7 colour cs
    let good := file (build (four nc))
    let .ok ref := decode {} good | fails := fails + (← expect s!"display {name}: reference" false)
    fails := fails + (← expect s!"display {name}: channels" (ref.channels.size == channels))
    for (o, opts) in [("", {}), (", reduced", { reduce := 1 }), (", no palette", { applyPalette := false }),
        (", no conversion", { convertSycc := false })] do
      fails := fails + (← sameDisplay s!"display {name}{o}" good opts)
    -- One damaged tile in the file: the report names it, and the others are displayed.
    let bad := file (build (four nc fun t p => if t = 2 then { p with data := .empty } else p))
    match decode {} bad, decodeLenient {} bad with
    | .error e, .ok out =>
      fails := fails + (← expect s!"display {name}: damaged tile" (
        out.damage.regions == #[⟨.packets 2 0, e⟩] && agreeingDisplay ref out.image == [0, 1, 3] &&
        out.image.width == 32 && out.image.space == ref.space &&
        out.image.iccProfile.map (·.data) == ref.iccProfile.map (·.data)))
    | a, b => fails := fails + (← expect
        s!"display {name}: damaged tile: strict ok {a.isOk}, lenient ok {b.isOk}" false)
    -- A file that ends in the last tile: the ranges of the JP2 header are still right.
    match decodeLenient {} (cut good (good.size - 12)) with
    | .ok out =>
      fails := fails + (← expect s!"display {name}: cut file" (
        (out.damage.regions[0]?.map (·.region)) == some .container &&
        (agreeingDisplay ref out.image).take 3 == [0, 1, 2] && out.image.space == ref.space &&
        out.image.iccProfile.map (·.data) == ref.iccProfile.map (·.data)))
    | .error e => fails := fails + (← expect s!"display {name}: cut file: {e}" false)
    -- The damaged file is refused when the display exceeds a limit.
    for L in [({ maxDecodedBytes := 1024 * max nc channels - 1 } : Limits), { maxImageArea := 1023 }] do
      match decodeLenient L bad with
      | .error e => fails := fails + (← expect s!"display {name}: limit, got {e}" e.isLimit)
      | .ok _ => fails := fails + (← expect s!"display {name}: limit ignored" false)
  fails := fails + (← sameDisplay "display raw" (build (four 3)))
  -- A palette whose totals exceed a limit, over a damaged tile: refused by the display check.
  let wide (n : Nat) := jp2WithColour 32 32 1 7 (colr 16 ++ box "pclr" (be 2 2 ++ [3, 7, 7, 7, 1, 2, 3, 4, 5, 6]) ++
    box "cmap" ((List.replicate n [0, 0, 1, 0]).flatten))
    (build (four 1 fun t p => if t = 1 then { p with data := .empty } else p))
  match decodeLenient { maxDecodedBytes := 4096 } (wide 4), decodeLenient { maxDecodedBytes := 4096 } (wide 5) with
  | .ok out, .error e => fails := fails + (← expect s!"display: 5 mapped channels: {e}"
      (out.damage.total == 1 && e matches .limitExceeded ⟨.color, _⟩ .decodedBytes 5120 4096))
  | a, b => fails := fails + (← expect
      s!"display: mapped channels: ok {a.isOk}, {b.isOk}" false)
  -- Errors of the boxes and of the colour stage.
  let g := build (four 1)
  fails := fails + (← sameError "display: cmap component" (jp2WithColour 32 32 1 7
    (colr 16 ++ box "pclr" (be 2 1 ++ [1, 7, 9]) ++ box "cmap" [0, 9, 1, 0]) g) (·.stage == .color))
  fails := fails + (← sameError "display: palette cut" (jp2WithColour 32 32 1 7
    (colr 16 ++ box "pclr" (be 2 9 ++ [1, 7, 9]) ++ box "cmap" [0, 0, 1, 0]) g) (·.stage == .box))
  return fails

/-- The adversarial streams through both display decoders. A strict image comes back
unchanged. A strict limit error is an error. An error of the colour stage, which comes after the
whole codestream, is the same error. Everything else is an error or a reported damage. -/
def adversarial : IO Nat := do
  let mut fails := 0
  for (cls, cs) in classes do
    for c in cs do
      -- Under the default limits only the palette files, whose early refusal is of interest.
      for L in Limits.strict :: (if cls == "palette" then [({} : Limits)] else []) do
        let ok := match decode L c.data, decodeLenient L c.data with
          | .ok a, .ok b => b.damage.clean && a.width == b.image.width && a.height == b.image.height &&
              a.channels.size == b.image.channels.size &&
              (a.interleaved8 L).toOption.map (·.data) == (b.image.interleaved8 L).toOption.map (·.data)
          | .ok _, .error _ => false
          | .error e, .ok b => !e.isLimit && e.stage != .color && !b.damage.clean
          | .error e, .error e' => e.stage != .color || e == e'
        if !ok then fails := fails + (← expect s!"adversarial, {c.name}" false)
  return fails

/-- Time bound of one decode in `slow`, in milliseconds. -/
def slowBoundMs : Nat := 1000

/-- Streams whose cost lies in the number of tiles, tile-parts or segments (task 9.3d,
`docs/adversarial.md`): `n` tiles of one sample. All samples decode to the DC level, and the report
counts `damage` regions, of which the first has the strict error. All but the stream with bad headers
took 1.5 to 10 s before task 9.3d. The whole function takes about 1 s now. -/
def slow : IO Nat := do
  let n := 40000
  let tiles (part : Nat → Part) (parts : Nat := n) : Stream :=
    { (plain n 1 1 0 .empty).tiles 1 1 with parts := (List.range parts).map part }
  let deeper : Seg := (Code.COD, Encode.Marker.serializeCOD
    { (plain 1 1 1 0 .empty).cod with style := { (plain 1 1 1 0 .empty).cod.style with levels := 5 } })
  -- The `PPM` data of `k` tile-parts, one empty packet each.
  let ppm (k : Nat) : List Seg :=
    let d := times k (ba [0, 0, 0, 1, 0])
    (List.range ((d.size + 59999) / 60000)).map fun i =>
      (Code.PPM, ba [i.toUInt8] ++ d.extract (60000 * i) (60000 * (i + 1)))
  -- `k` pointer segments in one tile-part header, their indices falling from 255 to 0 repeatedly.
  let pointers (c : UInt16) (k : Nat) : List Seg :=
    (List.range k).map fun i => (c, ba [(255 - i % 256).toUInt8, 0])
  let cases : List (String × Stream × Nat) :=
    [ ("all tiles present", tiles fun t => { isot := t, data := zeros 1 }, 0),
      ("four tile-parts per tile", tiles (parts := 4 * n) fun i =>
        { isot := i / 4, tpsot := i % 4, tnsot := 4, data := if i % 4 = 0 then zeros 1 else .empty }, 0),
      ("no packet in any tile", tiles fun t => { isot := t }, n),
      ("bad header in every tile-part", tiles fun t =>
        { isot := t, segs := [(Code.COD, ba [0, 9])], data := zeros 1 }, n),
      ("three bad tile-parts after each good one", tiles (parts := 4 * n) fun i =>
        { isot := i / 4, tpsot := if i % 4 = 0 then 0 else 9, tnsot := 0, data := zeros 1 }, 3 * n),
      ("bad parameters in every tile", tiles fun t =>
        { isot := t, segs := [deeper], data := zeros 1 }, n),
      ("PPM, second half of the tile-parts cut", { tiles (parts := n / 2) fun t => { isot := t } with
        extra := ppm n }, 1),
      ("60000 PPT segments", tiles (parts := 1) fun _ => { segs := pointers Code.PPT 60000 }, 1),
      ("80000 PLT segments", tiles (parts := 1) fun _ =>
        { segs := pointers Code.PLT 80000, data := zeros 1 }, 1) ]
  let mut fails := 0
  for (name, s, damage) in cases do
    let d := build s
    let (r, ms) ← timed fun _ => decodeCodestreamLenient {} d
    fails := fails + (← expect s!"slow: {name}: {ms} ms > {slowBoundMs} ms" (ms ≤ slowBoundMs))
    let .ok out := r | fails := fails + (← expect s!"slow: {name}: no image" false)
    fails := fails + (← expect s!"slow: {name}: {out.damage.total} damaged regions"
      (out.damage.total == damage && out.damage.regions.size == min damage 1024))
    fails := fails + (← expect s!"slow: {name}: samples"
      (samples out.image == #[Array.replicate n 128]))
    -- The strict decoder still sorts repeated segment indices in quadratic time: not run on those.
    if s.parts.length > 1 then
      let first := match decodeCodestream {} d with
        | .ok _ => none
        | .error e => some e
      fails := fails + (← expect s!"slow: {name}: first error"
        ((out.damage.regions[0]?.map (·.error)) == first))
  -- In the main header a repeated index is an error in both modes.
  let tlm (k : Nat) := build { plain 1 1 1 0 (zeros 1) with extra := pointers Code.TLM k }
  let (r, ms) ← timed fun _ => decodeCodestreamLenient {} (tlm 60000)
  fails := fails + (← expect s!"slow: 60000 TLM segments: {ms} ms"
    (ms ≤ slowBoundMs && (r matches .error (.malformed _ "duplicate Ztlm = 0"))))
  fails := fails + (← fatal "700 TLM segments" {} (tlm 700) (fun e => contains (toString e) "duplicate Ztlm = 0"))
  -- Counting finds the same repeated index as sorting.
  for (c, k) in [(Code.PPT, 256), (Code.PPT, 257), (Code.PPT, 700), (Code.PLT, 256), (Code.PLT, 257),
      (Code.PLT, 700)] do
    let d := build { plain 1 1 1 0 .empty with
      parts := [{ segs := (pointers c k).drop (if k = 700 then 60 else 0), data := zeros 1 }] }
    match decodeCodestream {} d, decodeCodestreamLenient {} d with
    | .ok _, .ok out => fails := fails + (← expect s!"{k} pointer segments" (k == 256 && out.damage.clean))
    | .error e, .ok out => fails := fails + (← expect s!"{k} pointer segments: {e}"
        ((out.damage.regions[0]?.map (·.error)) == some e))
    | _, .error e => fails := fails + (← expect s!"{k} pointer segments: {e}" false)
  return fails

/-- Corpus streams of all feature classes; skipped without the corpus. -/
def corpus : IO Nat := do
  if !(← Decode.inputDir.pathExists) then
    IO.println "  lenient: corpus/files absent, corpus streams skipped"
    return 0
  let mut fails := 0
  for n in Decode.defaultStreams ++ Decode.nonregStreams do
    let d ← IO.FS.readBinFile (Decode.streamPath n)
    fails := fails + (← same n {} d)
    -- Without its last third a stream still gives an image of the same size.
    match decodeCodestream {} d, decodeCodestreamLenient {} (cut d (d.size * 2 / 3)) with
    | .ok a, .ok b =>
      fails := fails + (← expect s!"{n}, cut: size and report" (!b.damage.clean &&
        a.comps.map (fun c => (c.width, c.height)) == b.image.comps.map fun c => (c.width, c.height)))
    | _, .error e =>
      IO.println s!"  FAIL {n}, cut: {repr e}"
      fails := fails + 1
    | _, _ => fails := fails + (← expect s!"{n}: strict" false)
  return fails

/-- Prints the strict error and the lenient outcome of every file of the directory in
`JPEG2000_LENIENT_SURVEY` that strict decoding rejects. Information, not a check. -/
def survey : IO Unit := do
  let some dir ← IO.getEnv "JPEG2000_LENIENT_SURVEY" | return
  for f in (← System.FilePath.readDir dir) do
    if ← f.path.isDir then continue
    let d ← IO.FS.readBinFile f.path
    if let .error e := decodeCodestream {} d then
      match decodeCodestreamLenient {} d with
      | .error e' => IO.println s!"  {f.fileName}: strict {e}; lenient {e'}"
      | .ok out => IO.println s!"  {f.fileName}: strict {e}; lenient image, {out.damage.total} damaged: {
          repr ((out.damage.regions.toList.take 3).map (·.region))}"

/-- Runs the suite. -/
def run : IO Nat := do
  survey
  let mut fails := 0
  for nc in [1, 3] do
    fails := fails + (← same s!"base {nc}" {} (baseBytes nc))
    fails := fails + (← same s!"four tiles {nc}" {} (build (four nc)))
    fails := fails + (← same s!"four tiles {nc}, reduced" {} (build (four nc)) 1)
    fails := fails + (← same s!"four tiles {nc}, serial" { tier1BatchSize := 1 } (build (four nc)))
  fails := fails + (← tileCases)
  fails := fails + (← truncation)
  fails := fails + (← blockCase)
  fails := fails + (← fallback)
  fails := fails + (← packedHeaders)
  fails := fails + (← display)
  fails := fails + (← adversarial)
  fails := fails + (← slow)
  let d := build (four 1)
  fails := fails + (← fatal "limit: image area" { maxImageArea := 1023 } d Error.isLimit)
  fails := fails + (← fatal "limit: tiles" { maxTiles := 3 } d Error.isLimit)
  fails := fails + (← fatal "limit: tile-parts" { maxTileParts := 3 } d Error.isLimit)
  fails := fails + (← fatal "limit: coding passes" { maxCodingPasses := 20 } d Error.isLimit)
  fails := fails + (← fatal "limit: decoded bytes" { maxDecodedBytes := 1000 } d Error.isLimit)
  fails := fails + (← fatal "header: no COD" {} (mainOf (Encode.Marker.serializeSIZ (four 1).siz)
    [(four 1).qcdSeg] ++ (four 1).tail) (!·.isLimit))
  fails := fails + (← fatal "header: SIZ without components" {}
    (build { four 1 with siz := { (four 1).siz with components := #[] } }) (!·.isLimit))
  fails := fails + (← fatal "header: no input" {} .empty (!·.isLimit))
  fails := fails + (← corpus)
  return fails

end JPEG2000.Tests.Lenient
