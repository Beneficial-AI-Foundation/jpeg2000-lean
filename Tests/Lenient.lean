import JPEG2000.Lenient
import Tests.Adversarial
import Tests.Decode

/-!
# Lenient decoding (task 9.3; Plan.md §4 S5, §12)

* valid streams, encoder-made and from the corpus: the strict image and an empty report;
* one corrupt tile among four, in its packets, its tile-part header and its `Psot`: the other
  tiles keep their samples, and the report names the tile;
* every truncation of a four-tile stream and of a JP2 file after its headers;
* a corrupt code-block in a packet store;
* limit violations and main-header errors stay errors.

Streams are built from the records of `Tests/Adversarial.lean`. The checks compare against
strict decodes of the undamaged stream, which `Tests/Decode.lean` compares with OpenJPEG.
-/

namespace JPEG2000.Tests.Lenient

open JPEG2000 JPEG2000.Marker JPEG2000.Header
open JPEG2000.Lenient (Region Damage)
open JPEG2000.Tests.Adversarial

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
