import JPEG2000.Image
import Spec.Decode
import Fuzz.OpenJPEG

/-!
# Regression streams from the fuzz triage (tasks 9.7, 9.11, 9.24)

Plan.md §8.6 (fuzzing), §8.7; T.800 Annex H (ROI max-shift), A.6 (COD, COC, QCD, QCC,
POC), B.12.2 (progression volumes), F.3.6 (signals of length one).

`docs/fuzz-findings.md` explains why we and `opj_decompress` 2.5.3 disagree on some streams.
Two of the causes also affect conforming streams, and the page prints one small stream for each.
Both were made with our own encoder and are repeated here as bytes, so the suite needs no file:

* **ROI threshold** (group A, 93 bytes): a background coefficient of magnitude `128 = 2^(s−1)`
  with ROI shift `s = 8`. We keep it and return the encoded black pixel; OpenJPEG takes it for
  ROI and returns 128.
* **COC before COD** (group D, 100 bytes): the main COC holds the true code-block style and
  stands before the main COD. We let the COC win whatever the order; OpenJPEG rejects the
  stream. With the two segments swapped both decoders return the encoded samples.

The other streams come with the samples that `opj_decompress` 2.5.3 gives for them: one lone odd
sample (group C), a main QCC before the main QCD and a main POC before the main COD (group D), and
a progression without the finest resolution, in one tile and in the second of two (group E). For
these the suite also checks that `Fuzz.knownGroup` names the group, and that it does not when any
one sample of OpenJPEG's output is changed.

Every stream is decoded by `decodeCodestream`, `JPEG2000.decode` and `Spec.Decode.decode`, under
the strict and the default limits.
-/

namespace JPEG2000.Tests.FuzzRegressions

open JPEG2000

/-- SOC, SIZ, COD, QCD and RGN (`s = 8`) of the 1×1 ROI stream, then its only tile-part and EOC
(`docs/fuzz-findings.md`, group A). -/
def roiThreshold : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01, 0xff, 0x52, 0x00,
  0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04, 0x04, 0x00, 0x01, 0xff, 0x5c, 0x00, 0x04, 0x20,
  0x40, 0xff, 0x5e, 0x00, 0x05, 0x00, 0x00, 0x08, 0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x13, 0x00, 0x01, 0xff, 0x93, 0xc0, 0x3f, 0x00, 0x10, 0x07, 0xff, 0xd9]⟩

/-- SOC and SIZ of the 4×1 stream of group D. -/
def cocHead : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01]⟩

/-- Its COC: component 0, style 0 (the style the data was coded with). -/
def cocSegment : ByteArray := ⟨#[
  0xff, 0x53, 0x00, 0x09, 0x00, 0x00, 0x00, 0x04, 0x04, 0x00, 0x01]⟩

/-- Its COD: style 4 (terminate every pass), which the COC overrides. -/
def codSegment : ByteArray := ⟨#[
  0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04, 0x04, 0x04, 0x01]⟩

/-- Its QCD, the only tile-part and EOC. -/
def cocTail : ByteArray := ⟨#[
  0xff, 0x5c, 0x00, 0x04, 0x40, 0x40, 0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x16,
  0x00, 0x01, 0xff, 0x93, 0xcf, 0xb4, 0x14, 0x09, 0xda, 0xe0, 0xf9, 0x6b, 0xff, 0xd9]⟩

/-- The stream of group D: COC before COD. -/
def cocBeforeCod : ByteArray := cocHead ++ cocSegment ++ codSegment ++ cocTail

/-- The same stream with the two marker segments in the usual order. -/
def codBeforeCoc : ByteArray := cocHead ++ codSegment ++ cocSegment ++ cocTail

/-! ### Streams for the emulation of OpenJPEG (task 9.24)

One 4×4 image from our encoder (5/3, one level), whose header segments are put together in
different ways, and one 1×1 image. -/

/-- Group C: SIZ gives the only sample the odd position 1, so the horizontal high-pass band holds
it alone. Its coefficient is −27. -/
def loneOddSample : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01, 0xff, 0x52, 0x00,
  0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x04, 0x04, 0x00, 0x01, 0xff, 0x5c, 0x00, 0x07, 0x40,
  0x40, 0x40, 0x40, 0x40, 0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x13, 0x00, 0x01,
  0xff, 0x93, 0xc3, 0xe7, 0x04, 0x08, 0x1f, 0xff, 0xd9]⟩

/-- SOC and SIZ of the 4×4 image. -/
def quirkHead : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x04,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x04,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01]⟩

/-- SOC and SIZ of an 8×4 image of two 4×4 tiles. -/
def twoTileHead : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x04,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x04,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01]⟩

/-- Its COD: one layer, one level, 64×64 code-blocks, 5/3. -/
def quirkCod : ByteArray := ⟨#[
  0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x04, 0x04, 0x00, 0x01]⟩

/-- Its QCD. -/
def quirkQcd : ByteArray := ⟨#[
  0xff, 0x5c, 0x00, 0x07, 0x40, 0x40, 0x48, 0x48, 0x50]⟩

/-- A QCD whose exponents are one too large. -/
def wrongQcd : ByteArray := ⟨#[
  0xff, 0x5c, 0x00, 0x07, 0x40, 0x48, 0x50, 0x50, 0x58]⟩

/-- The parameters of `quirkQcd` as a QCC for component 0. -/
def quirkQcc : ByteArray := ⟨#[
  0xff, 0x5d, 0x00, 0x08, 0x00, 0x40, 0x40, 0x48, 0x48, 0x50]⟩

/-- A POC that covers resolutions 0 to `re − 1`. -/
def poc (re : UInt8) : ByteArray :=
  ⟨#[0xff, 0x5f, 0x00, 0x09, 0x00, 0x00, 0x00, 0x01, re, 0x01, 0x00]⟩

/-- The only tile-part of tile `t`, with `extra` in its header. -/
def tilePart (t : UInt8) (extra : ByteArray := .empty) : ByteArray :=
  ⟨#[0xff, 0x90, 0x00, 0x0a, 0x00, t, 0x00, 0x00, 0x00, 47 + extra.size.toUInt8, 0x00, 0x01]⟩ ++
    extra ++ ⟨#[
  0xff, 0x93, 0xc7, 0xd4, 0x08, 0x06, 0x38, 0x73, 0x52, 0xcf, 0xc0, 0x1a, 0x1f, 0x50, 0x2c, 0xfc,
  0xc1, 0x80, 0x04, 0xbc, 0xd3, 0xb2, 0x7f, 0x87, 0x06, 0xb8, 0x21, 0x1c, 0xef, 0x0b, 0x6f, 0x6f,
  0xe2, 0x4c, 0xd7]⟩

/-- EOC. -/
def eoc : ByteArray := ⟨#[0xff, 0xd9]⟩

/-- The samples of the 4×4 image. -/
def quirkSamples : List Int := [10, 200, 37, 90, 11, 150, 60, 7, 250, 3, 99, 128, 64, 180, 20, 201]

/-- One regression stream and the samples of its only component. -/
structure Case where
  /-- Name printed on failure. -/
  name : String
  /-- Length printed in `docs/fuzz-findings.md`. -/
  size : Nat
  /-- The codestream. -/
  bytes : ByteArray
  /-- Expected samples, row-major. -/
  samples : List Int
  /-- The group of `docs/fuzz-findings.md` and the samples `opj_decompress` 2.5.3 gives, where it
  accepts the stream and disagrees with us. -/
  opj : Option (String × List Int) := none

/-- The regression streams. -/
def cases : List Case :=
  [ { name := "roi-threshold", size := 93, bytes := roiThreshold, samples := [0],
      opj := some ("A", [128]) },
    { name := "coc-before-cod", size := 100, bytes := cocBeforeCod, samples := [10, 200, 37, 90] },
    { name := "cod-before-coc", size := 100, bytes := codBeforeCoc, samples := [10, 200, 37, 90] },
    { name := "lone-odd-sample", size := 89, bytes := loneOddSample, samples := [114],
      opj := some ("C", [115]) },
    { name := "qcc-before-qcd", size := 127, samples := quirkSamples,
      bytes := quirkHead ++ quirkCod ++ quirkQcc ++ wrongQcd ++ tilePart 0 ++ eoc,
      opj := some ("D", [0, 255, 0, 53, 0, 174, 0, 0, 255, 0, 68, 128, 1, 233, 0, 255]) },
    { name := "poc-before-cod", size := 128, samples := quirkSamples,
      bytes := quirkHead ++ poc 2 ++ quirkCod ++ quirkQcd ++ tilePart 0 ++ eoc,
      opj := some ("D+E", [128, 128, 0, 0, 128, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
    { name := "no-finest-resolution", size := 128,
      samples := [68, 80, 93, 93, 105, 93, 82, 82, 142, 107, 72, 72, 142, 107, 72, 72],
      bytes := quirkHead ++ quirkCod ++ quirkQcd ++ poc 1 ++ tilePart 0 ++ eoc,
      opj := some ("E", [68, 93, 0, 0, 142, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
    -- the small image of tile 1 lands on tile 0, which was decoded before
    { name := "no-finest-resolution-tile-1", size := 175,
      samples := [10, 200, 37, 90, 68, 80, 93, 93, 11, 150, 60, 7, 105, 93, 82, 82] ++
        [250, 3, 99, 128, 142, 107, 72, 72, 64, 180, 20, 201, 142, 107, 72, 72],
      bytes := twoTileHead ++ quirkCod ++ quirkQcd ++ tilePart 0 ++ tilePart 1 (poc 1) ++ eoc,
      opj := some ("E", [10, 200, 68, 93, 0, 0, 0, 0, 11, 150, 142, 72, 0, 0, 0, 0,
        250, 3, 99, 128, 0, 0, 0, 0, 64, 180, 20, 201, 0, 0, 0, 0]) } ]

/-- Compares one decoder's result with the expected samples; returns the number of failures. -/
def check (what : String) (want : List Int) (got : Except Error (List (Option Int))) : IO Nat := do
  match got with
  | .ok s =>
    if s == want.map some then return 0
    IO.eprintln s!"fuzz-regressions: {what}: got {s}, expected {want}"
  | .error e => IO.eprintln s!"fuzz-regressions: {what}: rejected: {e}"
  return 1

/-- The harness recognises OpenJPEG's output `theirs` as group `g`, and does not when one sample of
it is changed; returns the number of failures. -/
def checkKnown (c : Case) (g : String) (theirs : List Int) : IO Nat := do
  let L := Limits.default
  let .ok d := decodeCodestream L c.bytes | return 1
  let .ok h := Header.parse L c.bytes | return 1
  let k := d.comps.getD 0 default
  let pgx := fun (xs : List Int) => Fuzz.pgxOf k.signed k.depth k.width k.height (xs[·]?)
  let known := fun xs => Fuzz.knownGroup L h c.bytes (fun _ => true) #[pgx c.samples] #[pgx xs]
  let mut f := 0
  if known theirs != some g then
    IO.eprintln s!"fuzz-regressions: {c.name}: group {known theirs}, expected {g}"
    f := f + 1
  for i in [0:theirs.length] do
    if let some g := known (theirs.modify i fun v => if v == 0 then 1 else v - 1) then
      IO.eprintln s!"fuzz-regressions: {c.name}: group {g} although sample {i} differs"
      f := f + 1
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  for c in cases do
    if c.bytes.size != c.size then
      IO.eprintln s!"fuzz-regressions: {c.name}: {c.bytes.size} bytes, expected {c.size}"
      f := f + 1
    if let some (g, theirs) := c.opj then f := f + (← checkKnown c g theirs)
    let idx := List.range c.samples.length
    for (lim, L) in [("strict", Limits.strict), ("default", Limits.default)] do
      let raw := do
        let d ← decodeCodestream L c.bytes
        match d.comps with
        | #[k] => pure (if k.width * k.height == c.samples.length then idx.map k.get? else [])
        | _ => pure []
      f := f + (← check s!"{c.name}, decodeCodestream, {lim}" c.samples raw)
      let img := do
        let d ← decode L c.bytes
        match d.channels with
        | #[k] => pure (if d.width * d.height == c.samples.length then idx.map k.get? else [])
        | _ => pure []
      f := f + (← check s!"{c.name}, decode, {lim}" c.samples img)
      let spec := do
        let d ← Spec.Decode.decode L c.bytes
        match d.comps with
        | #[k] => pure (k.samples.toList.map fun s => some s.value)
        | _ => pure []
      f := f + (← check s!"{c.name}, Spec.decode, {lim}" c.samples spec)
  return f

end JPEG2000.Tests.FuzzRegressions
