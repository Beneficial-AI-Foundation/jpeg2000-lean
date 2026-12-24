import JPEG2000.Image
import Spec.Decode
import Fuzz.LenientCheck
import Fuzz.MutateLenient
import Fuzz.OpenJPEG

/-!
# Regression streams from the fuzz triage (tasks 9.7, 9.11, 9.24, 9.26, 9.27)

Plan.md §8.6 (fuzzing), §8.7; T.800 Annex H (ROI max-shift), A.6 (COD, COC, QCD, QCC,
POC), B.12.2 (progression volumes), D.6 (bypass), F.3.6 (signals of length one).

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
a progression without the finest resolution, in one tile and in the second of two (group E), bypass
with ROI (group F, alone and with group A), a POC entry with `CEpoc = 0` and a POC in a tile-part header
as well as in the main header (group G), and a main COC before the main COD whose loss leaves more levels
than the QCD has exponents, or a 9/7 component (group D). For these the suite also checks that `Fuzz.knownGroup` names the group, and that it does not when any
one sample of OpenJPEG's output is changed: by 1, or by 2 for the 9/7 component, where the harness
allows a difference of 1.

Every stream is decoded by `decodeCodestream`, `JPEG2000.decode` and `Spec.Decode.decode`, under
the strict and the default limits.

For the lenient mode of the harness (task 9.26) the suite checks on small damaged streams that each
repair has the right name, that S5 holds, and that `Fuzz.Lenient.headerEscape` and `passEscape` report
each count when the limit is one below it. The decoder must refuse the stream under that limit.
A fixed digest of mutated inputs checks that strict campaigns keep their cases.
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

/-! ### Streams for groups D, F and G (task 9.27) -/

/-- Group F: main header of a 4×1 image, 5/3 without decomposition, bypass (style 1), one guard bit,
`ε = 8`, so `Mb = 8`, and ROI shift `s = 8 ≥ Mb` as H.2.2 asks. -/
def bypassRoiHead : ByteArray := ⟨#[
  0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x01,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01, 0xff, 0x52, 0x00,
  0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04, 0x04, 0x01, 0x01, 0xff, 0x5c, 0x00, 0x04, 0x20,
  0x40, 0xff, 0x5e, 0x00, 0x05, 0x00, 0x00, 0x08]⟩

/-- Its tile-part and EOC: samples 10, 200, 37, 90, the first two in the ROI. The block has 15
bit-planes and 43 passes. The bypass Tier-1 encoder of `Tests/Tier1Spec.lean` made it, so its raw
passes start in the fifth bit-plane (D.6). -/
def bypassRoiTail : ByteArray := ⟨#[
  0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3f, 0x00, 0x01, 0xff, 0x93, 0xdf, 0xf8,
  0x60, 0x62, 0x85, 0x0a, 0x14, 0x28, 0x50, 0xa1, 0x42, 0x85, 0x0a, 0x09, 0x6e, 0x13, 0x4a, 0xff,
  0x7f, 0x4a, 0xff, 0x7f, 0x0a, 0xff, 0x7f, 0x0a, 0xff, 0x7f, 0xc2, 0xff, 0x7f, 0xc2, 0xff, 0x7f,
  0x25, 0xff, 0x7f, 0x25, 0xff, 0x7f, 0x15, 0xff, 0x7f, 0x35, 0xff, 0x7f, 0x25, 0xff, 0x7f, 0xff,
  0xd9]⟩

/-- The same with samples 10, 200, 0, 90: the background coefficient −128 also triggers group A. -/
def bypassRoiBlackTail : ByteArray := ⟨#[
  0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3f, 0x00, 0x01, 0xff, 0x93, 0xdf, 0xf8,
  0x60, 0x62, 0x85, 0x0a, 0x14, 0x28, 0x50, 0xa1, 0x42, 0x85, 0x0a, 0x09, 0x6e, 0x13, 0x4a, 0xff,
  0x7f, 0x4a, 0xff, 0x7f, 0x0a, 0xff, 0x7f, 0xc2, 0xff, 0x7f, 0x05, 0xff, 0x7f, 0xc2, 0xff, 0x7f,
  0x05, 0xff, 0x7f, 0x05, 0xff, 0x7f, 0x15, 0xff, 0x7f, 0x15, 0xff, 0x7f, 0x05, 0xff, 0x7f, 0xff,
  0xd9]⟩

/-- A POC of one entry: resolutions `rs` to `re − 1`, one layer, components 0 to `ce − 1`. -/
def pocOf (rs re ce : UInt8) : ByteArray :=
  ⟨#[0xff, 0x5f, 0x00, 0x09, rs, 0x00, 0x00, 0x01, re, ce, 0x00]⟩

/-- A POC of two entries: resolution 1 first, then resolution 0. -/
def pocReversed : ByteArray := ⟨#[
  0xff, 0x5f, 0x00, 0x10, 0x01, 0x00, 0x00, 0x01, 0x02, 0x01, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01,
  0x01, 0x00]⟩

/-- A COC for component 0 with the parameters of `quirkCod`. -/
def quirkCoc : ByteArray := ⟨#[
  0xff, 0x53, 0x00, 0x09, 0x00, 0x00, 0x01, 0x04, 0x04, 0x00, 0x01]⟩

/-- `quirkCod` with `levels` levels and the transform `t` (0 is 9/7, 1 is 5/3). -/
def codOf (levels t : UInt8) : ByteArray := ⟨#[
  0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, levels, 0x04, 0x04, 0x00, t]⟩

/-- The COD has 5 levels, the QCD exponents for 1. The COC before the COD gives the true 1. -/
def cocFewerLevels : ByteArray :=
  quirkHead ++ quirkCoc ++ codOf 5 1 ++ quirkQcd ++ tilePart 0 ++ eoc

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
  /-- The smallest change of one sample that the harness must notice: 2 where OpenJPEG's component is
  9/7, else 1. -/
  step : Int := 1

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
        250, 3, 99, 128, 0, 0, 0, 0, 64, 180, 20, 201, 0, 0, 0, 0]) },
    { name := "bypass-roi", size := 137, bytes := bypassRoiHead ++ bypassRoiTail,
      samples := [10, 200, 37, 90], opj := some ("F", [12, 207, 126, 230]) },
    { name := "bypass-roi-black", size := 137, bytes := bypassRoiHead ++ bypassRoiBlackTail,
      samples := [10, 200, 0, 90], opj := some ("A+F", [12, 207, 126, 128]) },
    { name := "poc-cepoc-0", size := 128, samples := quirkSamples,
      bytes := quirkHead ++ quirkCod ++ quirkQcd ++ pocOf 0 2 0 ++ tilePart 0 ++ eoc,
      opj := some ("E+G", [128, 128, 0, 0, 128, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
    { name := "poc-in-tile-part", size := 146, samples := quirkSamples,
      bytes := quirkHead ++ quirkCod ++ quirkQcd ++ pocReversed ++ tilePart 0 (pocOf 0 2 1) ++ eoc,
      opj := some ("G", [128, 128, 129, 126, 128, 127, 128, 128, 128, 127, 127, 130, 128, 127, 127, 130]) },
    { name := "coc-fewer-levels", size := 128, samples := quirkSamples, bytes := cocFewerLevels,
      opj := some ("D", List.replicate 16 81) },
    { name := "coc-reversible", size := 128, samples := quirkSamples, step := 2,
      bytes := quirkHead ++ quirkCoc ++ codOf 1 0 ++ quirkQcd ++ tilePart 0 ++ eoc,
      opj := some ("D", [0, 211, 32, 112, 0, 160, 54, 44, 255, 18, 92, 78, 125, 145, 34, 168]) } ]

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
  -- what the harness compares with: our samples of the 9/7 component
  let near := c.step != 1
  let base ← if !near then pure theirs else do
    let .ok d := decodeCodestream L (Fuzz.dropEarly h c.bytes) | return 1
    let some k := d.comps[0]? | return 1
    pure ((List.range theirs.length).map fun i => (k.get? i).getD 0)
  if known theirs != some g then
    IO.eprintln s!"fuzz-regressions: {c.name}: group {known theirs}, expected {g}"
    f := f + 1
  for i in [0:theirs.length] do
    if near && known (base.modify i fun v => if v == 0 then 1 else v - 1) != some g then
      IO.eprintln s!"fuzz-regressions: {c.name}: sample {i} may differ by 1"
      f := f + 1
    if let some g := known (base.modify i fun v => if v < c.step then v + c.step else v - c.step) then
      IO.eprintln s!"fuzz-regressions: {c.name}: group {g} although sample {i} differs"
      f := f + 1
  return f

/-- Without the COC the QCD of `cocFewerLevels` has 4 exponents for 16 sub-bands; OpenJPEG has 0 for
the others. -/
def checkExponents : IO Nat := do
  let got := do
    let h ← Header.parse .strict cocFewerLevels
    let h ← Header.parse .strict (Fuzz.dropEarly h cocFewerLevels)
    return (h.defaults.comps.getD 0 default).steps.toList.map fun (e : Marker.StepSize) => e.exponent.toNat
  if let .ok es := got then
    if es == [8, 9, 9, 10] ++ List.replicate 12 0 then
      return 0
  IO.eprintln s!"fuzz-regressions: exponents after a dropped COC: {got.toOption}"
  return 1

/-! ### The lenient mode of the harness (task 9.26) -/

/-- Two 4×4 tiles; `a` and `b` are the tile-parts of tile 0 and tile 1, `main` is added to the main
header and `tail` ends the stream. -/
def twoTiles (a : ByteArray := tilePart 0) (b : ByteArray := tilePart 1) (main : ByteArray := .empty)
    (tail : ByteArray := eoc) : ByteArray :=
  twoTileHead ++ quirkCod ++ quirkQcd ++ main ++ a ++ b ++ tail

/-- A POC for component 1, which does not exist: lenient decoding leaves its tile out. -/
def badPoc : ByteArray := ⟨#[0xff, 0x5f, 0x00, 0x09, 0x00, 0x01, 0x00, 0x01, 0x01, 0x02, 0x00]⟩

/-- The COD of a tile without decomposition. -/
def flatCod : ByteArray := ⟨#[
  0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04, 0x04, 0x00, 0x01]⟩

/-- A PLT with index 0 and one length. -/
def plt : ByteArray := ⟨#[0xff, 0x58, 0x00, 0x04, 0x00, 0x21]⟩

/-- A PPT with index 0 and three empty packet headers; the tile has two packets. -/
def ppt : ByteArray := ⟨#[0xff, 0x61, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00]⟩

/-- Damaged streams and the repairs that lenient decoding reports. -/
def repairs : List (String × ByteArray × List (String × Nat)) :=
  [ ("intact", twoTiles, []),
    ("bad POC", twoTiles (b := tilePart 1 badPoc), [("tile: parameters", 1)]),
    ("flat COD, bad POC", twoTiles (tilePart 0 (flatCod ++ badPoc)) (tilePart 1 (flatCod ++ badPoc)),
      [("tile: parameters", 2)]),
    ("Isot = 9", twoTiles (b := tilePart 9), [("tile-part: Isot", 1)]),
    ("tile-part twice", twoTiles (b := tilePart 1 ++ tilePart 1), [("tile-part: TPsot order", 1)]),
    ("bad COD length", twoTiles (b := tilePart 1 ⟨#[0xff, 0x52, 0x00, 0x03, 0x00]⟩),
      [("tile-part: header", 1)]),
    ("cut in tile 1", twoTiles (b := (tilePart 1).extract 0 40) (tail := .empty),
      [("tile-part: past the end", 1), ("packets: body", 1)]),
    ("no EOC", twoTiles (tail := .empty), [("codestream: no EOC", 1)]),
    ("bytes between tile-parts", twoTiles (b := ⟨#[1, 2]⟩ ++ tilePart 1), [("codestream: no SOT", 1)]),
    ("two PLT", twoTiles (b := tilePart 1 (plt ++ plt)), [("tile: PLT order", 1)]),
    ("two PPT", twoTiles (b := tilePart 1 (ppt ++ ppt)), [("tile: PPT order", 1)]),
    ("long PPT", twoTiles (b := tilePart 1 ppt), [("packets: headers left over", 1)]),
    -- three chunks of one byte for two tile-parts
    ("three PPM chunks", twoTiles (main := ⟨#[0xff, 0x60, 0x00, 0x15, 0x00, 0, 0, 0, 2, 0, 0,
      0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0]⟩), [("codestream: PPM chunks", 1)]) ]

/-- The samples of an image. -/
def allSamples (d : CodestreamImage) : List (List (Option Int)) :=
  d.comps.toList.map fun k => (List.range (k.width * k.height)).map k.get?

/-- The repairs of each stream, S5, and no broken limit. -/
def checkRepairs : IO Nat := do
  let mut f := 0
  for (name, bytes, want) in repairs do
    for L in [Limits.strict, Limits.default] do
      match decodeCodestreamLenient L bytes with
      | .error e =>
        IO.eprintln s!"fuzz-regressions: lenient, {name}: {e}"
        f := f + 1
      | .ok out =>
        let kinds := Fuzz.Lenient.kindCounts out.damage
        if kinds != want then
          IO.eprintln s!"fuzz-regressions: lenient, {name}: {kinds}, expected {want}"
          f := f + 1
        let h := out.image.header
        let bad := Fuzz.Lenient.s5 ((decodeCodestream L bytes).map (hash <| allSamples ·))
              (.ok (hash (allSamples out.image), out.damage.clean))
          <|> Fuzz.Lenient.headerEscape L bytes h <|> Fuzz.Lenient.planeEscape L out.image
          <|> Fuzz.Lenient.passEscape L h bytes
        if let some why := bad then
          IO.eprintln s!"fuzz-regressions: lenient, {name}: {why}"
          f := f + 1
  return f

/-- Each count: the harness and the decoder accept it as the limit, and both refuse one less. -/
def checkCounts : IO Nat := do
  let D := Limits.default
  let mut f := 0
  let long := twoTiles (tilePart 0 (poc 2 ++ plt)) (tilePart 1 (flatCod ++ badPoc)) (main := poc 2)
  -- as in task 9.22: three resolutions are declared, and four are used
  let fallback := twoTiles (b := tilePart 1 (flatCod ++ badPoc))
  let skipped := twoTiles (b := tilePart 9 (plt ++ plt) ++ tilePart 1)
  let cases : List (String × ByteArray × Nat × (Nat → Limits)) :=
    [ ("input bytes", long, long.size, fun n => { D with maxInputBytes := n }),
      ("image side", long, 8, fun n => { D with maxImageSide := n }),
      ("image area", long, 32, fun n => { D with maxImageArea := n }),
      ("tiles", long, 2, fun n => { D with maxTiles := n }),
      ("code-blocks", long, 8, fun n => { D with maxCodeBlocks := n }),
      ("precincts", long, 4, fun n => { D with maxPrecincts := n }),
      ("packets", long, 4, fun n => { D with maxPackets := n }),
      ("decomposition levels", long, 1, fun n => { D with maxDecompLevels := n }),
      ("tile-parts", long, 2, fun n => { D with maxTileParts := n }),
      ("tile-parts", skipped, 3, fun n => { D with maxTileParts := n }),
      ("markers", skipped, 12, fun n => { D with maxMarkerSegments := n }),
      ("POC entries", twoTiles (tilePart 0 (poc 2)) (tilePart 1 (poc 2)) (main := poc 2), 3, fun n => { D with maxPocEntries := n }),
      ("passes of a code-block", twoTiles, 25, fun n => { D with maxPassesPerCodeBlock := n }),
      ("coding passes", twoTiles, 158, fun n => { D with maxCodingPasses := n }) ]
  for (name, bytes, n, limits) in cases do
    let .ok out := decodeCodestreamLenient D bytes
      | IO.eprintln s!"fuzz-regressions: counts, {name}: refused"; f := f + 1
    let h := out.image.header
    let escape := fun L => Fuzz.Lenient.headerEscape L bytes h <|> Fuzz.Lenient.passEscape L h bytes
    if let some why := escape (limits n) then
      IO.eprintln s!"fuzz-regressions: counts, {name}: {why} at the limit"
      f := f + 1
    unless ((escape (limits (n - 1))).getD "").startsWith name do
      IO.eprintln s!"fuzz-regressions: counts, {name}: {escape (limits (n - 1))} below {n}"
      f := f + 1
    if let .error e := decodeCodestreamLenient (limits n) bytes then
      IO.eprintln s!"fuzz-regressions: counts, {name}: {e}"
      f := f + 1
    unless decodeCodestreamLenient (limits (n - 1)) bytes matches .error (.limitExceeded ..) do
      IO.eprintln s!"fuzz-regressions: counts, {name}: the decoder accepts {n} above the limit"
      f := f + 1
  -- 3 is what the headers declare; the code-blocks do not hide the resolutions
  let .ok out := decodeCodestreamLenient D fallback | return f + 1
  let why := Fuzz.Lenient.headerEscape { D with maxCodeBlocks := 3 } fallback out.image.header
  if why != some "tile-component-resolutions 4 > 3" then
    IO.eprintln s!"fuzz-regressions: counts, resolutions after a fallback: {why}"
    f := f + 1
  return f

/-- S5 broken in each way is reported. -/
def checkS5 : IO Nat := do
  let limit : Error := .limitExceeded (.at .marker) .tiles 2 1
  let other : Error := .malformed (.at .marker) "x"
  let bad : List (Except Error UInt64 × Except Error (UInt64 × Bool)) :=
    [ (.ok 1, .ok (2, true)), (.ok 1, .ok (1, false)), (.ok 1, .error other),
      (.error limit, .ok (1, false)), (.error other, .ok (1, true)) ]
  let good : List (Except Error UInt64 × Except Error (UInt64 × Bool)) :=
    [ (.ok 1, .ok (1, true)), (.error other, .ok (1, false)), (.error limit, .error other) ]
  if bad.all (fun (a, b) => (Fuzz.Lenient.s5 a b).isSome) &&
      good.all (fun (a, b) => (Fuzz.Lenient.s5 a b).isNone) then return 0
  IO.eprintln "fuzz-regressions: s5"
  return 1

/-- The mutations of strict campaigns do not change: a digest of 300 mutated inputs. -/
def checkStrictCases : IO Nat := do
  let mut d : UInt64 := 0
  for i in [0:300] do
    let ((desc, out), _) := Id.run ((Fuzz.mutate twoTiles cocBeforeCod).run (Fuzz.Rng.ofCase 700 i))
    d := mixHash d (mixHash (hash desc) (hash out))
  if d == 8933440582054865405 then return 0
  IO.eprintln s!"fuzz-regressions: the cases of strict campaigns changed ({d})"
  return 1

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := (← checkRepairs) + (← checkCounts) + (← checkS5) + (← checkStrictCases) +
    (← checkExponents)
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
