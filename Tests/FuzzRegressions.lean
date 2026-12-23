import JPEG2000.Image
import Spec.Decode

/-!
# Regression streams from the fuzz triage (tasks 9.7, 9.11)

Plan.md §8.6 (fuzzing), §8.7; T.800 Annex H (ROI max-shift), A.6.1 and A.6.2 (COD, COC).

`docs/fuzz-findings.md` explains why we and `opj_decompress` 2.5.3 disagree on some streams.
Two of the causes also affect conforming streams, and the page prints one small stream for each.
Both were made with our own encoder and are repeated here as bytes, so the suite needs no file:

* **ROI threshold** (group A, 93 bytes): a background coefficient of magnitude `128 = 2^(s−1)`
  with ROI shift `s = 8`. We keep it and return the encoded black pixel; OpenJPEG takes it for
  ROI and returns 128.
* **COC before COD** (group D, 100 bytes): the main COC holds the true code-block style and
  stands before the main COD. We let the COC win whatever the order; OpenJPEG rejects the
  stream. With the two segments swapped both decoders return the encoded samples.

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

/-- The regression streams. -/
def cases : List Case :=
  [ { name := "roi-threshold", size := 93, bytes := roiThreshold, samples := [0] },
    { name := "coc-before-cod", size := 100, bytes := cocBeforeCod, samples := [10, 200, 37, 90] },
    { name := "cod-before-coc", size := 100, bytes := codBeforeCoc, samples := [10, 200, 37, 90] } ]

/-- Compares one decoder's result with the expected samples; returns the number of failures. -/
def check (what : String) (want : List Int) (got : Except Error (List (Option Int))) : IO Nat := do
  match got with
  | .ok s =>
    if s == want.map some then return 0
    IO.eprintln s!"fuzz-regressions: {what}: got {s}, expected {want}"
  | .error e => IO.eprintln s!"fuzz-regressions: {what}: rejected: {e}"
  return 1

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  for c in cases do
    if c.bytes.size != c.size then
      IO.eprintln s!"fuzz-regressions: {c.name}: {c.bytes.size} bytes, expected {c.size}"
      f := f + 1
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
