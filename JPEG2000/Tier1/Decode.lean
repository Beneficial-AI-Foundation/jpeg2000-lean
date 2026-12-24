import JPEG2000.Error
import JPEG2000.Bytes
import JPEG2000.MQ
import JPEG2000.Tier1.Tables

/-!
# Fast Tier-1 code-block decoder, plain mode (T.800 Annex D)

Plan.md §4 (C3), §5.2 "Tier-1 / EBCOT", §6 items 1–4. Task 3.4a.

The production decoder of one code-block in the plain code-block style (all six flags of
Table A.19 clear), on top of the fast MQ decoder `JPEG2000.MQ` (Annex C). It computes the same
coefficients as the reference decoder `Spec.Tier1.decodeValues` (task 3.2); the equivalence
theorem C3 (task 3.6) is a simulation between the state here and `Spec.Tier1.DecState`, so
the control structure deliberately follows the spec pass by pass and step by step:

| T.800 | spec (`Spec.Tier1`) | here |
|---|---|---|
| D.1 scan | `scanOrder`, `stripeColumns` | `scanSpans` → `spanStripes` → `stripeLoop` (proved equal to `scanBlock`) |
| D.3.1 + D.3.2 | `sigPropStep`, `zeroCode`, `becomeSignificant`, `decodeSign` | `spStep`, `zeroCode`, `becomeSig` |
| D.3.3 | `magRefStep` | `mrStep` |
| D.3.4 | `cleanupColumn`, `cleanupStep`, `runLengthColumn`, `clearVisited` | `cuCol`, `cuStep`, `clearVis` |
| D.2 | `passKind`, `passPlane`, `runPass`, `decodePasses` | `passKind`, `passPlane`, `runPass`, `runPasses` |
| D.7, D.4 | `DecState.init` (one `INITDEC`, Table D.7 states) | `MQ.Dec.init … MQ.tier1Contexts` |

## Data layout (Plan §6 items 1–4)

* **Flag words.** One `UInt32` per coefficient (`JPEG2000.Tier1.Tables` documents the layout
  bit by bit): own significance, sign, visited, refined bits plus the significance bits of
  all eight neighbours and the sign bits of the four horizontal/vertical ones, so every
  context is one table read (`zcCtx`, `scEntry`, `mrCtxOf`). The neighbour bits are written
  into the eight neighbours whenever a coefficient becomes significant (`becomeSig`), which is
  the only event that changes them.
* **Border.** Flags and magnitudes live in `(w + 2) × (h + 2)` arrays (row stride `w + 2`)
  with a one-coefficient border, as OpenJPEG: interior `(x, y)` is index
  `(y + 1)(w + 2) + x + 1`, so the eight neighbours are always in the array and there are no
  edge branches. Border words are written (neighbour bits) but never coded: they stay
  insignificant, which is the "outside the code-block is insignificant" rule of Annex D.
* **Accesses** are `fget`/`fset`: one `i < size` comparison, then an unchecked array access
  (`Array` reads/writes with a proof). Out-of-range indices (impossible: every index is
  interior or a neighbour of an interior position) read `0` / write nothing.
* **Magnitudes** are `UInt32` at the spec's `2^p` scale (bit-plane `p` adds `2^p`; no
  reconstruction midpoint): `K ≤ 31` coded bit-planes are required (else `unsupported`, as
  OpenJPEG), so magnitudes stay below `2^31` and the output is an `Int32` `Plane`
  (sign · magnitude). No `Nat` power or shift on the hot path (`one = 1 <<< p` in `UInt32`).
* **Zero-column skipping.** In the significance propagation and magnitude refinement
  passes, a full stripe column (four rows) whose four flag words have nothing to code
  (`spSkip`, `mrSkip`) is skipped. The flag test stops at the first disqualifying word.
  In the cleanup pass eligible columns take the run-length path of D.3.4.
* **In-place updates.** The state `St` (MQ registers, flags, magnitudes) is destructured
  before each update and rebuilt after, so every array stays unique and is updated in place.

## Decoded bits per coefficient (for dequantisation, Annex E)

E.1.1.2 reconstructs a non-zero index as `(q ± r·2^(Mb − Nb(u,v)))·Δ`, so the dequantiser
needs `Nb(u, v)`, i.e. the spec's `lsbPlane`. It is not stored per coefficient: after the
last decoded pass `n − 1` (plane `p = passPlane K (n − 1)`), every significant coefficient
has `lsbPlane = p`, except when that pass is a significance propagation pass, where those not
coded in it (`VIS` clear) still have `lsbPlane = p + 1`. `CodeBlockOut` keeps the final flag
words and the pass count, and `CodeBlockOut.lsbPlane` recomputes it (this is what OpenJPEG
does implicitly with its pass count). The test suite checks it against the spec's field.
-/

namespace JPEG2000.Tier1

open JPEG2000 JPEG2000.Bytes
open JPEG2000.Tier2.Geometry (Band)

/-! ## Checked array access -/

/-- Word `i` of `a`, `0` out of range (one comparison, then an unchecked read). -/
@[inline] def fget (a : Array UInt32) (i : Nat) : UInt32 := if h : i < a.size then a[i] else 0

/-- Overwrite word `i` of `a` (no-op out of range; in place when `a` is unique). -/
@[inline] def fset (a : Array UInt32) (i : Nat) (v : UInt32) : Array UInt32 :=
  if h : i < a.size then a.set i v h else a

/-- OR the mask `m` into word `i` of `a`. -/
@[inline] def fadd (a : Array UInt32) (i : Nat) (m : UInt32) : Array UInt32 :=
  fset a i (fget a i ||| m)

/-! ## State and geometry -/

/-- Per-block constants: width, height, row stride `w + 2` of the bordered arrays, and the
zero-coding table of the block's orientation. -/
structure Geo where
  /-- Width in coefficients. -/
  w : Nat
  /-- Height in coefficients. -/
  h : Nat
  /-- Row stride of the bordered arrays, `w + 2`. -/
  st : Nat
  /-- Zero-coding table (Table D.1 column of the orientation). -/
  zc : ByteArray
  /-- It has 256 entries. -/
  hzc : zc.size = 256

/-- The decoder state: MQ decoder (with its 19 contexts), bordered flag words and bordered
magnitudes (both `(w + 2) · (h + 2)` words). -/
structure St where
  /-- MQ decoder registers and contexts. -/
  mq : MQ.Dec
  /-- Flag words (layout in `JPEG2000.Tier1.Tables`). -/
  flags : Array UInt32
  /-- Magnitudes at the `2^p` scale. -/
  mags : Array UInt32

/-! ## Coding primitives (D.3.1, D.3.2) -/

/-- A coefficient becomes significant at the plane whose bit value is `one`: decode its sign
(D.3.2: sign context and `XORbit` from `scEntry`, sign = decision XOR `XORbit`), set `SIG`,
`NEG`, `VIS := vis`, add `one` to the magnitude, and publish the new significance (and sign)
into the eight neighbours' flag words. Spec: `Spec.Tier1.becomeSignificant`. -/
@[inline] def becomeSig (g : Geo) (one : UInt32) (vis : Bool) (s : St) (i : Nat) : St :=
  let ⟨mq, fl, mags⟩ := s
  let f := fget fl i
  let e := scEntry f
  let (b, mq) := mq.decode (e >>> 1).toNat
  let neg := b != (e &&& 1 != 0)
  let st := g.st
  let own := (f &&& ~~~VIS) ||| SIG ||| (if neg then NEG else 0) ||| (if vis then VIS else 0)
  let fl := fset fl i own
  let fl := fadd fl (i - st - 1) SIG_SE
  let fl := fadd fl (i - st) (if neg then SIG_S ||| NEG_S else SIG_S)
  let fl := fadd fl (i - st + 1) SIG_SW
  let fl := fadd fl (i - 1) (if neg then SIG_E ||| NEG_E else SIG_E)
  let fl := fadd fl (i + 1) (if neg then SIG_W ||| NEG_W else SIG_W)
  let fl := fadd fl (i + st - 1) SIG_NE
  let fl := fadd fl (i + st) (if neg then SIG_N ||| NEG_N else SIG_N)
  let fl := fadd fl (i + st + 1) SIG_NW
  let mags := fset mags i (fget mags i + one)
  ⟨mq, fl, mags⟩

/-- Zero coding of index `i` (D.3.1, also used by cleanup): one decision in the Table D.1
context; on `1` the coefficient becomes significant. `visited` becomes `vis`; when `vis` is
false the `VIS` bit is already clear (both callers code only unvisited coefficients), so
nothing is written. Spec: `Spec.Tier1.zeroCode`. -/
@[inline] def zeroCode (g : Geo) (one : UInt32) (vis : Bool) (s : St) (i : Nat) : St :=
  let ⟨mq, fl, mags⟩ := s
  let f := fget fl i
  let (b, mq) := mq.decode (zcCtx g.zc g.hzc f)
  if b then becomeSig g one vis ⟨mq, fl, mags⟩ i
  else if vis then ⟨mq, fset fl i (f ||| VIS), mags⟩
  else ⟨mq, fl, mags⟩

/-! ## D.1 — scan -/

/-- The rows of one stripe column with the state passed as its three components (so that the
compiled loop carries them in registers and allocates no `St` per coefficient): `k`
coefficients from index `i` downwards (step `st`). -/
@[specialize] def colRowsU (step : St → Nat → St) (st : Nat) :
    Nat → MQ.Dec → Array UInt32 → Array UInt32 → Nat → St
  | 0, mq, fl, mags, _ => ⟨mq, fl, mags⟩
  | k + 1, mq, fl, mags, i =>
    match step ⟨mq, fl, mags⟩ i with
    | ⟨mq, fl, mags⟩ => colRowsU step st k mq fl mags (i + st)

/-- The rows of one stripe column: `step` on `k` coefficients from index `i` downwards (step
`st`), i.e. `step (… (step s i) …) (i + (k − 1)·st)`. -/
@[inline] def colRows (step : St → Nat → St) (st : Nat) (k : Nat) (s : St) (i : Nat) : St :=
  let ⟨mq, fl, mags⟩ := s
  colRowsU step st k mq fl mags i

/-- The columns of one stripe: `k` columns from index `i` rightwards, each with `rows` rows,
handled by `col s i rows`. -/
@[specialize] def scanCols (col : St → Nat → Nat → St) (rows : Nat) : Nat → St → Nat → St
  | 0, s, _ => s
  | k + 1, s, i => scanCols col rows k (col s i rows) (i + 1)

/-- `k` stripes starting at row `y0`: each has `min 4 (h − y0)` rows. -/
@[specialize] def scanStripes (col : St → Nat → Nat → St) (g : Geo) : Nat → St → Nat → St
  | 0, s, _ => s
  | k + 1, s, y0 =>
    let s := scanCols col (min 4 (g.h - y0)) g.w s ((y0 + 1) * g.st + 1)
    scanStripes col g k s (y0 + 4)

/-- D.1: run `col` on every stripe column of the block in scan order (`⌈h/4⌉` stripes from
the top, columns from the left). Spec: `Spec.Tier1.stripeColumns`. -/
@[inline] def scanBlock (col : St → Nat → Nat → St) (g : Geo) (s : St) : St :=
  scanStripes col g ((g.h + 3) / 4) s 0

/-- Rows left for ordinary coefficient coding after the pass-specific column prefix
(zero-column skip or cleanup run-length decision). -/
structure RowSpan where
  /-- Number of rows to code. -/
  count : Nat
  /-- Bordered index of the first such row. -/
  index : Nat
  /-- Decoder after the prefix. -/
  state : St

/-- Reference interpretation of the column prefix followed by its row scan. -/
@[inline] def spanColumn (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (st : Nat) (s : St) (i rows : Nat) : St :=
  let r := start s i rows
  colRows step st r.count r.state r.index

/-- Scan the pending rows, then the remaining columns of this stripe. The next column
and current row have independent cursors. Both backedges pass the decoder fields
separately so the specialized loop only returns a state at the end of the stripe. -/
@[specialize] def stripeLoop (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (st rows cols top pending i : Nat) (mq : MQ.Dec) (fl mags : Array UInt32) : St :=
  match pending with
  | n + 1 =>
    match step ⟨mq, fl, mags⟩ i with
    | ⟨mq, fl, mags⟩ => stripeLoop start step st rows cols top n (i + st) mq fl mags
  | 0 =>
    match cols with
    | 0 => ⟨mq, fl, mags⟩
    | k + 1 =>
      match start ⟨mq, fl, mags⟩ top rows with
      | ⟨n, j, ⟨mq, fl, mags⟩⟩ =>
        stripeLoop start step st rows k (top + 1) n j mq fl mags
termination_by (cols, pending)

/-- Stripes in D.1 order, using the fused row/column kernel for each. -/
@[specialize] def spanStripes (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (g : Geo) : Nat → St → Nat → St
  | 0, s, _ => s
  | k + 1, ⟨mq, fl, mags⟩, y =>
    let s := stripeLoop start step g.st (min 4 (g.h - y)) g.w ((y + 1) * g.st + 1)
      0 0 mq fl mags
    spanStripes start step g k s (y + 4)

/-- Compact production scan for a pass specified by its column prefix and single-row step. -/
@[inline] def scanSpans (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (g : Geo) (s : St) : St :=
  spanStripes start step g ((g.h + 3) / 4) s 0

section fused

variable (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)

private theorem stripeLoop_eq (st rows cols top n i : Nat) (s : St) :
    stripeLoop start step st rows cols top n i s.mq s.flags s.mags =
      scanCols (spanColumn start step st) rows cols
        (colRows step st n s i) top := by
  cases n with
  | succ n =>
    rw [stripeLoop]
    change _ = scanCols _ _ _ (colRows step st n (step s i) (i + st)) _
    exact stripeLoop_eq st rows cols top n (i + st) (step s i)
  | zero =>
    rw [stripeLoop.eq_def]
    cases cols with
    | zero => rfl
    | succ k =>
      rw [scanCols]
      let r := start s top rows
      exact stripeLoop_eq st rows k (top + 1) r.count r.index r.state
termination_by (cols, n)

private theorem spanStripes_eq (g : Geo) (k : Nat) (s : St) (y : Nat) :
    spanStripes start step g k s y =
      scanStripes (spanColumn start step g.st) g k s y := by
  induction k generalizing s y with
  | zero => rfl
  | succ k ih =>
    simp only [spanStripes, scanStripes, ih, stripeLoop_eq]
    rfl

/-- D.1. The fused scan returns the entire original state for every geometry, prefix
and row operation, including zero extents and a short final stripe. -/
theorem scanSpans_eq_scanBlock (g : Geo) (s : St) :
    scanSpans start step g s = scanBlock (spanColumn start step g.st) g s :=
  spanStripes_eq start step g _ s 0

end fused

/-- A skipped column has no pending rows. Other columns start at their top row. -/
@[inline] def skipSpan (skip : St → Nat → Nat → Bool) (s : St) (i rows : Nat) : RowSpan :=
  ⟨if skip s i rows then 0 else rows, i, s⟩

/-- Logical column action for a pass with a zero-column skip. -/
@[inline] def skipColumn (skip : St → Nat → Nat → Bool) (step : St → Nat → St)
    (g : Geo) (t : St) (i rows : Nat) : St :=
  if skip t i rows then t else colRows step g.st rows t i

/-- A nested scan with a matching column prefix. Retaining the original named column
lets the reader and storage proofs follow the actual skip and run-length decisions. -/
@[inline] def scanPass (col : St → Nat → Nat → St) (start : St → Nat → Nat → RowSpan)
    (step : St → Nat → St) (g : Geo) (_ : col = spanColumn start step g.st) (s : St) : St :=
  scanBlock col g s

@[inline] private def scanPassFast (col : St → Nat → Nat → St) (start : St → Nat → Nat → RowSpan)
    (step : St → Nat → St) (g : Geo) (_ : col = spanColumn start step g.st) (s : St) : St :=
  scanSpans start step g s

/-- The compiler replaces the nested production scan with the proved register-carrying loop. -/
@[csimp] theorem scanPass_eq_fast : @scanPass = @scanPassFast := by
  funext col start step g h s
  rw [scanPass, scanPassFast, scanSpans_eq_scanBlock, h]

/-- Run the fused scan with the same skipped columns as the named pass. -/
@[inline] def scanSkipping (col : St → Nat → Nat → St) (skip : St → Nat → Nat → Bool)
    (step : St → Nat → St) (g : Geo) (h : col = skipColumn skip step g) (s : St) : St :=
  scanPass col (skipSpan skip) step g (by
    rw [h]
    funext t i rows
    cases e : skip t i rows <;> simp [skipColumn, spanColumn, skipSpan, e, colRows, colRowsU]) s

/-- OR of the four flag words of a full stripe column at `i`. -/
@[inline] def colOr (g : Geo) (fl : Array UInt32) (i : Nat) : UInt32 :=
  fget fl i ||| fget fl (i + g.st) ||| fget fl (i + 2 * g.st) ||| fget fl (i + 3 * g.st)

/-- Read down a full column until a flag rules out the skip or run-length path. -/
@[inline] def colClear (g : Geo) (fl : Array UInt32) (i : Nat) (mask : UInt32) : Bool :=
  fget fl i &&& mask == 0 && fget fl (i + g.st) &&& mask == 0 &&
    fget fl (i + 2 * g.st) &&& mask == 0 && fget fl (i + 3 * g.st) &&& mask == 0

/-! ## D.3.1 — significance propagation pass -/

/-- One step: a coefficient not significant with a significant neighbour is zero-coded and
marked visited. Spec: `Spec.Tier1.sigPropStep`. -/
@[inline] def spStep (g : Geo) (one : UInt32) (s : St) (i : Nat) : St :=
  let f := fget s.flags i
  if f &&& SIG == 0 && f &&& SIG_NBRS != 0 then zeroCode g one true s i else s

/-- A full column with no significant neighbour anywhere codes nothing in this pass (a
coefficient with no significant neighbour is skipped, and since none is coded no flag word of
the column changes). -/
@[inline] def spSkip (g : Geo) (s : St) (i rows : Nat) : Bool :=
  rows == 4 && colClear g s.flags i SIG_NBRS

/-- One stripe column of the significance propagation pass. -/
@[inline] def spCol (g : Geo) (one : UInt32) (s : St) (i rows : Nat) : St :=
  if spSkip g s i rows then s else colRows (spStep g one) g.st rows s i

/-- The significance propagation pass at the plane of bit value `one` (D.3.1). -/
def sigPropPass (g : Geo) (one : UInt32) (s : St) : St :=
  scanSkipping (spCol g one) (spSkip g) (spStep g one) g rfl s

/-! ## D.3.3 — magnitude refinement pass -/

/-- One step: a coefficient significant and not visited decodes one magnitude bit in the
Table D.4 context and is marked refined. Spec: `Spec.Tier1.magRefStep`. -/
@[inline] def mrStep (one : UInt32) (s : St) (i : Nat) : St :=
  let f := fget s.flags i
  if f &&& SIG != 0 && f &&& VIS == 0 then
    let ⟨mq, fl, mags⟩ := s
    let (b, mq) := mq.decode (mrCtxOf f)
    let mags := if b then fset mags i (fget mags i + one) else mags
    ⟨mq, fset fl i (f ||| REF), mags⟩
  else s

/-- A full column with no significant coefficient refines nothing. -/
@[inline] def mrSkip (g : Geo) (s : St) (i rows : Nat) : Bool :=
  rows == 4 && colClear g s.flags i SIG

/-- One stripe column of the magnitude refinement pass. -/
@[inline] def mrCol (g : Geo) (one : UInt32) (s : St) (i rows : Nat) : St :=
  if mrSkip g s i rows then s else colRows (mrStep one) g.st rows s i

/-- The magnitude refinement pass at the plane of bit value `one` (D.3.3). -/
def magRefPass (g : Geo) (one : UInt32) (s : St) : St :=
  scanSkipping (mrCol g one) (mrSkip g) (mrStep one) g rfl s

/-! ## D.3.4 — cleanup pass -/

/-- One normal cleanup step: a coefficient neither significant nor visited is zero-coded.
Spec: `Spec.Tier1.cleanupStep`. -/
@[inline] def cuStep (g : Geo) (one : UInt32) (s : St) (i : Nat) : St :=
  let f := fget s.flags i
  if f &&& (SIG ||| VIS) == 0 then zeroCode g one false s i else s

/-- The run-length condition (`Spec.Tier1.runLengthColumn`): a full column whose four
coefficients are insignificant, unvisited and without significant neighbours. -/
@[inline] def rlCond (g : Geo) (s : St) (i rows : Nat) : Bool :=
  rows == 4 && colClear g s.flags i (SIG ||| VIS ||| SIG_NBRS)

/-- Prefix of a cleanup column (D.3.4): run-length mode — one decision in context
17; on `1`, two UNIFORM (18) decisions give the row `r` of the first significant coefficient,
which becomes significant, and normal coding resumes at row `r + 1` — or coefficient by
coefficient. Spec: `Spec.Tier1.cleanupColumn`. -/
@[inline] def cleanupPrefix {α : Type} (g : Geo) (significant : St → Nat → St)
    (visit : Nat → St → Nat → α) (s : St) (i rows : Nat) : α :=
  if rlCond g s i rows then
    let ⟨mq, fl, mags⟩ := s
    let (run, mq) := mq.decode 17
    if !run then visit 0 ⟨mq, fl, mags⟩ i
    else
      let (b1, mq) := mq.decode 18
      let (b0, mq) := mq.decode 18
      let r := (if b1 then 2 else 0) + (if b0 then 1 else 0)
      let s := significant ⟨mq, fl, mags⟩ (i + r * g.st)
      visit (3 - r) s (i + (r + 1) * g.st)
  else visit rows s i

/-- One cleanup column, including row coding after the run-length prefix. -/
@[inline] def cuCol (g : Geo) (one : UInt32) (s : St) (i rows : Nat) : St :=
  if rlCond g s i rows then
    let ⟨mq, fl, mags⟩ := s
    let (run, mq) := mq.decode 17
    if !run then ⟨mq, fl, mags⟩
    else
      let (b1, mq) := mq.decode 18
      let (b0, mq) := mq.decode 18
      let r := (if b1 then 2 else 0) + (if b0 then 1 else 0)
      let s := becomeSig g one false ⟨mq, fl, mags⟩ (i + r * g.st)
      colRows (cuStep g one) g.st (3 - r) s (i + (r + 1) * g.st)
  else colRows (cuStep g one) g.st rows s i

/-- Run the fused scan with the same run-length prefix and row suffix as the named cleanup pass. -/
@[inline] def scanCleanup (col : St → Nat → Nat → St) (significant step : St → Nat → St)
    (g : Geo) (h : col = cleanupPrefix g significant (colRows step g.st)) (s : St) : St :=
  scanPass col (cleanupPrefix g significant (fun n t j => ⟨n, j, t⟩)) step g (by
    rw [h]
    funext t i rows
    unfold spanColumn cleanupPrefix
    split
    · dsimp only
      split <;> rfl
    · rfl) s

/-- Clear the `VIS` bit of words `i, i + 1, …` (`k` of them). -/
def clearVisFrom (fl : Array UInt32) : Nat → Nat → Array UInt32
  | 0, _ => fl
  | k + 1, i => clearVisFrom (fset fl i (fget fl i &&& ~~~VIS)) k (i + 1)

/-- Clear every `VIS` bit (end of a bit-plane; `Spec.Tier1.clearVisited`). -/
@[inline] def clearVis (s : St) : St :=
  let ⟨mq, fl, mags⟩ := s
  ⟨mq, clearVisFrom fl fl.size 0, mags⟩

/-- The cleanup pass at the plane of bit value `one` (D.3.4), then the `VIS` bits are
cleared. -/
def cleanupPass (g : Geo) (one : UInt32) (s : St) : St :=
  clearVis (scanCleanup (cuCol g one) (becomeSig g one false) (cuStep g one) g rfl s)


/-! ## Clearing `VIS` inside the cleanup pass (task 8.2d3)

The reference `cleanupPass` sweeps every flag word after the scan (`clearVis`). The
compiled code runs `cleanupPassV` instead (`@[csimp] cleanupPass_eq_fused`): each cleanup
step clears the `VIS` bit of the coefficient it visits (`cuStepV`; a run-length column has no
`VIS` bit set), and only the border words are swept afterwards (`clearBorder`). The proof
relates the two scans by `VisOff P F R` — `F` is `R` with `VIS` cleared at the indices `P`
already visited — through every row, column and stripe, including the run-length prefix and
a short last stripe (`scanBlock_visOff`), for any geometry with row stride `w + 2`; other
geometries take the reference path. -/


/-- Clearing `VIS` commutes with OR-ing a mask without the `VIS` bit. -/
private theorem visBit_or (a m : UInt32) (hm : m &&& VIS = 0) :
    (a ||| m) &&& ~~~VIS = (a &&& ~~~VIS) ||| m := by
  apply UInt32.toBitVec_inj.mp
  have hm' := congrArg UInt32.toBitVec hm
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero] at hm' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun v => v.getLsbD j) hm'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  cases h1 : m.toBitVec.getLsbD j <;> cases h2 : VIS.toBitVec.getLsbD j <;> simp_all

/-- Clearing a `VIS` bit that is already clear changes nothing. -/
theorem visClr_of (a : UInt32) (h : a &&& VIS = 0) : a &&& ~~~VIS = a := by
  apply UInt32.toBitVec_inj.mp
  have h' := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun v => v.getLsbD j) h'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases h1 : a.toBitVec.getLsbD j <;> cases h2 : VIS.toBitVec.getLsbD j <;> simp_all

/-- After clearing, the `VIS` bit is clear. -/
private theorem visClr_clr (a : UInt32) : (a &&& ~~~VIS) &&& VIS = 0 := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases a.toBitVec.getLsbD j <;> cases VIS.toBitVec.getLsbD j <;> simp

/-- An OR of two words without `VIS` has no `VIS` bit. -/
private theorem visOr_clr (a m : UInt32) (ha : a &&& VIS = 0) (hm : m &&& VIS = 0) : (a ||| m) &&& VIS = 0 := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec ha
  have h2 := congrArg UInt32.toBitVec hm
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_zero] at h1 h2 ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e1 := congrArg (fun v => v.getLsbD j) h1
  have e2 := congrArg (fun v => v.getLsbD j) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at e1 e2 ⊢
  cases h3 : a.toBitVec[j] <;> cases h4 : m.toBitVec[j] <;> cases h5 : VIS.toBitVec[j] <;> simp_all


/-- A word that misses a mask containing `VIS` has `VIS` clear. -/
theorem and_vis_of_mask (a M : UInt32) (h : a &&& M = 0) (hM : M &&& VIS = VIS) :
    a &&& VIS = 0 := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec h
  have h2 := congrArg UInt32.toBitVec hM
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero] at h1 h2 ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e1 := congrArg (fun v => v.getLsbD j) h1
  have e2 := congrArg (fun v => v.getLsbD j) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at e1 e2 ⊢
  cases h3 : a.toBitVec[j] <;> cases h4 : M.toBitVec[j] <;> cases h5 : VIS.toBitVec[j] <;> simp_all

/-- Reading out of range gives `0`. -/
theorem fget_oob (a : Array UInt32) (i : Nat) (h : ¬ i < a.size) : fget a i = 0 := by
  unfold fget; simp [h]

/-- Reading after `fset`, for every index (out-of-range writes are no-ops). -/
theorem fget_fset_eq (a : Array UInt32) (i k : Nat) (v : UInt32) :
    fget (fset a i v) k = if i = k ∧ i < a.size then v else fget a k := by
  unfold fget fset
  by_cases hi : i < a.size
  · simp only [hi, ↓reduceDIte, and_true]
    by_cases hk : k < a.size
    · simp only [Array.size_set, hk, ↓reduceDIte, Array.getElem_set]
    · have : i ≠ k := by omega
      simp [hk, this]
  · have : ¬ (i = k ∧ i < a.size) := fun h => hi h.2
    simp [hi]

/-- `fset` keeps the size. -/
private theorem fset_size' (a : Array UInt32) (i : Nat) (v : UInt32) : (fset a i v).size = a.size := by
  unfold fset; split <;> simp

/-- `a` is `b` with the `VIS` bit cleared at the indices satisfying `P`. -/
structure VisOffA (P : Nat → Prop) (a b : Array UInt32) : Prop where
  /-- Same size. -/
  size : a.size = b.size
  /-- Cleared indices. -/
  on : ∀ k, P k → fget a k = fget b k &&& ~~~VIS
  /-- Other indices. -/
  off : ∀ k, ¬ P k → fget a k = fget b k

/-- Nothing cleared: an array is related to itself. -/
private theorem VisOffA.refl (a : Array UInt32) : VisOffA (fun _ => False) a a :=
  ⟨rfl, fun _ h => h.elim, fun _ _ => rfl⟩

/-- The relation depends only on the set of cleared indices. -/
private theorem VisOffA.congr {P Q : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b)
    (h : ∀ k, P k ↔ Q k) : VisOffA Q a b :=
  ⟨H.size, fun k hk => H.on k ((h k).2 hk), fun k hk => H.off k (fun hp => hk ((h k).1 hp))⟩

/-- The same write on both sides, `VIS`-free where cleared. -/
theorem VisOffA.fset {P : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b) (i : Nat)
    (v : UInt32) (hv : P i → v &&& ~~~VIS = v) : VisOffA P (Tier1.fset a i v) (Tier1.fset b i v) := by
  refine ⟨by rw [fset_size', fset_size', H.size], fun k hk => ?_, fun k hk => ?_⟩
  · rw [fget_fset_eq, fget_fset_eq, H.size]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; exact (hv hk).symm
    · exact H.on k hk
  · rw [fget_fset_eq, fget_fset_eq, H.size]
    split
    · rfl
    · exact H.off k hk

/-- The same neighbour update on both sides, with a `VIS`-free mask. -/
theorem VisOffA.fadd {P : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b) (j : Nat)
    (m : UInt32) (hm : m &&& VIS = 0) : VisOffA P (Tier1.fadd a j m) (Tier1.fadd b j m) := by
  unfold Tier1.fadd
  refine ⟨by rw [fset_size', fset_size', H.size], fun k hk => ?_, fun k hk => ?_⟩
  · rw [fget_fset_eq, fget_fset_eq, H.size]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h
      rw [H.on j hk, visBit_or _ _ hm]
    · exact H.on k hk
  · rw [fget_fset_eq, fget_fset_eq, H.size]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h
      rw [H.off j hk]
    · exact H.off k hk

/-- An index where both sides agree and `VIS` is clear joins the cleared set. -/
theorem VisOffA.ext {P : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b) (i : Nat)
    (hi : fget a i = fget b i) (hc : fget b i &&& VIS = 0) :
    VisOffA (fun k => P k ∨ k = i) a b := by
  refine ⟨H.size, fun k hk => ?_, fun k hk => H.off k (fun h => hk (Or.inl h))⟩
  rcases hk with hk | rfl
  · exact H.on k hk
  · rw [hi, visClr_of _ hc]

/-- Clearing `VIS` at a fresh index on the left adds it to the cleared set. -/
theorem VisOffA.clr {P : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b) (i : Nat)
    (hi : ¬ P i) :
    VisOffA (fun k => P k ∨ k = i) (Tier1.fset a i (fget a i &&& ~~~VIS)) b := by
  refine ⟨by rw [fset_size', H.size], fun k hk => ?_, fun k hk => ?_⟩
  · rw [fget_fset_eq]
    rcases hk with hk | rfl
    · split
      · rename_i h; obtain ⟨rfl, _⟩ := h; exact absurd hk hi
      · exact H.on k hk
    · split
      · rw [H.off k hi]
      · rename_i h
        have hs : ¬ k < a.size := fun hs => h ⟨rfl, hs⟩
        rw [fget_oob _ _ hs, fget_oob _ _ (by rw [← H.size]; exact hs)]; decide
  · rw [fget_fset_eq]
    split
    · rename_i h; exact absurd (Or.inr h.1.symm) hk
    · exact H.off k (fun h => hk (Or.inl h))

/-- Fast states equal up to `VIS` bits cleared at `P`. -/
structure VisOff (P : Nat → Prop) (F R : St) : Prop where
  /-- Same MQ decoder. -/
  mq : F.mq = R.mq
  /-- Same magnitudes. -/
  mags : F.mags = R.mags
  /-- Flag words related by `VisOffA`. -/
  fl : VisOffA P F.flags R.flags

/-- A `VIS`-free neighbour update keeps a clear `VIS` bit clear. -/
theorem fadd_vis (a : Array UInt32) (j k : Nat) (m : UInt32) (hm : m &&& VIS = 0)
    (h : fget a k &&& VIS = 0) : fget (Tier1.fadd a j m) k &&& VIS = 0 := by
  unfold Tier1.fadd; rw [fget_fset_eq]; split
  · rename_i e; obtain ⟨rfl, _⟩ := e; exact visOr_clr _ _ h hm
  · exact h

/-- The own flag word written by `becomeSig`/`setSig` with `vis = false` has `VIS` clear. -/
theorem own_vis (f n : UInt32) (hn : n &&& VIS = 0) :
    ((f &&& ~~~VIS) ||| SIG ||| n ||| (if false = true then VIS else 0)) &&& VIS = 0 :=
  visOr_clr _ _ (visOr_clr _ _ (visOr_clr _ _ (visClr_clr f) (by decide)) hn) (by decide)

/-- One row step, then the rest of the column. -/
private theorem colRows_succ (step : St → Nat → St) (st n : Nat) (s : St) (i : Nat) :
    colRows step st (n + 1) s i = colRows step st n (step s i) (i + st) := rfl


/-- A choice between two `VIS`-free masks is `VIS`-free. -/
theorem mask_vis (neg : Bool) (a b : UInt32) (ha : a &&& VIS = 0) (hb : b &&& VIS = 0) :
    (if neg then a else b) &&& VIS = 0 := by cases neg <;> assumption

/-- `becomeSig` (`vis = false`) preserves the relation and leaves its own `VIS` clear. -/
private theorem becomeSig_visOff {P : Nat → Prop} {F R : St} (g : Geo) (one : UInt32) (i : Nat)
    (H : VisOff P F R) (hi : fget F.flags i = fget R.flags i) :
    VisOff P (becomeSig g one false F i) (becomeSig g one false R i) ∧
      fget (becomeSig g one false R i).flags i &&& VIS = 0 := by
  obtain ⟨mqF, flF, mgF⟩ := F
  obtain ⟨mqR, flR, mgR⟩ := R
  obtain ⟨hmq, hmg, hA⟩ := H
  simp only at hmq hmg hi hA
  subst hmq hmg
  simp only [becomeSig, hi]
  generalize (mqF.decode _) = p
  obtain ⟨b, mq⟩ := p
  have hn : (if (b != (scEntry (fget flR i) &&& 1 != 0)) = true then NEG else 0) &&& VIS = 0 :=
    mask_vis _ _ _ (by decide) (by decide)
  have m1 := mask_vis (b != (scEntry (fget flR i) &&& 1 != 0)) (SIG_S ||| NEG_S) SIG_S (by decide) (by decide)
  have m2 := mask_vis (b != (scEntry (fget flR i) &&& 1 != 0)) (SIG_E ||| NEG_E) SIG_E (by decide) (by decide)
  have m3 := mask_vis (b != (scEntry (fget flR i) &&& 1 != 0)) (SIG_W ||| NEG_W) SIG_W (by decide) (by decide)
  have m4 := mask_vis (b != (scEntry (fget flR i) &&& 1 != 0)) (SIG_N ||| NEG_N) SIG_N (by decide) (by decide)
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · simp only
    refine VisOffA.fadd (VisOffA.fadd (VisOffA.fadd (VisOffA.fadd (VisOffA.fadd (VisOffA.fadd
      (VisOffA.fadd (VisOffA.fadd (VisOffA.fset hA i _ ?_) _ _ (by decide)) _ _ m1) _ _ (by decide))
      _ _ m2) _ _ m3) _ _ (by decide)) _ _ m4) _ _ (by decide)
    intro _; exact visClr_of _ (own_vis _ _ hn)
  · simp only
    refine fadd_vis _ _ _ _ (by decide) (fadd_vis _ _ _ _ m4 (fadd_vis _ _ _ _ (by decide)
      (fadd_vis _ _ _ _ m3 (fadd_vis _ _ _ _ m2 (fadd_vis _ _ _ _ (by decide)
      (fadd_vis _ _ _ _ m1 (fadd_vis _ _ _ _ (by decide) ?_)))))))
    rw [fget_fset_eq]; split
    · exact own_vis _ _ hn
    · rename_i h
      have hs : ¬ i < flR.size := fun hs => h ⟨rfl, hs⟩
      rw [fget_oob _ _ hs]; decide

/-- `becomeSig` at a fresh index adds it to the cleared set. -/
private theorem becomeSig_visOff_ext {P : Nat → Prop} {F R : St} (g : Geo) (one : UInt32) (i : Nat)
    (H : VisOff P F R) (hi : ¬ P i) :
    VisOff (fun k => P k ∨ k = i) (becomeSig g one false F i) (becomeSig g one false R i) := by
  obtain ⟨H', hc⟩ := becomeSig_visOff g one i H (H.fl.off i hi)
  exact ⟨H'.mq, H'.mags, H'.fl.ext i (H'.fl.off i hi) hc⟩

/-- Cleanup zero coding of an unvisited fresh coefficient adds it to the cleared set. -/
private theorem zeroCode_visOff_ext {P : Nat → Prop} {F R : St} (g : Geo) (one : UInt32) (i : Nat)
    (H : VisOff P F R) (hi : ¬ P i) (hc : fget R.flags i &&& VIS = 0) :
    VisOff (fun k => P k ∨ k = i) (zeroCode g one false F i) (zeroCode g one false R i) := by
  have hfi := H.fl.off i hi
  obtain ⟨mqF, flF, mgF⟩ := F
  obtain ⟨mqR, flR, mgR⟩ := R
  obtain ⟨hmq, hmg, hA⟩ := H
  simp only at hmq hmg hfi hA hc
  subst hmq hmg
  simp only [zeroCode, hfi]
  generalize (mqF.decode _) = p
  obtain ⟨b, mq⟩ := p
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, hA.ext i hfi hc⟩
  · simp only [↓reduceIte]
    exact becomeSig_visOff_ext g one i
      (show VisOff P ⟨mq, flF, mgF⟩ ⟨mq, flR, mgF⟩ from ⟨rfl, rfl, hA⟩) hi

/-- `cuStep` that also clears the `VIS` bit of the coefficient it visits. -/
@[inline] def cuStepV (g : Geo) (one : UInt32) (s : St) (i : Nat) : St :=
  let f := fget s.flags i
  if f &&& (SIG ||| VIS) == 0 then zeroCode g one false s i
  else if f &&& VIS == 0 then s
  else
    let ⟨mq, fl, mags⟩ := s
    ⟨mq, fset fl i (f &&& ~~~VIS), mags⟩

/-- The fused cleanup step is the reference step followed by clearing its own `VIS`. -/
private theorem cuStepV_visOff {P : Nat → Prop} {F R : St} (g : Geo) (one : UInt32) (i : Nat)
    (H : VisOff P F R) (hi : ¬ P i) :
    VisOff (fun k => P k ∨ k = i) (cuStepV g one F i) (cuStep g one R i) := by
  have hfi := H.fl.off i hi
  unfold cuStepV cuStep
  rw [hfi]
  by_cases h1 : (fget R.flags i &&& (SIG ||| VIS) == 0) = true
  · simp only [h1, ↓reduceIte]
    have hc : fget R.flags i &&& VIS = 0 :=
      and_vis_of_mask _ _ (by simpa using h1) (by decide)
    exact zeroCode_visOff_ext g one i H hi hc
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (fget R.flags i &&& VIS == 0) = true
    · simp only [h2, ↓reduceIte]
      exact ⟨H.mq, H.mags, H.fl.ext i hfi (by simpa using h2)⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨mqF, flF, mgF⟩ := F
      refine ⟨H.mq, H.mags, ?_⟩
      have := H.fl.clr i hi
      simp only at this hfi ⊢
      rw [← hfi]; exact this


/-- A column of no rows changes nothing. -/
private theorem colRows_zero (step : St → Nat → St) (st : Nat) (s : St) (i : Nat) :
    colRows step st 0 s i = s := rfl

/-- Indices whose `VIS` is clear on the right join the cleared set. -/
private theorem VisOffA.extSet {P Q : Nat → Prop} {a b : Array UInt32} (H : VisOffA P a b)
    (hq : ∀ k, Q k → ¬ P k → fget b k &&& VIS = 0) :
    VisOffA (fun k => P k ∨ Q k) a b := by
  refine ⟨H.size, fun k hk => ?_, fun k hk => H.off k (fun h => hk (Or.inl h))⟩
  by_cases hp : P k
  · exact H.on k hp
  · rcases hk with hk | hk
    · exact absurd hk hp
    · rw [H.off k hp, visClr_of _ (hq k hk hp)]

/-- Rows of one column have distinct indices. -/
private theorem stride_inj {i a b st : Nat} (hst : 0 < st) (h : i + a * st = i + b * st) : a = b :=
  Nat.eq_of_mul_eq_mul_right hst (by omega)

/-- A column of fused steps clears the `VIS` bits of exactly its rows. -/
private theorem colRows_visOff (stepV stepR : St → Nat → St)
    (hstep : ∀ (P : Nat → Prop) (F R : St) (i : Nat), VisOff P F R → ¬ P i →
      VisOff (fun k => P k ∨ k = i) (stepV F i) (stepR R i))
    (st : Nat) (hst : 0 < st) : ∀ (n : Nat) (P : Nat → Prop) (F R : St) (i : Nat),
    VisOff P F R → (∀ r, r < n → ¬ P (i + r * st)) →
    VisOff (fun k => P k ∨ ∃ r, r < n ∧ k = i + r * st)
      (colRows stepV st n F i) (colRows stepR st n R i)
  | 0, P, F, R, i, H, _ => by
    rw [colRows_zero, colRows_zero]
    exact ⟨H.mq, H.mags, H.fl.congr fun k => ⟨Or.inl, fun h => h.elim id fun ⟨_, hr, _⟩ =>
      absurd hr (Nat.not_lt_zero _)⟩⟩
  | n + 1, P, F, R, i, H, hfree => by
    rw [colRows_succ, colRows_succ]
    have H1 := hstep P F R i H (by simpa using hfree 0 (Nat.zero_lt_succ _))
    have H2 := colRows_visOff stepV stepR hstep st hst n _ _ _ (i + st) H1 (by
      intro r hr hp
      rcases hp with hp | hp
      · exact hfree (r + 1) (by omega) (by rw [Nat.succ_mul, show i + (r * st + st) = i + st + r * st by omega]; exact hp)
      · omega)
    refine ⟨H2.mq, H2.mags, H2.fl.congr fun k => ?_⟩
    constructor
    · rintro ((h | rfl) | ⟨r, hr, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, by simp⟩
      · exact Or.inr ⟨r + 1, by omega, by rw [Nat.succ_mul]; omega⟩
    · rintro (h | ⟨r, hr, rfl⟩)
      · exact Or.inl (Or.inl h)
      · cases r with
        | zero => exact Or.inl (Or.inr (by simp))
        | succ r => exact Or.inr ⟨r, by omega, by rw [Nat.succ_mul]; omega⟩


/-- The run-length condition sees four unvisited coefficients. -/
private theorem rlCond_vis {g : Geo} {s : St} {i rows : Nat} (h : rlCond g s i rows = true) :
    rows = 4 ∧ ∀ r, r < 4 → fget s.flags (i + r * g.st) &&& VIS = 0 := by
  unfold rlCond colClear at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨hr, fun r hr4 => ?_⟩
  have hm : (SIG ||| VIS ||| SIG_NBRS) &&& VIS = VIS := by decide
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · simpa using and_vis_of_mask _ _ h0 hm
  · simpa using and_vis_of_mask _ _ h1 hm
  · exact and_vis_of_mask _ _ h2 hm
  · exact and_vis_of_mask _ _ h3 hm

/-- Both sides take the same run-length decision when the column is fresh. -/
private theorem rlCond_congr {g : Geo} {F R : St} {P : Nat → Prop} {i rows : Nat}
    (H : VisOffA P F.flags R.flags) (hfree : ∀ r, r < rows → ¬ P (i + r * g.st)) :
    rlCond g F i rows = rlCond g R i rows := by
  by_cases hr : rows = 4
  · subst hr
    have e : ∀ r, r < 4 → fget F.flags (i + r * g.st) = fget R.flags (i + r * g.st) :=
      fun r hr => H.off _ (hfree r hr)
    have e0 := e 0 (by decide); have e1 := e 1 (by decide)
    have e2 := e 2 (by decide); have e3 := e 3 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1
    unfold rlCond colClear
    rw [e0, e1, e2, e3]
  · unfold rlCond
    simp only [show (rows == 4) = false from beq_false_of_ne hr, Bool.false_and]

/-- A cleanup column built from a significance operation and a row step. -/
theorem cleanupPrefix_visOff (g : Geo) (sig stepV stepR : St → Nat → St)
    (hsig : ∀ (P : Nat → Prop) (F R : St) (i : Nat), VisOff P F R → ¬ P i →
      VisOff (fun k => P k ∨ k = i) (sig F i) (sig R i))
    (hstep : ∀ (P : Nat → Prop) (F R : St) (i : Nat), VisOff P F R → ¬ P i →
      VisOff (fun k => P k ∨ k = i) (stepV F i) (stepR R i))
    (hst : 0 < g.st) (P : Nat → Prop) (F R : St) (i rows : Nat) (H : VisOff P F R)
    (hfree : ∀ r, r < rows → ¬ P (i + r * g.st)) :
    VisOff (fun k => P k ∨ ∃ r, r < rows ∧ k = i + r * g.st)
      (cleanupPrefix g sig (colRows stepV g.st) F i rows)
      (cleanupPrefix g sig (colRows stepR g.st) R i rows) := by
  unfold cleanupPrefix
  rw [rlCond_congr H.fl hfree]
  split
  · rename_i hrl
    obtain ⟨rfl, hvis⟩ := rlCond_vis hrl
    have hfR : ∀ r, r < 4 → fget F.flags (i + r * g.st) = fget R.flags (i + r * g.st) :=
      fun r hr => H.fl.off _ (hfree r hr)
    obtain ⟨mqF, flF, mgF⟩ := F
    obtain ⟨mqR, flR, mgR⟩ := R
    obtain ⟨hmq, hmg, hA⟩ := H
    simp only at hmq hmg hA hvis
    subst hmq hmg
    simp only
    generalize (mqF.decode 17) = p
    obtain ⟨run, mq⟩ := p
    cases run
    · simp only [Bool.not_false, ↓reduceIte, colRows_zero]
      refine ⟨rfl, rfl, ?_⟩
      exact hA.extSet (Q := fun k => ∃ r, r < 4 ∧ k = i + r * g.st) (fun k ⟨r, hr, e⟩ _ => e ▸ hvis r hr)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      generalize (mq.decode 18) = p1
      obtain ⟨b1, mq1⟩ := p1
      simp only
      generalize (mq1.decode 18) = p2
      obtain ⟨b0, mq2⟩ := p2
      simp only
      generalize hR0 : (if b1 = true then 2 else 0) + (if b0 = true then 1 else 0) = R0
      have hR0' : R0 ≤ 3 := by rw [← hR0]; cases b1 <;> cases b0 <;> decide
      -- the rows above the first significant one: VIS already clear
      have A1 := hA.extSet (Q := fun k => ∃ r, r < R0 ∧ k = i + r * g.st)
        (fun k ⟨r, hr, e⟩ _ => e ▸ hvis r (by omega))
      have hfree' : ∀ r, r < 4 → ¬ P (i + r * g.st) := hfree
      have A2 := hsig _ ⟨mq2, flF, mgF⟩ ⟨mq2, flR, mgF⟩ (i + R0 * g.st) ⟨rfl, rfl, A1⟩ (by
        rintro (h | ⟨r, hr, e⟩)
        · exact hfree' R0 (by omega) h
        · have := stride_inj hst e; omega)
      have A3 := colRows_visOff stepV stepR hstep g.st hst (3 - R0) _ _ _ (i + (R0 + 1) * g.st) A2 (by
        intro r hr hp
        rcases hp with (h | ⟨r', hr', e⟩) | e
        · exact hfree' (R0 + 1 + r) (by omega) (by
            rw [show i + (R0 + 1 + r) * g.st = i + (R0 + 1) * g.st + r * g.st by
              simp only [Nat.add_mul]; omega]; exact h)
        · have : i + (R0 + 1 + r) * g.st = i + r' * g.st := by
            rw [← e]; simp only [Nat.add_mul]; omega
          have := stride_inj hst this; omega
        · have : i + (R0 + 1 + r) * g.st = i + R0 * g.st := by
            rw [← e]; simp only [Nat.add_mul]; omega
          have := stride_inj hst this; omega)
      refine ⟨A3.mq, A3.mags, A3.fl.congr fun k => ?_⟩
      constructor
      · rintro (((h | ⟨r, hr, rfl⟩) | rfl) | ⟨r, hr, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r, by omega, rfl⟩
        · exact Or.inr ⟨R0, by omega, rfl⟩
        · exact Or.inr ⟨R0 + 1 + r, by omega, by simp only [Nat.add_mul]; omega⟩
      · rintro (h | ⟨r, hr, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · rcases Nat.lt_trichotomy r R0 with h | rfl | h
          · exact Or.inl (Or.inl (Or.inr ⟨r, h, rfl⟩))
          · exact Or.inl (Or.inr rfl)
          · obtain ⟨d, rfl⟩ : ∃ d, r = R0 + 1 + d := ⟨r - (R0 + 1), by omega⟩
            exact Or.inr ⟨d, by omega, by simp only [Nat.add_mul]; omega⟩
  · exact colRows_visOff stepV stepR hstep g.st hst rows P F R i H hfree


/-- Bordered indices of in-block coefficients are distinct for a stride `> w + 1`. -/
private theorem cell_inj {Y X Y' X' st : Nat} (hX : X + 1 < st) (hX' : X' + 1 < st)
    (h : (Y + 1) * st + X + 1 = (Y' + 1) * st + X' + 1) : Y = Y' ∧ X = X' := by
  have h0 : 0 < st := by omega
  have e1 : (X + 1 + (Y + 1) * st) / st = (X' + 1 + (Y' + 1) * st) / st := by
    rw [show X + 1 + (Y + 1) * st = (Y + 1) * st + X + 1 by omega,
      show X' + 1 + (Y' + 1) * st = (Y' + 1) * st + X' + 1 by omega, h]
  rw [Nat.add_mul_div_right _ _ h0, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at e1
  have : Y = Y' := by omega
  subst this; omega

/-- The bordered indices of the coefficients `x0 ≤ X < x1`, `y0 ≤ Y < y1`. -/
def Cells (st x0 x1 y0 y1 : Nat) (k : Nat) : Prop :=
  ∃ X Y, x0 ≤ X ∧ X < x1 ∧ y0 ≤ Y ∧ Y < y1 ∧ k = (Y + 1) * st + X + 1

/-- The columns of one stripe. -/
private theorem scanCols_visOff {st : Nat} (colV colR : St → Nat → Nat → St)
    (hcol : ∀ (P : Nat → Prop) (F R : St) (i rows : Nat), VisOff P F R →
      (∀ r, r < rows → ¬ P (i + r * st)) →
      VisOff (fun k => P k ∨ ∃ r, r < rows ∧ k = i + r * st) (colV F i rows) (colR R i rows))
    (w y0 rows : Nat) (hw : w + 2 ≤ st) (Base : Nat → Prop)
    (hbase : ∀ k, Cells st 0 w y0 (y0 + rows) k → ¬ Base k) :
    ∀ (n x : Nat) (F R : St), x + n ≤ w →
    VisOff (fun k => Base k ∨ Cells st 0 x y0 (y0 + rows) k) F R →
    VisOff (fun k => Base k ∨ Cells st 0 (x + n) y0 (y0 + rows) k)
      (scanCols colV rows n F ((y0 + 1) * st + x + 1))
      (scanCols colR rows n R ((y0 + 1) * st + x + 1))
  | 0, x, F, R, _, H => H
  | n + 1, x, F, R, hn, H => by
    have hidx : ∀ r, (y0 + 1) * st + x + 1 + r * st = (y0 + r + 1) * st + x + 1 := by
      intro r; simp only [Nat.add_mul, Nat.one_mul]; omega
    have H1 := hcol _ F R ((y0 + 1) * st + x + 1) rows H (by
      intro r hr hp
      rw [hidx] at hp
      rcases hp with hp | ⟨X, Y, _, hX, _, _, e⟩
      · exact hbase _ ⟨x, y0 + r, by omega, by omega, by omega, by omega, rfl⟩ hp
      · have := cell_inj (by omega) (by omega) e; omega)
    have H2 := scanCols_visOff colV colR hcol w y0 rows hw Base hbase n (x + 1) _ _ (by omega) (by
      refine ⟨H1.mq, H1.mags, H1.fl.congr fun k => ?_⟩
      constructor
      · rintro ((h | ⟨X, Y, h0, h1, h2, h3, rfl⟩) | ⟨r, hr, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨X, Y, h0, by omega, h2, h3, rfl⟩
        · exact Or.inr ⟨x, y0 + r, by omega, by omega, by omega, by omega, hidx r⟩
      · rintro (h | ⟨X, Y, h0, h1, h2, h3, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hX : X < x
          · exact Or.inl (Or.inr ⟨X, Y, h0, hX, h2, h3, rfl⟩)
          · exact Or.inr ⟨Y - y0, by omega, by
              rw [hidx, show X = x by omega, show y0 + (Y - y0) = Y by omega]⟩)
    rw [show x + (n + 1) = x + 1 + n by omega]
    rw [show (y0 + 1) * st + (x + 1) + 1 = (y0 + 1) * st + x + 1 + 1 by omega] at H2
    exact H2

/-- The stripes from row `y0`. -/
private theorem scanStripes_visOff (colV colR : St → Nat → Nat → St) (g : Geo)
    (hcol : ∀ (P : Nat → Prop) (F R : St) (i rows : Nat), VisOff P F R →
      (∀ r, r < rows → ¬ P (i + r * g.st)) →
      VisOff (fun k => P k ∨ ∃ r, r < rows ∧ k = i + r * g.st) (colV F i rows) (colR R i rows))
    (hw : g.st = g.w + 2) :
    ∀ (n y0 : Nat) (F R : St), VisOff (Cells g.st 0 g.w 0 (min g.h y0)) F R →
    VisOff (Cells g.st 0 g.w 0 (min g.h (y0 + 4 * n)))
      (scanStripes colV g n F y0) (scanStripes colR g n R y0)
  | 0, y0, F, R, H => by simpa [scanStripes] using H
  | n + 1, y0, F, R, H => by
    simp only [scanStripes]
    have H0 : VisOff (fun k => Cells g.st 0 g.w 0 (min g.h y0) k ∨
        Cells g.st 0 0 y0 (y0 + min 4 (g.h - y0)) k) F R :=
      ⟨H.mq, H.mags, H.fl.congr fun k => ⟨Or.inl, fun h => h.elim id
        fun ⟨X, _, _, hX, _⟩ => absurd hX (Nat.not_lt_zero _)⟩⟩
    have H1 := scanCols_visOff colV colR hcol g.w y0 (min 4 (g.h - y0)) (by omega)
      (Cells g.st 0 g.w 0 (min g.h y0)) (by
        rintro k ⟨X, Y, _, hX, hY0, _, rfl⟩ ⟨X', Y', _, hX', _, hY', e⟩
        have := cell_inj (by omega) (by omega) e; omega) g.w 0 F R (by omega) H0
    simp only [Nat.zero_add, Nat.add_zero] at H1
    have H2 := scanStripes_visOff colV colR g hcol hw n (y0 + 4) _ _ (by
      refine ⟨H1.mq, H1.mags, H1.fl.congr fun k => ?_⟩
      constructor
      · rintro (⟨X, Y, h0, h1, h2, h3, rfl⟩ | ⟨X, Y, h0, h1, h2, h3, rfl⟩)
        · exact ⟨X, Y, h0, h1, h2, by omega, rfl⟩
        · exact ⟨X, Y, h0, h1, by omega, by omega, rfl⟩
      · rintro ⟨X, Y, h0, h1, h2, h3, rfl⟩
        by_cases hy : Y < y0
        · exact Or.inl ⟨X, Y, h0, h1, h2, by omega, rfl⟩
        · exact Or.inr ⟨X, Y, h0, h1, by omega, by omega, rfl⟩)
    rw [show y0 + 4 * (n + 1) = y0 + 4 + 4 * n by omega]
    exact H2

/-- D.1: the fused cleanup scan equals the reference scan with the `VIS` bits of every coefficient cell cleared. -/
theorem scanBlock_visOff (colV colR : St → Nat → Nat → St) (g : Geo)
    (hcol : ∀ (P : Nat → Prop) (F R : St) (i rows : Nat), VisOff P F R →
      (∀ r, r < rows → ¬ P (i + r * g.st)) →
      VisOff (fun k => P k ∨ ∃ r, r < rows ∧ k = i + r * g.st) (colV F i rows) (colR R i rows))
    (hw : g.st = g.w + 2) (s : St) :
    VisOff (Cells g.st 0 g.w 0 g.h) (scanBlock colV g s) (scanBlock colR g s) := by
  have H := scanStripes_visOff colV colR g hcol hw ((g.h + 3) / 4) 0 s s
    ⟨rfl, rfl, (VisOffA.refl s.flags).congr fun k => ⟨False.elim,
      fun ⟨_, _, _, _, _, hY, _⟩ => by omega⟩⟩
  rw [show min g.h (0 + 4 * ((g.h + 3) / 4)) = g.h by omega] at H
  exact H


/-- Clear the `VIS` bit of words `i, i + st, i + 2st, …` (`k` of them). -/
def clearVisStep (st : Nat) (fl : Array UInt32) : Nat → Nat → Array UInt32
  | 0, _ => fl
  | k + 1, i => clearVisStep st (fset fl i (fget fl i &&& ~~~VIS)) k (i + st)

/-- Reading after clearing one `VIS` bit. -/
private theorem fget_clr (fl : Array UInt32) (i k : Nat) :
    fget (fset fl i (fget fl i &&& ~~~VIS)) k = if k = i then fget fl k &&& ~~~VIS else fget fl k := by
  rw [fget_fset_eq]
  by_cases e : k = i
  · subst e
    by_cases hs : k < fl.size
    · simp [hs]
    · simp [hs, fget_oob _ _ hs]
  · have : ¬ (i = k ∧ i < fl.size) := fun h => e h.1.symm
    simp [e, this]

/-- Clearing `VIS` twice is clearing it once. -/
private theorem visClr_idem (a : UInt32) : a &&& ~~~VIS &&& ~~~VIS = a &&& ~~~VIS :=
  visClr_of _ (visClr_clr a)

/-- `clearVisStep` keeps the size. -/
private theorem clearVisStep_size (st : Nat) : ∀ (fl : Array UInt32) (n i : Nat),
    (clearVisStep st fl n i).size = fl.size
  | _, 0, _ => rfl
  | fl, n + 1, i => by rw [clearVisStep, clearVisStep_size, fset_size']

/-- Reading after `clearVisStep`. -/
private theorem clearVisStep_get (st : Nat) : ∀ (fl : Array UInt32) (n i k : Nat),
    fget (clearVisStep st fl n i) k =
      if ∃ r, r < n ∧ k = i + r * st then fget fl k &&& ~~~VIS else fget fl k
  | fl, 0, i, k => by simp [clearVisStep]
  | fl, n + 1, i, k => by
    rw [clearVisStep, clearVisStep_get, fget_clr]
    by_cases h0 : k = i
    · subst h0
      have : ∃ r, r < n + 1 ∧ k = k + r * st := ⟨0, by omega, by simp⟩
      simp only [this, ↓reduceIte]
      split <;> simp [visClr_idem]
    · simp only [h0, ↓reduceIte]
      have e : (∃ r, r < n ∧ k = i + st + r * st) ↔ (∃ r, r < n + 1 ∧ k = i + r * st) := by
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨r + 1, by omega, by rw [Nat.succ_mul]; omega⟩
        · rintro ⟨r, hr, rfl⟩
          cases r with
          | zero => simp at h0
          | succ r => exact ⟨r, by omega, by rw [Nat.succ_mul]; omega⟩
      by_cases h : ∃ r, r < n + 1 ∧ k = i + r * st
      · simp only [e.2 h, h, ↓reduceIte]
      · have h' : ¬ ∃ r, r < n ∧ k = i + st + r * st := fun h' => h (e.1 h')
        simp only [h', h, ↓reduceIte]

/-- `clearVisFrom` is `clearVisStep` with stride 1. -/
private theorem clearVisFrom_eq (fl : Array UInt32) : ∀ (n i : Nat),
    clearVisFrom fl n i = clearVisStep 1 fl n i := by
  intro n
  induction n generalizing fl with
  | zero => intro i; rfl
  | succ n ih => intro i; rw [clearVisFrom, clearVisStep, ih]

/-- Clear the `VIS` bit of every word outside the `w × h` coefficients of a block with
row stride `st = w + 2`: the top border row, the left and right border columns, and
everything from the bottom border row on. -/
def clearBorder (g : Geo) (fl : Array UInt32) : Array UInt32 :=
  let st := g.st
  let fl := clearVisStep 1 fl st 0
  let fl := clearVisStep 1 fl (fl.size - (g.h + 1) * st) ((g.h + 1) * st)
  let fl := clearVisStep st fl g.h st
  clearVisStep st fl g.h (st + g.w + 1)

/-- The border words: not one of the `w × h` coefficient cells. -/
private theorem border_of {st w h k : Nat} (hw : st = w + 2) (hc : ¬ Cells st 0 w 0 h k) :
    (∃ r, r < st ∧ k = 0 + r * 1) ∨ (h + 1) * st ≤ k ∨
      (∃ r, r < h ∧ k = st + r * st) ∨ (∃ r, r < h ∧ k = st + w + 1 + r * st) := by
  have hst : 0 < st := by omega
  have hd := Nat.div_add_mod k st
  have hm := Nat.mod_lt k hst
  generalize k / st = R at hd
  generalize k % st = C at hd hm
  subst hd
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · left; exact ⟨C, hm, by simp⟩
  · obtain ⟨Y, rfl⟩ : ∃ Y, R = Y + 1 := ⟨R - 1, by omega⟩
    by_cases hY : Y < h
    · rcases Nat.eq_zero_or_pos C with rfl | hC
      · right; right; left; exact ⟨Y, hY, by rw [Nat.mul_comm, Nat.succ_mul]; omega⟩
      · by_cases hCw : C = w + 1
        · subst hCw; right; right; right
          exact ⟨Y, hY, by rw [Nat.mul_comm, Nat.succ_mul]; omega⟩
        · exact absurd ⟨C - 1, Y, by omega, by omega, by omega, hY, by
            rw [Nat.mul_comm]; omega⟩ hc
    · right; left
      have : (h + 1) * st ≤ (Y + 1) * st := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm st]; omega

/-- `clearBorder` keeps the size. -/
private theorem clearBorder_size (g : Geo) (fl : Array UInt32) : (clearBorder g fl).size = fl.size := by
  simp only [clearBorder, clearVisStep_size]

/-- Each word of `clearBorder g fl` is the original word or the original with `VIS` clear,
and every border word has `VIS` clear. -/
private theorem clearBorder_get (g : Geo) (hw : g.st = g.w + 2) (fl : Array UInt32) (k : Nat) :
    (fget (clearBorder g fl) k = fget fl k ∨ fget (clearBorder g fl) k = fget fl k &&& ~~~VIS) ∧
      (k < fl.size → ¬ Cells g.st 0 g.w 0 g.h k → fget (clearBorder g fl) k = fget fl k &&& ~~~VIS) := by
  simp only [clearBorder, clearVisStep_get, clearVisStep_size]
  refine ⟨?_, fun hk hc => ?_⟩
  · repeat' split
    all_goals simp [visClr_idem]
  · rcases border_of hw hc with h | h | h | h
    · simp only [h, ↓reduceIte]
      repeat' split
      all_goals simp [visClr_idem]
    · have h' : ∃ r, r < fl.size - (g.h + 1) * g.st ∧ k = (g.h + 1) * g.st + r * 1 :=
        ⟨k - (g.h + 1) * g.st, by omega, by omega⟩
      simp only [h', ↓reduceIte]
      repeat' split
      all_goals simp [visClr_idem]
    · simp only [h, ↓reduceIte]
      repeat' split
      all_goals simp [visClr_idem]
    · rw [show g.st + g.w + 1 = g.st + g.w + 1 from rfl]
      simp only [h, ↓reduceIte]
      repeat' split
      all_goals simp [visClr_idem]

/-- Arrays of equal size with equal words are equal. -/
private theorem arr_ext_fget (a b : Array UInt32) (hs : a.size = b.size)
    (h : ∀ k, k < a.size → fget a k = fget b k) : a = b :=
  Array.ext hs fun k h1 h2 => by
    have := h k h1; unfold fget at this; simpa [h1, h2] using this

/-- The fused cleanup: `VisOff` on the coefficient cells, then the border words. -/
theorem clearVis_eq_clearBorder (g : Geo) (hw : g.st = g.w + 2) (F R : St)
    (H : VisOff (Cells g.st 0 g.w 0 g.h) F R) :
    clearVis R = ⟨F.mq, clearBorder g F.flags, F.mags⟩ := by
  obtain ⟨mqF, flF, mgF⟩ := F
  obtain ⟨mqR, flR, mgR⟩ := R
  obtain ⟨hmq, hmg, hA⟩ := H
  simp only at hmq hmg hA
  subst hmq hmg
  simp only [clearVis, St.mk.injEq, true_and, and_true]
  apply arr_ext_fget
  · rw [clearVisFrom_eq, clearVisStep_size, clearBorder_size, hA.size]
  · intro k hk
    rw [clearVisFrom_eq, clearVisStep_size] at hk
    rw [clearVisFrom_eq, clearVisStep_get]
    have hin : ∃ r, r < flR.size ∧ k = 0 + r * 1 := ⟨k, hk, by simp⟩
    simp only [hin, ↓reduceIte]
    obtain ⟨h1, h2⟩ := clearBorder_get g hw flF k
    by_cases hc : Cells g.st 0 g.w 0 g.h k
    · rw [← hA.on k hc]
      rcases h1 with h1 | h1
      · exact h1.symm
      · rw [h1, hA.on k hc, visClr_idem]
    · rw [h2 (by rw [hA.size]; exact hk) hc, hA.off k hc]

/-- A cleanup column with `cuStepV` rows. -/
@[inline] def cuColV (g : Geo) (one : UInt32) : St → Nat → Nat → St :=
  cleanupPrefix g (becomeSig g one false) (colRows (cuStepV g one) g.st)

/-- The cleanup pass with the `VIS` bits cleared during the scan; only the border words are
swept afterwards. Equal to `cleanupPass` (`cleanupPass_eq_fused`). -/
def cleanupPassV (g : Geo) (one : UInt32) (s : St) : St :=
  if g.st = g.w + 2 then
    let t := scanCleanup (cuColV g one) (becomeSig g one false) (cuStepV g one) g rfl s
    ⟨t.mq, clearBorder g t.flags, t.mags⟩
  else clearVis (scanCleanup (cuCol g one) (becomeSig g one false) (cuStep g one) g rfl s)

/-- The compiler replaces the cleanup pass with the fused one: equal for every geometry,
bit-plane and state. -/
@[csimp] theorem cleanupPass_eq_fused : @cleanupPass = @cleanupPassV := by
  funext g one s
  unfold cleanupPass cleanupPassV
  split
  · rename_i hw
    exact clearVis_eq_clearBorder g hw _ _ (scanBlock_visOff (cuColV g one) (cuCol g one) g
      (fun P F R i rows H hf => cleanupPrefix_visOff g (becomeSig g one false) (cuStepV g one)
        (cuStep g one) (fun _ _ _ i H hi => becomeSig_visOff_ext g one i H hi)
        (fun _ _ _ i H hi => cuStepV_visOff g one i H hi) (by omega) P F R i rows H hf) hw s)
  · rfl

/-! ## D.2 — the sequence of coding passes -/

/-- Pass type of pass number `i`: `0` significance propagation, `1` magnitude refinement,
`2` cleanup. Pass 0 is a cleanup pass, then the cycle SP, MR, CU (`Spec.Tier1.passKind`). -/
def passKind (i : Nat) : Nat := if i = 0 then 2 else (i - 1) % 3

/-- Bit-plane of pass number `i` with `K` coded planes (`Spec.Tier1.passPlane`). -/
def passPlane (K i : Nat) : Nat := K - 1 - (i + 2) / 3

/-- Run pass number `i`. -/
def runPass (g : Geo) (K : Nat) (s : St) (i : Nat) : St :=
  let one : UInt32 := (1 : UInt32) <<< (passPlane K i).toUInt32
  match passKind i with
  | 0 => sigPropPass g one s
  | 1 => magRefPass g one s
  | _ => cleanupPass g one s

/-- Run `n` passes starting with pass number `i`. -/
def runPasses (g : Geo) (K : Nat) : Nat → St → Nat → St
  | 0, s, _ => s
  | n + 1, s, i => runPasses g K n (runPass g K s i) (i + 1)

/-! ## The code-block decoder -/

/-- The decoded code-block: the signed coefficients as a `w × h` `Int32` plane (raster order,
bit-plane `p` weighing `2^p`, no reconstruction offset), plus what dequantisation needs to
recover `Nb(u, v)` (`lsbPlane`): the final bordered flag words, `K` and the pass count. -/
structure CodeBlockOut where
  /-- Signed coefficients `±mag`, `w × h`. -/
  plane : Plane
  /-- Final flag words, bordered (`(w + 2) · (h + 2)`). -/
  flags : Array UInt32
  /-- Coded bit-planes `K`. -/
  codedPlanes : Nat
  /-- Number of passes decoded. -/
  numPasses : Nat

/-- Is the coefficient at `(x, y)` significant? -/
def CodeBlockOut.sig (o : CodeBlockOut) (x y : Nat) : Bool :=
  fget o.flags ((y + 1) * (o.plane.width + 2) + x + 1) &&& SIG != 0

/-- The bit-plane of the last magnitude bit decoded at `(x, y)` (`Spec.Tier1.Coeff.lsbPlane`;
`0` for an insignificant coefficient), so `Nb(u, v) = Mb − lsbPlane`. See the module doc. -/
def CodeBlockOut.lsbPlane (o : CodeBlockOut) (x y : Nat) : Nat :=
  let f := fget o.flags ((y + 1) * (o.plane.width + 2) + x + 1)
  if f &&& SIG == 0 || o.numPasses == 0 then 0
  else
    let last := o.numPasses - 1
    let p := passPlane o.codedPlanes last
    if passKind last == 0 && f &&& VIS == 0 then p + 1 else p

/-- The location reported by Tier-1 errors. -/
def tier1Loc : Location := Location.at .tier1

/-- Argument checks, in the order of `Spec.Tier1.CodeBlock.validate`: width and height ≤ 1024
and area ≤ 4096 (A.6.1; before any allocation), at most `3K − 2` passes (D.2); then the byte
range lies in the buffer, and `K ≤ 31` when any pass is decoded (magnitudes must fit `Int32`;
OpenJPEG refuses such blocks too). -/
def validate (data : ByteArray) (start stop w h K numPasses : Nat) : Except Error Unit := do
  if w > 1024 ∨ h > 1024 ∨ w * h > 4096 then
    throw (.malformed tier1Loc "code-block larger than 1024 x 1024 or 4096 coefficients")
  if numPasses > 0 ∧ numPasses > 3 * K - 2 then
    throw (.malformed tier1Loc "more coding passes than 3K - 2 for K coded bit-planes")
  if start > stop ∨ stop > data.size then
    throw (.malformed tier1Loc "code-block data range outside the buffer")
  if numPasses > 0 ∧ K > 31 then
    throw (.unsupported tier1Loc "more than 31 coded bit-planes")

/-- Copy the interior of the bordered arrays into the output plane: `k` cells of row `y`
starting at column `x` (raster index `j`, bordered index `i`). -/
def fillRow (fl mags : Array UInt32) : Nat → Plane → Nat → Nat → Plane
  | 0, p, _, _ => p
  | k + 1, p, j, i =>
    let m := (fget mags i).toInt32
    let v := if fget fl i &&& NEG != 0 then -m else m
    let p := if h : j < p.width * p.height then p.set j v h else p
    fillRow fl mags k p (j + 1) (i + 1)

/-- Fill all `k` rows from row `y`. -/
def fillRows (g : Geo) (fl mags : Array UInt32) : Nat → Plane → Nat → Plane
  | 0, p, _ => p
  | k + 1, p, y => fillRows g fl mags k (fillRow fl mags g.w p (y * g.w) ((y + 1) * g.st + 1)) (y + 1)

/-- Tier-1 decoding of one plain-mode code-block (T.800 Annex D) whose single codeword
segment is `data[start, stop)`: `w × h` coefficients of a sub-band of orientation `band`,
`Mb = numBitPlanes`, `zeroBitPlanes` missing planes (so `K = Mb − zeroBitPlanes` coded
planes), exactly `numPasses` passes decoded (more than `3K − 2` is `malformed`). -/
def decodeCodeBlockExact (data : ByteArray) (start stop : Nat) (w h : Nat) (band : Band)
    (numBitPlanes zeroBitPlanes numPasses : Nat) : Except Error CodeBlockOut := do
  let K := numBitPlanes - zeroBitPlanes
  validate data start stop w h K numPasses
  let g : Geo := { w, h, st := w + 2, zc := zcFor band, hzc := zcFor_size band }
  let n := (w + 2) * (h + 2)
  let s : St := {
    mq := MQ.Dec.init data start stop MQ.tier1Contexts
    flags := Array.replicate n 0
    mags := Array.replicate n 0 }
  let s := runPasses g K numPasses s 0
  let plane := fillRows g s.flags s.mags h (Plane.zero w h) 0
  return { plane, flags := s.flags, codedPlanes := K, numPasses }

/-- Tier-1 decoding of one plain-mode code-block (T.800 Annex D) whose single codeword
segment is `data[start, stop)`: `w × h` coefficients of a sub-band of orientation `band`,
`Mb = numBitPlanes`, `zeroBitPlanes` missing planes (so `K = Mb − zeroBitPlanes` coded
planes), `numPasses` passes included, of which at most `3K − 2` are decoded: passes below
bit-plane 0 code nothing and are discarded (`Spec.Tier1.CodeBlock.clampPasses`, task 5.8). -/
def decodeCodeBlock (data : ByteArray) (start stop : Nat) (w h : Nat) (band : Band)
    (numBitPlanes zeroBitPlanes numPasses : Nat) : Except Error CodeBlockOut :=
  decodeCodeBlockExact data start stop w h band numBitPlanes zeroBitPlanes
    (min numPasses (3 * (numBitPlanes - zeroBitPlanes) - 2))

end JPEG2000.Tier1
