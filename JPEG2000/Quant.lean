import JPEG2000.Bytes
import JPEG2000.Header
import JPEG2000.Tier1.Decode
import JPEG2000.Tier2.Geometry
import JPEG2000.DWT53
import Spec.Quant

/-!
# Fast dequantisation and ROI max-shift on `Int32` planes

Plan.md §4 (C8, C9), §5.4 (fixed width, checked saturation), §6 item 1 (no GMP in hot
loops); T.800 Annex E (E.1, E-2…E-7) and Annex H (max-shift). Task 5.1. The exact model is
`Spec.Quant` (read its module doc for the formulas and the conventions).

## What it does

`dequantBlock` takes one decoded code-block (`Tier1.CodeBlockOut`: the `Int32` plane of
`±mag`, bit-plane `p` weighing `2^p`, and the per-coefficient `lsbPlane`), applies the ROI
unshift and the reconstruction of E.1.1.2, and writes the result into the tile-component
plane at the code-block's place in the *Mallat layout* of `JPEG2000.DWT53` (LL of the
coarsest level top-left; at decomposition level `nb` the HL band starts at column `sn`, LH
at row `sv`, HH at `(sn, sv)`, where `sn × sv` is the size of `DWT53.halfN tc nb`; each band
is stored from its first band coordinate, `Tier2.Geometry.bandRect`).

* **Reversible (5/3)**: `revCoeff` gives `Spec.Quant.dequantRev` exactly, saturated to
  `Int32` (`DWT53.sat32`); proved: `revCoeff_eq` (with the flag telling whether no
  saturation happened). With `K ≤ 31` coded planes (the fast Tier-1 bound) the result is
  `< 2^31 + 2^30` in magnitude, and for a valid stream (`Mb ≤ 30` after ROI) never
  saturates.
* **Irreversible (9/7)**: fixed point with `F` fractional bits (a parameter, chosen by the
  9/7 of task 5.3): the output `z` approximates `Spec.Quant.dequantIrrev Mb s Δb c · 2^F`. With
  `n = (2·mag + 2^lsb)·(2^11 + μb)`, `a = Rb + F`, `b = εb + 12`, the exact value is
  `±n · 2^a / 2^b`: when `a ≥ b` the kernel computes `n·2^(a−b)` exactly; otherwise it
  rounds `n / 2^(b−a)` half up on the magnitude (symmetric about 0). Proved
  (`irrevCoeff_bound`): whenever the flag is `true` (no saturation),
  `|z − dequantIrrev Mb s Δb c · 2^F| ≤ 1/2`, i.e. an error of at most `2^−(F+1)` in sample
  units (the test suite also checks that there is no error at all when `a ≥ b`).

All arithmetic is `UInt64` on magnitudes `< 2^47` (no wrap; the bounds are in the proofs)
and the result is narrowed with an explicit saturation (`satSigned`), never wrapped. The
block loop (placement in the Mallat layout) is tested against the spec
(`Tests/Quant.lean`), not proved.
-/

namespace JPEG2000.Quant

open JPEG2000 JPEG2000.Bytes
open JPEG2000.Header (Rect)
open JPEG2000.Tier2.Geometry (Band bandRect bandLevel)
open JPEG2000.Spec.Quant (BandQuant)
open JPEG2000.Spec.Tier1 (Coeff)

/-- The error location of this module. -/
def loc : Location := .at .quant

/-! ## Per-coefficient kernels -/

/-- `|v|` as a `UInt64` (exact for every `Int32`, including `−2^31`). -/
@[inline] def absU (v : Int32) : UInt64 :=
  let x := v.toInt64
  (if x < 0 then -x else x).toUInt64

/-- Annex H on a magnitude and its last decoded plane: a magnitude `≥ 2^s` is shifted down
by `s` (plane lowered by `s`, saturating at 0); a smaller one keeps its bits below plane `Mb`.
Without ROI (`s = 0`) every nonzero magnitude takes the first branch. -/
@[inline] def unshift (Mb s : Nat) (m : UInt64) (lsb : Nat) : UInt64 × Nat :=
  if s < 64 ∧ (m >>> s.toUInt64) != 0 then (m >>> s.toUInt64, lsb - s)
  else if Mb < 64 then (m &&& ((1 : UInt64) <<< Mb.toUInt64 - 1), lsb) else (m, lsb)

/-- Narrows a sign and a magnitude `r` to `Int32`, saturating: `(±r, true)` when it fits,
otherwise the nearest bound with `false`. -/
@[inline] def satSigned (neg : Bool) (r : UInt64) : Int32 × Bool :=
  if neg then
    if r ≤ 2147483648 then ((Int64.ofNat r.toNat).neg.toInt32, true)
    else (Int32.ofInt (-2147483648), false)
  else
    if r ≤ 2147483647 then ((Int64.ofNat r.toNat).toInt32, true)
    else (Int32.ofInt 2147483647, false)

/-- Reversible dequantisation of one coefficient `v = ±mag` whose last decoded plane is
`lsb`, with `Mb` band planes and ROI shift `s`: `±(mag' + ⌊2^lsb' / 2⌋)` after the unshift, saturated to `Int32`
(the flag is `false` iff it saturated). Spec: `Spec.Quant.dequantRev` (`revCoeff_eq`). -/
@[inline] def revCoeff (Mb s : Nat) (v : Int32) (lsb : Nat) : Int32 × Bool :=
  let ml := unshift Mb s (absU v) lsb
  let m := ml.1
  let l := ml.2
  if m == 0 then (0, true)
  else
    let half : UInt64 :=
      if l == 0 then 0 else if l ≤ 33 then (1 : UInt64) <<< (l - 1).toUInt64 else 0x200000000
    satSigned (v < 0) (m + half)

/-- Per-band constants of the irreversible kernel for `F` fractional bits: the multiplier
`2^11 + μb`, the direction and the amount of the final power-of-two scaling (`a = Rb + F`,
`b = εb + 12`: `up` with shift `a − b` when `a ≥ b`, otherwise a rounded right shift by
`b − a`). -/
structure IrrevConsts where
  /-- `2^11 + μb`. -/
  mult : UInt64
  /-- `Rb + F ≥ εb + 12`. -/
  up : Bool
  /-- `|Rb + F − (εb + 12)|`. -/
  sh : Nat
  deriving Repr, Inhabited

/-- The constants of band `q` for `F` fractional bits. -/
def irrevConsts (q : BandQuant) (F : Nat) : IrrevConsts :=
  let a := q.range + F
  let b := q.exponent + 12
  { mult := (2048 + q.mantissa % 2048).toUInt64, up := decide (b ≤ a),
    sh := if b ≤ a then a - b else b - a }

/-- The magnitude of the irreversible kernel from `n = (2·mag + 2^lsb)·mult`: `n·2^sh`
(upwards; `2^40`, a saturating value, if that exceeds `2^31 − 1`) or
`⌊(n + 2^(sh−1)) / 2^sh⌋` (downwards; `0` once `sh ≥ 48`, as then `n < 2^(sh−1)`). -/
@[inline] def scaleMag (k : IrrevConsts) (n : UInt64) : UInt64 :=
  if k.up then
    if k.sh < 64 ∧ n ≤ (0x7FFFFFFF : UInt64) >>> k.sh.toUInt64 then n <<< k.sh.toUInt64
    else 0x10000000000
  else if k.sh ≥ 48 then 0
  else (n + (1 : UInt64) <<< (k.sh - 1).toUInt64) >>> k.sh.toUInt64

/-- Irreversible dequantisation of one coefficient in fixed point with the constants `k`
(`irrevConsts q F`), `Mb` and the ROI shift `s`: about `dequantIrrev Mb s Δb c · 2^F`
(`irrevCoeff_bound`). The flag is `false` when the value saturated or `lsb' > 33`
(impossible for a Tier-1 output, which has `lsb ≤ 30`). -/
@[inline] def irrevCoeff (k : IrrevConsts) (Mb s : Nat) (v : Int32) (lsb : Nat) : Int32 × Bool :=
  let ml := unshift Mb s (absU v) lsb
  let m := ml.1
  let l := ml.2
  if m == 0 then (0, true)
  else if l > 33 then (0, false)
  else
    let t := (m <<< (1 : UInt64)) + (1 : UInt64) <<< l.toUInt64
    satSigned (v < 0) (scaleMag k (t * k.mult))

/-! ## Block placement (Mallat layout of `JPEG2000.DWT53`) -/

/-- Plane position of the first band coordinate of band `b` of resolution `r` (decomposition
level `nb = bandLevel NL r`) of the tile-component `tc`: `(0, 0)` for LL; otherwise the
size `sn × sv` of `DWT53.halfN tc nb` offsets the high-pass directions. -/
def bandOrigin (tc : Rect) (nl r : Nat) (b : Band) : Nat × Nat :=
  if r = 0 then (0, 0)
  else
    let L := DWT53.halfN tc (bandLevel nl r)
    (if b.xob = 1 then L.x1 - L.x0 else 0, if b.yob = 1 then L.y1 - L.y0 else 0)

/-- Writes row `y` of a code-block: `k` cells from column `x`, the kernel `f` applied to the
value and the last decoded plane; destination index `d` (consecutive). Returns the plane and
the conjunction of the kernel flags. -/
@[specialize] def blockRow (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (y : Nat) :
    Nat → Nat → Nat → Plane → Bool → Plane × Bool
  | 0, _, _, p, ok => (p, ok)
  | k + 1, x, d, p, ok =>
    let v := (o.plane.get? (y * o.plane.width + x)).getD 0
    let r := f v (o.lsbPlane x y)
    let p := if h : d < p.width * p.height then p.set d r.1 h else p
    blockRow f o y k (x + 1) (d + 1) p (ok && r.2)

/-- Writes rows `y, y + 1, …` (`k` of them) of a code-block whose cell `(0, y)` goes to
plane position `(px, py + y)`. -/
@[specialize] def blockRows (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut)
    (px py : Nat) : Nat → Nat → Plane → Bool → Plane × Bool
  | 0, _, p, ok => (p, ok)
  | k + 1, y, p, ok =>
    let (p, ok) := blockRow f o y o.plane.width 0 ((py + y) * p.width + px) p ok
    blockRows f o px py k (y + 1) p ok

/-- Dequantise one decoded code-block of band `b` of resolution `r` and write it into the
tile-component plane `dst` (Mallat layout, size of `tc`). `cb` is the code-block rectangle
in band coordinates (`Tier2.Geometry.CodeBlockGeom.rect`), `q` the band's parameters
(`Spec.Quant.bandQuant`), `F` the fractional bits of the irreversible path (ignored for
5/3). Returns the plane and `true` iff no value saturated. Errors (`malformed`) when `dst`
does not have `tc`'s size, `r > NL`, the code-block plane does not have `cb`'s size or `cb`
is not inside the band. -/
def dequantBlock (dst : Plane) (tc : Rect) (nl r : Nat) (b : Band) (cb : Rect) (q : BandQuant)
    (F : Nat) (o : Tier1.CodeBlockOut) : Except Error (Plane × Bool) := do
  if dst.width ≠ tc.x1 - tc.x0 ∨ dst.height ≠ tc.y1 - tc.y0 then
    throw (.malformed loc "dequantisation: plane size differs from the tile-component")
  if r > nl then throw (.malformed loc s!"dequantisation: resolution {r} > NL = {nl}")
  let band := bandRect tc (bandLevel nl r) b
  if o.plane.width ≠ cb.x1 - cb.x0 ∨ o.plane.height ≠ cb.y1 - cb.y0 then
    throw (.malformed loc "dequantisation: code-block plane size differs from its rectangle")
  if cb.x0 < band.x0 ∨ cb.y0 < band.y0 ∨ band.x1 < cb.x1 ∨ band.y1 < cb.y1 then
    throw (.malformed loc "dequantisation: code-block outside its band")
  let (ox, oy) := bandOrigin tc nl r b
  let px := ox + (cb.x0 - band.x0)
  let py := oy + (cb.y0 - band.y0)
  let s := q.roiShift
  if q.reversible then
    return blockRows (revCoeff q.Mb s) o px py o.plane.height 0 dst true
  else
    let k := irrevConsts q F
    return blockRows (irrevCoeff k q.Mb s) o px py o.plane.height 0 dst true

/-! ## Block placement at machine-word offsets (task 8.2f)

`blockRow` reads each coefficient with `Plane.get?` (a boxed `Option` and `Nat`
offsets), calls `CodeBlockOut.lsbPlane` (which recomputes the last pass's bit-plane) and writes
with `Nat` offsets. `dequantBlockFast` checks once per row that the row lies inside the source
plane, the flag words and the destination, and then walks all three with `USize` offsets;
the last bit-plane is a choice between two values computed once per block. A zero coefficient
dequantises to zero without looking at its flags. `dequantBlock_eq_fast` proves the two equal
and swaps the fast one into compiled code (`@[csimp]`). -/

/-- The bit-plane `CodeBlockOut.lsbPlane` gives a significant coefficient that was coded in
the last pass. -/
def lastPlane (o : Tier1.CodeBlockOut) : Nat :=
  if o.numPasses = 0 then 0 else Tier1.passPlane o.codedPlanes (o.numPasses - 1)

/-- The same for a coefficient the last pass did not code (`VIS` clear). -/
def missedPlane (o : Tier1.CodeBlockOut) : Nat :=
  if o.numPasses = 0 then 0
  else if Tier1.passKind (o.numPasses - 1) = 0 then
    Tier1.passPlane o.codedPlanes (o.numPasses - 1) + 1
  else Tier1.passPlane o.codedPlanes (o.numPasses - 1)

/-- `CodeBlockOut.lsbPlane` from the coefficient's flag word and the block's two planes. -/
@[inline] def lsbOf (p0 p1 : Nat) (w : UInt32) : Nat :=
  if w &&& Tier1.SIG == 0 then 0 else if w &&& Tier1.VIS == 0 then p1 else p0

/-- `lsbOf` with the block's constants is `CodeBlockOut.lsbPlane`. -/
theorem lsbOf_eq (o : Tier1.CodeBlockOut) (x y : Nat) :
    lsbOf (lastPlane o) (missedPlane o)
      (Tier1.fget o.flags ((y + 1) * (o.plane.width + 2) + x + 1)) = o.lsbPlane x y := by
  unfold lsbOf lastPlane missedPlane Tier1.CodeBlockOut.lsbPlane
  generalize Tier1.fget o.flags ((y + 1) * (o.plane.width + 2) + x + 1) = w
  by_cases h1 : (w &&& Tier1.SIG == 0) = true
  · simp [h1]
  · by_cases h2 : o.numPasses = 0
    · simp [h1, h2]
    · by_cases h3 : (w &&& Tier1.VIS == 0) = true <;>
        by_cases h4 : Tier1.passKind (o.numPasses - 1) = 0 <;> simp [h1, h2, h3, h4]

/-- One row: source bytes from offset `s` to `e`, flag words from index `g`, destination bytes
from offset `d`. The kernel is skipped on zero coefficients. -/
@[specialize] def rowCells (f : Int32 → Nat → Int32 × Bool) (p0 p1 : Nat) (src : ByteArray)
    (flags : Array UInt32) (e : USize) (hsz : src.size < USize.size) (hfz : flags.size < USize.size)
    (he : e.toNat ≤ src.size) (e4 : e.toNat % 4 = 0) (dst : ByteArray) (s g d : USize) (ok : Bool)
    (hdz : dst.size < USize.size) (s4 : s.toNat % 4 = 0)
    (hg : 4 * g.toNat + (e.toNat - s.toNat) ≤ 4 * flags.size)
    (hd : d.toNat + (e.toNat - s.toNat) ≤ dst.size) : ByteArray × Bool :=
  if lt : s < e then
    have ls := USize.lt_iff_toNat_lt.mp lt
    have hs : s.toNat + 4 ≤ src.size := by omega
    have hd' : d.toNat + 4 ≤ dst.size := by omega
    have hg' : g.toNat < flags.size := by omega
    have ns : (s + 4).toNat = s.toNat + 4 := offset_next hs hsz
    have nd : (d + 4).toNat = d.toNat + 4 := offset_next hd' hdz
    have ng : (g + 1).toNat = g.toNat + 1 := index_next hg' hfz
    let v := loadCell src s hs hsz
    if v.toUInt32 = 0 then
      have z := size_storeCell dst d v hd' hdz
      rowCells f p0 p1 src flags e hsz hfz he e4 (storeCell dst d v hd' hdz) (s + 4) (g + 1) (d + 4)
        ok (z ▸ hdz) (by omega) (by omega) (by omega)
    else
      let r := f v (lsbOf p0 p1 (flags.uget g hg'))
      have z := size_storeCell dst d r.1 hd' hdz
      rowCells f p0 p1 src flags e hsz hfz he e4 (storeCell dst d r.1 hd' hdz) (s + 4) (g + 1) (d + 4)
        (ok && r.2) (z ▸ hdz) (by omega) (by omega) (by omega)
  else (dst, ok)
termination_by e.toNat - s.toNat
decreasing_by all_goals (rw [ns]; omega)

/-- `rowCells` keeps the size of the destination. -/
theorem size_rowCells (f : Int32 → Nat → Int32 × Bool) (p0 p1 : Nat) (src : ByteArray)
    (flags : Array UInt32) (e : USize) (hsz : src.size < USize.size) (hfz : flags.size < USize.size)
    (he : e.toNat ≤ src.size) (e4 : e.toNat % 4 = 0) (dst : ByteArray) (s g d : USize) (ok : Bool)
    (hdz : dst.size < USize.size) (s4 : s.toNat % 4 = 0)
    (hg : 4 * g.toNat + (e.toNat - s.toNat) ≤ 4 * flags.size)
    (hd : d.toNat + (e.toNat - s.toNat) ≤ dst.size) :
    (rowCells f p0 p1 src flags e hsz hfz he e4 dst s g d ok hdz s4 hg hd).1.size = dst.size := by
  fun_induction rowCells with
  | case1 => rename_i ih; rw [ih, size_storeCell]
  | case2 => rename_i ih; rw [ih, size_storeCell]
  | case3 => rfl

/-- `rowCells` computes the bytes and the flag of `blockRow`. -/
theorem rowCells_eq (f : Int32 → Nat → Int32 × Bool) (hf : ∀ l, f 0 l = (0, true))
    (o : Tier1.CodeBlockOut) (y : Nat) (e : USize)
    (hsz : o.plane.data.size < USize.size) (hfz : o.flags.size < USize.size)
    (he : e.toNat ≤ o.plane.data.size) (e4 : e.toNat % 4 = 0) :
    ∀ (k x j : Nat) (p : Plane) (s g d : USize) (ok : Bool) (hdz : p.data.size < USize.size)
      (s4 : s.toNat % 4 = 0) (hg : 4 * g.toNat + (e.toNat - s.toNat) ≤ 4 * o.flags.size)
      (hd : d.toNat + (e.toNat - s.toNat) ≤ p.data.size),
      s.toNat = 4 * (y * o.plane.width + x) → e.toNat = s.toNat + 4 * k →
      g.toNat = (y + 1) * (o.plane.width + 2) + x + 1 → d.toNat = 4 * j →
      rowCells f (lastPlane o) (missedPlane o) o.plane.data o.flags e hsz hfz he e4 p.data s g d ok
        hdz s4 hg hd = ((blockRow f o y k x j p ok).1.data, (blockRow f o y k x j p ok).2)
  | 0, x, j, p, s, g, d, ok, hdz, s4, hg, hd, h1, h2, h3, h4 => by
    unfold rowCells
    have lt : ¬ s < e := fun c => by have := USize.lt_iff_toNat_lt.mp c; omega
    simp only [lt, ↓reduceDIte, blockRow]
  | k + 1, x, j, p, s, g, d, ok, hdz, s4, hg, hd, h1, h2, h3, h4 => by
    have lt : s < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have hps := p.size_eq
    have hss := o.plane.size_eq
    have hs : s.toNat + 4 ≤ o.plane.data.size := by omega
    have hd' : d.toNat + 4 ≤ p.data.size := by omega
    have hg' : g.toNat < o.flags.size := by omega
    have ns : (s + 4).toNat = s.toNat + 4 := offset_next hs hsz
    have nd : (d + 4).toNat = d.toNat + 4 := offset_next hd' hdz
    have ng : (g + 1).toNat = g.toNat + 1 := index_next hg' hfz
    have hj : j < p.width * p.height := by omega
    have hi : y * o.plane.width + x < o.plane.width * o.plane.height := by omega
    have ev : (o.plane.get? (y * o.plane.width + x)).getD 0 = loadCell o.plane.data s hs hsz := by
      rw [load_eq_get o.plane _ hi s h1 hs hsz, Plane.get?, dite_eq_left_of_eq_true (eq_true hi),
        Option.getD_some]
    have ew : o.flags.uget g hg' = Tier1.fget o.flags ((y + 1) * (o.plane.width + 2) + x + 1) := by
      rw [← h3, Tier1.fget, dite_eq_left_of_eq_true (eq_true hg')]; rfl
    unfold rowCells
    simp only [lt, ↓reduceDIte, blockRow, hj, ev]
    by_cases hu : (loadCell o.plane.data s hs hsz).toUInt32 = 0
    · have hv : loadCell o.plane.data s hs hsz = 0 :=
        (Int32.toInt32_toUInt32 _).symm.trans (congrArg UInt32.toInt32 hu)
      simp only [hu, ↓reduceIte]
      simp only [hv, hf, Bool.and_true]
      rw [← rowCells_eq f hf o y e hsz hfz he e4 k (x + 1) (j + 1) (p.set j 0 hj) (s + 4) (g + 1)
        (d + 4) ok (by rw [Plane.size_eq]; exact hps ▸ hdz) (by omega) (by omega)
        (by rw [Plane.size_eq]; exact hps ▸ (by omega)) (by omega) (by omega) (by omega) (by omega)]
      congr 1
      exact store_eq_set p j 0 hj d h4 hd' hdz
    · simp only [hu, ↓reduceIte, ew, lsbOf_eq]
      rw [← rowCells_eq f hf o y e hsz hfz he e4 k (x + 1) (j + 1)
        (p.set j (f (loadCell o.plane.data s hs hsz) (o.lsbPlane x y)).1 hj) (s + 4) (g + 1) (d + 4)
        (ok && (f (loadCell o.plane.data s hs hsz) (o.lsbPlane x y)).2)
        (by rw [Plane.size_eq]; exact hps ▸ hdz) (by omega) (by omega)
        (by rw [Plane.size_eq]; exact hps ▸ (by omega)) (by omega) (by omega) (by omega) (by omega)]
      congr 1
      exact store_eq_set p j _ hj d h4 hd' hdz

/-- What `rowFast` checks before leaving `Nat` offsets: buffers below 4 GiB, and the row
inside the source, the flag words and the destination. -/
def RowFits (o : Tier1.CodeBlockOut) (y j : Nat) (p : Plane) : Prop :=
  o.plane.data.size ≤ 4294967295 ∧ o.flags.size ≤ 4294967295 ∧ p.data.size ≤ 4294967295 ∧
  4 * ((y + 1) * o.plane.width) ≤ o.plane.data.size ∧
  (y + 1) * (o.plane.width + 2) + o.plane.width + 1 ≤ o.flags.size ∧
  4 * (j + o.plane.width) ≤ p.data.size

instance (o : Tier1.CodeBlockOut) (y j : Nat) (p : Plane) : Decidable (RowFits o y j p) := by
  unfold RowFits; infer_instance

/-- The start and end offsets of a row that fits, as machine words. -/
private theorem RowFits.offsets {o : Tier1.CodeBlockOut} {y j : Nat} {p : Plane}
    (h : RowFits o y j p) :
    (4 * (y * o.plane.width)).toUSize.toNat = 4 * (y * o.plane.width) ∧
    (4 * ((y + 1) * o.plane.width)).toUSize.toNat = 4 * (y * o.plane.width) + 4 * o.plane.width ∧
    ((y + 1) * (o.plane.width + 2) + 1).toUSize.toNat = (y + 1) * (o.plane.width + 2) + 1 ∧
    (4 * j).toUSize.toNat = 4 * j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : (y + 1) * o.plane.width = y * o.plane.width + o.plane.width := Nat.succ_mul ..
  refine ⟨USize.toNat_ofNat_of_lt' (addressable (by omega)), ?_,
    USize.toNat_ofNat_of_lt' (addressable (by omega)),
    USize.toNat_ofNat_of_lt' (addressable (by omega))⟩
  exact (USize.toNat_ofNat_of_lt' (addressable (by omega))).trans (by omega)

/-- The end offset of a row that fits is inside the source. -/
private theorem RowFits.stop {o : Tier1.CodeBlockOut} {y j : Nat} {p : Plane}
    (h : RowFits o y j p) :
    (4 * ((y + 1) * o.plane.width)).toUSize.toNat ≤ o.plane.data.size := by
  rw [h.offsets.2.1]
  exact Nat.le_trans (Nat.le_of_eq (by rw [← Nat.mul_add, ← Nat.succ_mul])) h.2.2.2.1

/-- `blockRow` on a whole row through `rowCells`; `blockRow` itself if the row does not fit. -/
@[specialize] def rowFast (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (p0 p1 : Nat)
    (y j : Nat) (p : Plane) (ok : Bool) : Plane × Bool :=
  if h : RowFits o y j p then
    match p, h with
    | ⟨w, ht, dst, e⟩, h =>
      let r := rowCells f p0 p1 o.plane.data o.flags (4 * ((y + 1) * o.plane.width)).toUSize
        (addressable h.1) (addressable h.2.1) h.stop
        (by have := h.offsets; omega) dst (4 * (y * o.plane.width)).toUSize
        ((y + 1) * (o.plane.width + 2) + 1).toUSize (4 * j).toUSize ok (addressable h.2.2.1)
        (by have := h.offsets; omega) (by have := h.offsets; have := h.2.2.2.2.1; omega)
        (by have := h.offsets; have : 4 * (j + o.plane.width) ≤ dst.size := h.2.2.2.2.2; omega)
      (⟨w, ht, r.1, (size_rowCells ..).trans e⟩, r.2)
  else blockRow f o y o.plane.width 0 j p ok

/-- `blockRow` keeps the plane's shape. -/
private theorem blockRow_shape (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (y : Nat) :
    ∀ (k x j : Nat) (p : Plane) (ok : Bool), (blockRow f o y k x j p ok).1.width = p.width ∧
      (blockRow f o y k x j p ok).1.height = p.height
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, x, j, p, ok => by
    simp only [blockRow]
    split
    · exact blockRow_shape f o y k (x + 1) (j + 1) (p.set j _ _) _
    · exact blockRow_shape f o y k (x + 1) (j + 1) p _

/-- `rowFast` is `blockRow` on the whole row, for a kernel that maps zero to zero. -/
theorem rowFast_eq (f : Int32 → Nat → Int32 × Bool) (hf : ∀ l, f 0 l = (0, true))
    (o : Tier1.CodeBlockOut) (y j : Nat) (p : Plane) (ok : Bool) :
    rowFast f o (lastPlane o) (missedPlane o) y j p ok =
      blockRow f o y o.plane.width 0 j p ok := by
  unfold rowFast
  split
  · rename_i h
    obtain ⟨w, ht, dst, e⟩ := p
    dsimp only
    obtain ⟨o1, o2, o3, o4⟩ := h.offsets
    obtain ⟨hw, hh⟩ := blockRow_shape f o y o.plane.width 0 j ⟨w, ht, dst, e⟩ ok
    have := rowCells_eq f hf o y (4 * ((y + 1) * o.plane.width)).toUSize
      (addressable h.1) (addressable h.2.1) h.stop (by omega)
      o.plane.width 0 j ⟨w, ht, dst, e⟩ (4 * (y * o.plane.width)).toUSize
      ((y + 1) * (o.plane.width + 2) + 1).toUSize (4 * j).toUSize ok (addressable h.2.2.1)
      (by omega) (by have := h.2.2.2.2.1; omega)
      (by have : 4 * (j + o.plane.width) ≤ dst.size := h.2.2.2.2.2
          show _ ≤ dst.size
          omega) o1 (by omega) o3 o4
    dsimp only at this
    apply Prod.ext
    · exact Plane.ext_data hw.symm hh.symm (congrArg Prod.fst this :)
    · exact (congrArg Prod.snd this :)
  · rfl

/-- `blockRows` through `rowFast`; `p0`, `p1` are the block's `lastPlane` and `missedPlane`. -/
@[specialize] def rowsFast (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (p0 p1 : Nat)
    (px py : Nat) : Nat → Nat → Plane → Bool → Plane × Bool
  | 0, _, p, ok => (p, ok)
  | k + 1, y, p, ok =>
    let (p, ok) := rowFast f o p0 p1 y ((py + y) * p.width + px) p ok
    rowsFast f o p0 p1 px py k (y + 1) p ok

/-- `rowsFast` is `blockRows`, for a kernel that maps zero to zero. -/
theorem rowsFast_eq (f : Int32 → Nat → Int32 × Bool) (hf : ∀ l, f 0 l = (0, true))
    (o : Tier1.CodeBlockOut) (px py : Nat) : ∀ (k y : Nat) (p : Plane) (ok : Bool),
    rowsFast f o (lastPlane o) (missedPlane o) px py k y p ok = blockRows f o px py k y p ok
  | 0, _, _, _ => rfl
  | k + 1, y, p, ok => by
    simp only [rowsFast, blockRows, rowFast_eq f hf]
    exact rowsFast_eq f hf o px py k (y + 1) _ _

/-- The unshift keeps a zero magnitude. -/
private theorem unshift_zero (Mb s l : Nat) : (unshift Mb s (absU 0) l).1 = 0 := by
  have a : absU 0 = 0 := by decide
  unfold unshift
  rw [a]
  split
  · rename_i h; simp at h
  · split
    · exact UInt64.zero_and
    · rfl

/-- The reversible kernel maps zero to zero. -/
theorem revCoeff_zero (Mb s l : Nat) : revCoeff Mb s 0 l = (0, true) := by
  simp only [revCoeff, unshift_zero, beq_self_eq_true, ↓reduceIte]

/-- The irreversible kernel maps zero to zero. -/
theorem irrevCoeff_zero (k : IrrevConsts) (Mb s l : Nat) : irrevCoeff k Mb s 0 l = (0, true) := by
  simp only [irrevCoeff, unshift_zero, beq_self_eq_true, ↓reduceIte]

/-- `revCoeff` without a region of interest. The unshift would only keep `mb` and `s` alive
through the loop. -/
@[inline] def revPlain (v : Int32) (lsb : Nat) : Int32 × Bool :=
  let m := absU v
  if m == 0 then (0, true)
  else
    let half : UInt64 :=
      if lsb == 0 then 0 else if lsb ≤ 33 then (1 : UInt64) <<< (lsb - 1).toUInt64
      else 0x200000000
    satSigned (v < 0) (m + half)

/-- `irrevCoeff` without a region of interest. -/
@[inline] def irrevPlain (k : IrrevConsts) (v : Int32) (lsb : Nat) : Int32 × Bool :=
  let m := absU v
  if m == 0 then (0, true)
  else if lsb > 33 then (0, false)
  else
    let t := (m <<< (1 : UInt64)) + (1 : UInt64) <<< lsb.toUInt64
    satSigned (v < 0) (scaleMag k (t * k.mult))

/-- With `s = 0` the unshift is the identity. -/
theorem unshift_none (Mb : Nat) (m : UInt64) (lsb : Nat) : unshift Mb 0 m lsb = (m, lsb) := by
  unfold unshift
  by_cases h : m = 0
  · subst h; simp
  · simp [h]

/-- `revPlain` is `revCoeff` at `s = 0`. -/
theorem revPlain_eq (Mb : Nat) : revPlain = revCoeff Mb 0 := by
  funext v lsb; simp only [revPlain, revCoeff, unshift_none]

/-- `irrevPlain` is `irrevCoeff` at `s = 0`. -/
theorem irrevPlain_eq (k : IrrevConsts) (Mb : Nat) : irrevPlain k = irrevCoeff k Mb 0 := by
  funext v lsb; simp only [irrevPlain, irrevCoeff, unshift_none]

/-- `dequantBlock` with the row loop at machine-word offsets, and a kernel without the unshift for
blocks without a region of interest. Same checks, same errors. -/
def dequantBlockFast (dst : Plane) (tc : Rect) (nl r : Nat) (b : Band) (cb : Rect) (q : BandQuant)
    (F : Nat) (o : Tier1.CodeBlockOut) : Except Error (Plane × Bool) := do
  if dst.width ≠ tc.x1 - tc.x0 ∨ dst.height ≠ tc.y1 - tc.y0 then
    throw (.malformed loc "dequantisation: plane size differs from the tile-component")
  if r > nl then throw (.malformed loc s!"dequantisation: resolution {r} > NL = {nl}")
  let band := bandRect tc (bandLevel nl r) b
  if o.plane.width ≠ cb.x1 - cb.x0 ∨ o.plane.height ≠ cb.y1 - cb.y0 then
    throw (.malformed loc "dequantisation: code-block plane size differs from its rectangle")
  if cb.x0 < band.x0 ∨ cb.y0 < band.y0 ∨ band.x1 < cb.x1 ∨ band.y1 < cb.y1 then
    throw (.malformed loc "dequantisation: code-block outside its band")
  let (ox, oy) := bandOrigin tc nl r b
  let px := ox + (cb.x0 - band.x0)
  let py := oy + (cb.y0 - band.y0)
  let s := q.roiShift
  let mb := q.Mb
  if q.reversible then
    if s = 0 then
      return rowsFast revPlain o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true
    return rowsFast (revCoeff mb s) o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true
  else
    let k := irrevConsts q F
    if s = 0 then
      return rowsFast (irrevPlain k) o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true
    return rowsFast (irrevCoeff k mb s) o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true

/-- The compiled decoder runs `dequantBlockFast`; every proof about `dequantBlock` applies
unchanged. -/
@[csimp] theorem dequantBlock_eq_fast : @dequantBlock = @dequantBlockFast := by
  funext dst tc nl r b cb q F o
  unfold dequantBlock dequantBlockFast
  by_cases h : q.roiShift = 0
  · simp only [h, ↓reduceIte, revPlain_eq q.Mb, irrevPlain_eq _ q.Mb,
      rowsFast_eq _ (revCoeff_zero _ _), rowsFast_eq _ (irrevCoeff_zero _ _ _)]
  · simp only [h, ↓reduceIte, rowsFast_eq _ (revCoeff_zero _ _),
      rowsFast_eq _ (irrevCoeff_zero _ _ _)]

/-! ## Proofs: the kernels against `Spec.Quant` -/

/-- `absU` is the absolute value. -/
theorem absU_toNat (v : Int32) : (absU v).toNat = v.toInt.natAbs := by
  have h1 := v.toInt_lt
  have h2 := v.le_toInt
  unfold absU
  simp only
  split
  · rename_i hn
    rw [Int64.lt_iff_toInt_lt] at hn
    simp only [Int32.toInt_toInt64, Int64.toInt_zero] at hn
    have hle : (0 : Int64) ≤ -v.toInt64 := by
      rw [Int64.le_iff_toInt_le, Int64.toInt_neg]
      simp only [Int32.toInt_toInt64, Int64.toInt_zero]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
    rw [Int64.toNat_toUInt64_of_le hle, Int64.toNatClampNeg, Int64.toInt_neg]
    simp only [Int32.toInt_toInt64]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · rename_i hn
    rw [Int64.lt_iff_toInt_lt] at hn
    simp only [Int32.toInt_toInt64, Int64.toInt_zero] at hn
    have hle : (0 : Int64) ≤ v.toInt64 := by
      rw [Int64.le_iff_toInt_le]; simp only [Int32.toInt_toInt64, Int64.toInt_zero]; omega
    rw [Int64.toNat_toUInt64_of_le hle, Int64.toNatClampNeg]
    simp only [Int32.toInt_toInt64]; omega

/-- `m >>> s` on `UInt64` for `s < 64` is division by `2^s`. -/
theorem shr_toNat (m : UInt64) (s : Nat) (hs : s < 64) :
    (m >>> s.toUInt64).toNat = m.toNat / 2 ^ s := by
  rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
    (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

/-- `1 <<< k` on `UInt64` for `k < 64` is `2^k`. -/
theorem shl1_toNat (k : Nat) (hk : k < 64) : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
    (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

/-- `unshift` is `Spec.Quant.roiUnshift` on (magnitude, last plane), for magnitudes
`< 2^63`. -/
theorem unshift_spec (Mb s : Nat) (m : UInt64) (lsb : Nat) (hm : m.toNat < 2 ^ 63) :
    (unshift Mb s m lsb).1.toNat =
      (if 2 ^ s ≤ m.toNat then m.toNat / 2 ^ s else m.toNat % 2 ^ Mb) ∧
    (unshift Mb s m lsb).2 = (if 2 ^ s ≤ m.toNat then lsb - s else lsb) := by
  have low : (if Mb < 64 then (m &&& ((1 : UInt64) <<< Mb.toUInt64 - 1), lsb) else (m, lsb)).1.toNat
        = m.toNat % 2 ^ Mb ∧
      (if Mb < 64 then (m &&& ((1 : UInt64) <<< Mb.toUInt64 - 1), lsb) else (m, lsb)).2 = lsb := by
    split
    · rename_i hb
      refine ⟨?_, rfl⟩
      have hp : 2 ^ Mb < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
      have h1 : 1 ≤ 2 ^ Mb := Nat.two_pow_pos _
      have e : ((1 : UInt64) <<< Mb.toUInt64 - 1).toNat = 2 ^ Mb - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by
          rw [UInt64.le_iff_toNat_le, shl1_toNat Mb hb]; exact h1), shl1_toNat Mb hb]; rfl
      rw [UInt64.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
    · refine ⟨(Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hm ?_)).symm, rfl⟩
      exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold unshift
  by_cases hs : s < 64
  · have hd : (m >>> s.toUInt64 != 0) = decide (2 ^ s ≤ m.toNat) := by
      have := shr_toNat m s hs
      by_cases h : 2 ^ s ≤ m.toNat
      · have hpos : 0 < m.toNat / 2 ^ s := Nat.div_pos h (Nat.two_pow_pos s)
        have hne : m >>> s.toUInt64 ≠ 0 := by
          intro h0; rw [h0] at this; simp at this; omega
        simp [hne, h]
      · have hz : m.toNat / 2 ^ s = 0 := Nat.div_eq_of_lt (by omega)
        have : m >>> s.toUInt64 = 0 := UInt64.toNat_inj.mp (by rw [this, hz]; rfl)
        simp [this, h]
    simp only [hs, true_and, hd, decide_eq_true_eq]
    split
    · exact ⟨shr_toNat m s hs, rfl⟩
    · exact low
  · have hlt : m.toNat < 2 ^ s :=
      Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    have hn : ¬ 2 ^ s ≤ m.toNat := by omega
    simp only [hs, hn, false_and, ↓reduceIte]
    exact low

/-- The spec coefficient `±|v|` with last plane `lsb` (sign of a zero is irrelevant). -/
def coeffOf (v : Int32) (lsb : Nat) : Coeff :=
  { sig := v ≠ 0, sign := decide (v.toInt < 0), mag := v.toInt.natAbs, lsbPlane := lsb }

/-- `coeffOf` has the signed value `v`. -/
theorem coeffOf_value (v : Int32) (lsb : Nat) : (coeffOf v lsb).value = v.toInt := by
  unfold coeffOf Spec.Tier1.Coeff.value
  by_cases h : v.toInt < 0 <;> simp [h] <;> omega

/-- `satSigned` is `DWT53.sat32` of the signed magnitude, with the flag "in range". -/
theorem satSigned_spec (neg : Bool) (r : UInt64) (R : Nat)
    (hR : r.toNat = R ∨ (2 ^ 31 < r.toNat ∧ 2 ^ 31 < R)) :
    (satSigned neg r).1 = DWT53.sat32 (if neg then -(R : Int) else R) ∧
    ((satSigned neg r).2 = true ↔
      (-2 ^ 31 ≤ (if neg then -(R : Int) else R) ∧ (if neg then -(R : Int) else R) < 2 ^ 31)) := by
  have hr := r.toNat_lt
  unfold satSigned DWT53.sat32
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : r ≤ 2147483647
    · have h' : r.toNat ≤ 2147483647 := by rw [UInt64.le_iff_toNat_le] at h; exact h
      have hRr : r.toNat = R := by omega
      simp only [h, ↓reduceIte]
      refine ⟨?_, by simp; omega⟩
      have hn1 : ¬ ((R : Int) < -2147483648) := by omega
      have hn2 : ¬ ((2147483647 : Int) < R) := by omega
      simp only [hn1, hn2, ↓reduceIte]
      apply Int32.toInt_inj.mp
      rw [Int64.toInt_toInt32, Int64.toInt_ofNat_of_lt (by omega),
        Int32.toInt_ofInt_of_le (by omega) (by omega)]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
    · have h' : ¬ r.toNat ≤ 2147483647 := by rw [UInt64.le_iff_toNat_le] at h; exact h
      have hR2 : 2147483647 < R := by omega
      simp only [h, ↓reduceIte]
      have hn1 : ¬ ((R : Int) < -2147483648) := by omega
      have hn2 : ((2147483647 : Int) < R) := by omega
      simp only [hn1, hn2, ↓reduceIte]
      exact ⟨trivial, by simp; omega⟩
  · simp only [↓reduceIte]
    by_cases h : r ≤ 2147483648
    · have h' : r.toNat ≤ 2147483648 := by rw [UInt64.le_iff_toNat_le] at h; exact h
      have hRr : r.toNat = R := by omega
      simp only [h, ↓reduceIte]
      refine ⟨?_, by simp; omega⟩
      have hn1 : ¬ (-(R : Int) < -2147483648) := by omega
      have hn2 : ¬ ((2147483647 : Int) < -(R : Int)) := by omega
      simp only [hn1, hn2, ↓reduceIte]
      apply Int32.toInt_inj.mp
      have e1 : (-(r.toNat : Int)).bmod (2 ^ 64) = -(r.toNat : Int) :=
        Int.bmod_eq_of_le (by omega) (by omega)
      have e2 : (-(r.toNat : Int)).bmod (2 ^ 32) = -(r.toNat : Int) :=
        Int.bmod_eq_of_le (by omega) (by omega)
      rw [Int64.toInt_toInt32, show (Int64.ofNat r.toNat).neg = -(Int64.ofNat r.toNat) from rfl,
        Int64.toInt_neg, Int64.toInt_ofNat_of_lt (by omega), e1, e2,
        Int32.toInt_ofInt_of_le (by omega) (by omega)]
      omega
    · have h' : ¬ r.toNat ≤ 2147483648 := by rw [UInt64.le_iff_toNat_le] at h; exact h
      have hR2 : 2147483648 < R := by omega
      simp only [h, ↓reduceIte]
      have hn1 : (-(R : Int) < -2147483648) := by omega
      simp only [hn1, ↓reduceIte]
      exact ⟨trivial, by simp; omega⟩

/-- **Reversible kernel = spec.** `revCoeff Mb s v lsb` is `Spec.Quant.dequantRev Mb s c`
saturated to `Int32`, for every spec coefficient `c` with value `v` and last plane `lsb`
(e.g. the Tier-1 spec coefficient at the same position, by C3); the flag says that no
saturation happened. -/
theorem revCoeff_eq (Mb s : Nat) (v : Int32) (c : Coeff) (hv : c.value = v.toInt) :
    (revCoeff Mb s v c.lsbPlane).1 = DWT53.sat32 (Spec.Quant.dequantRev Mb s c) ∧
    ((revCoeff Mb s v c.lsbPlane).2 = true ↔
      (-2 ^ 31 ≤ Spec.Quant.dequantRev Mb s c ∧ Spec.Quant.dequantRev Mb s c < 2 ^ 31)) := by
  rw [Spec.Quant.dequantRev_congr Mb s c (coeffOf v c.lsbPlane) (by rw [hv, coeffOf_value]) rfl]
  have hab := absU_toNat v
  have h1 := v.toInt_lt
  have h2 := v.le_toInt
  have hmlt : (absU v).toNat < 2 ^ 63 := by omega
  obtain ⟨hu1, hu2⟩ := unshift_spec Mb s (absU v) c.lsbPlane hmlt
  have hcs : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).sign = decide (v.toInt < 0) := by
    unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  unfold revCoeff Spec.Quant.dequantRev
  generalize hml : unshift Mb s (absU v) c.lsbPlane = ml at hu1 hu2
  obtain ⟨m, l⟩ := ml
  simp only at hu1 hu2 ⊢
  rw [hab] at hu1
  have hcm : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).mag = m.toNat := by
    rw [hu1]; unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  have hcl : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).lsbPlane = l := by
    rw [hu2, hab]; unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  generalize Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane) = c' at hcs hcm hcl
  unfold Spec.Quant.reconstructRev
  rw [hcs, hcm, hcl]
  have hmb : m.toNat ≤ 2 ^ 31 := by
    rw [hu1]; split
    · exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
    · exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  by_cases hm0 : m = 0
  · have : m.toNat = 0 := by rw [hm0]; rfl
    simp only [hm0, beq_self_eq_true, ↓reduceIte]
    constructor <;> simp [DWT53.sat32]
  · have hmn : m.toNat ≠ 0 := fun h => hm0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
    simp only [beq_iff_eq, hm0, ↓reduceIte, hmn]
    have hneg : (v < 0) = decide (v.toInt < 0) := by
      simp [Int32.lt_iff_toInt_lt]
    -- the half term
    have key : ∀ (half : UInt64), (m + half).toNat = m.toNat + 2 ^ l / 2 ∨
        (2 ^ 31 < (m + half).toNat ∧ 2 ^ 31 < m.toNat + 2 ^ l / 2) →
        (satSigned (decide (v < 0)) (m + half)).1 =
          DWT53.sat32 (if decide (v.toInt < 0) = true then -((m.toNat + 2 ^ l / 2 : Nat) : Int)
            else ((m.toNat + 2 ^ l / 2 : Nat) : Int)) ∧
        ((satSigned (decide (v < 0)) (m + half)).2 = true ↔
          (-2 ^ 31 ≤ (if decide (v.toInt < 0) = true then -((m.toNat + 2 ^ l / 2 : Nat) : Int)
            else ((m.toNat + 2 ^ l / 2 : Nat) : Int)) ∧
           (if decide (v.toInt < 0) = true then -((m.toNat + 2 ^ l / 2 : Nat) : Int)
            else ((m.toNat + 2 ^ l / 2 : Nat) : Int)) < 2 ^ 31)) := by
      intro half hh
      have hs := satSigned_spec (decide (v < 0)) (m + half) (m.toNat + 2 ^ l / 2) hh
      have hd : decide (v < 0) = decide (v.toInt < 0) := by
        simp [Int32.lt_iff_toInt_lt]
      rw [hd] at hs
      exact hs
    have hcast : ∀ b : Bool, (if b = true then -((m.toNat : Int) + ((2 ^ l / 2 : Nat) : Int))
        else (m.toNat : Int) + ((2 ^ l / 2 : Nat) : Int)) =
        (if b = true then -((m.toNat + 2 ^ l / 2 : Nat) : Int)
          else ((m.toNat + 2 ^ l / 2 : Nat) : Int)) := by
      intro b; push_cast; rfl
    rw [hcast]
    apply key
    by_cases hl0 : l = 0
    · left
      subst hl0
      simp
    · simp only [hl0, ↓reduceIte]
      by_cases hl : l ≤ 33
      · left
        simp only [hl, ↓reduceIte, UInt64.toNat_add]
        rw [shl1_toNat _ (by omega)]
        have hp : 2 ^ l / 2 = 2 ^ (l - 1) := by
          obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
          rw [hk, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]; rfl
        have : 2 ^ (l - 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [hp]; exact Nat.mod_eq_of_lt (by omega)
      · right
        simp only [hl, ↓reduceIte, UInt64.toNat_add]
        have : 2 ^ 33 ≤ 2 ^ l / 2 := by
          obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
          rw [hk, show 2 ^ (k + 1) = 2 ^ k * 2 by rw [Nat.pow_succ], Nat.mul_div_cancel _ (by decide)]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have h8 : (8589934592 : UInt64).toNat = 8589934592 := rfl
        rw [h8, Nat.mod_eq_of_lt (by omega)]
        omega

/-- `DWT53.sat32` is the identity on the `Int32` range. -/
theorem sat32_toInt (z : Int) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : (DWT53.sat32 z).toInt = z := by
  unfold DWT53.sat32
  simp only [show ¬ z < -2147483648 by omega, show ¬ ((2147483647 : Int) < z) by omega,
    ↓reduceIte]
  exact Int32.toInt_ofInt_of_le (by omega) (by omega)

/-- A rounding bound in `Rat`: `|r − n/P| ≤ 1/2` from `|r·P − n| ≤ P/2`. -/
theorem half_bound (r n P : Rat) (hP : 0 < P) (h1 : r * P ≤ n + P / 2)
    (h2 : n - P / 2 ≤ r * P) : r - n / P ≤ 1 / 2 ∧ -(1 / 2) ≤ r - n / P := by
  have hx : (r - n / P) * P = r * P - n := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.div_mul_cancel (Rat.ne_of_gt hP),
      ← Rat.sub_eq_add_neg]
  constructor
  · apply Rat.not_lt.mp
    intro hlt
    have := (Rat.mul_lt_mul_right hP).mpr hlt
    grind
  · apply Rat.not_lt.mp
    intro hlt
    have := (Rat.mul_lt_mul_right hP).mpr hlt
    grind

/-- `(a·c)/(b·c) = a/b` for `c ≠ 0`. -/
theorem mul_div_mul_right' (a b c : Rat) (hc : c ≠ 0) : (a * c) / (b * c) = a / b := by grind

/-- The exact fixed-point value: `(M + 2^l/2)·Δ·2^F = n·2^(R+F) / 2^(ε+12)` with
`n = (2M + 2^l)(2^11 + μ)` (E-3 with gain folded into `R`). -/
theorem scaled_value (M l R F e mu : Nat) :
    ((M : Rat) + ((2 ^ l : Nat) : Rat) / 2) * Spec.Quant.stepSize R 0 e mu * ((2 ^ F : Nat) : Rat) =
      (((2 * M + 2 ^ l) * (2048 + mu) * 2 ^ (R + F) : Nat) : Rat) / ((2 ^ (e + 12) : Nat) : Rat) := by
  unfold Spec.Quant.stepSize
  have h1 : ((2 ^ (e + 12) : Nat) : Rat) = ((2 ^ (e + 11) : Nat) : Rat) * 2 := by
    rw [show e + 12 = (e + 11) + 1 from rfl, Nat.pow_succ]; push_cast; rfl
  have hp : ((2 ^ (e + 11) : Nat) : Rat) ≠ 0 := by
    have : 0 < 2 ^ (e + 11) := Nat.two_pow_pos _
    exact_mod_cast Nat.ne_of_gt this
  rw [h1, Nat.add_zero, Nat.pow_add 2 R F]
  push_cast
  generalize ((2 : Rat) ^ (e + 11)) = P at hp ⊢
  grind

/-- **Irreversible kernel error bound (C8 for dequantisation).** For every spec coefficient
`c` with value `v` and last plane `lsb` (by C3, the Tier-1 spec coefficient at the same
position), if the kernel reports no saturation, its output differs from the exact
`dequantIrrev Mb s Δb c · 2^F` by at most `1/2` (one half unit in the last place of the
`F`-bit fixed point). -/
theorem irrevCoeff_bound (q : BandQuant) (F Mb s : Nat) (v : Int32) (c : Coeff)
    (hv : c.value = v.toInt) (hmu : q.mantissa < 2048)
    (hok : (irrevCoeff (irrevConsts q F) Mb s v c.lsbPlane).2 = true) :
    ((irrevCoeff (irrevConsts q F) Mb s v c.lsbPlane).1.toInt : Rat) -
        Spec.Quant.dequantIrrevScaled Mb s q.delta F c ≤ 1 / 2 ∧
      -(1 / 2) ≤ ((irrevCoeff (irrevConsts q F) Mb s v c.lsbPlane).1.toInt : Rat) -
        Spec.Quant.dequantIrrevScaled Mb s q.delta F c := by
  unfold Spec.Quant.dequantIrrevScaled
  rw [Spec.Quant.dequantIrrev_congr Mb s q.delta c (coeffOf v c.lsbPlane)
    (by rw [hv, coeffOf_value]) rfl]
  have hab := absU_toNat v
  have h1 := v.toInt_lt
  have h2 := v.le_toInt
  have hmlt : (absU v).toNat < 2 ^ 63 := by omega
  obtain ⟨hu1, hu2⟩ := unshift_spec Mb s (absU v) c.lsbPlane hmlt
  have hcs : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).sign = decide (v.toInt < 0) := by
    unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  unfold irrevCoeff at hok ⊢
  unfold Spec.Quant.dequantIrrev
  generalize hml : unshift Mb s (absU v) c.lsbPlane = ml at hu1 hu2 hok
  obtain ⟨m, l⟩ := ml
  simp only at hu1 hu2 hok ⊢
  rw [hab] at hu1
  have hcm : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).mag = m.toNat := by
    rw [hu1]; unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  have hcl : (Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane)).lsbPlane = l := by
    rw [hu2, hab]; unfold Spec.Quant.roiUnshift coeffOf; split <;> rfl
  generalize Spec.Quant.roiUnshift Mb s (coeffOf v c.lsbPlane) = c' at hcs hcm hcl
  unfold Spec.Quant.reconstructIrrev
  rw [hcs, hcm, hcl]
  have hmb : m.toNat ≤ 2 ^ 31 := by
    rw [hu1]; split
    · exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
    · exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  by_cases hm0 : m = 0
  · have : m.toNat = 0 := by rw [hm0]; rfl
    simp only [hm0, beq_self_eq_true, ↓reduceIte]
    simp only [Int32.toInt_zero]
    constructor <;> grind
  · have hmn : m.toNat ≠ 0 := fun h => hm0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
    simp only [beq_iff_eq, hm0, ↓reduceIte, hmn] at hok ⊢
    by_cases hl : l > 33
    · simp [hl] at hok
    · simp only [hl, ↓reduceIte] at hok ⊢
      -- the integer `n`
      have ht : ((m <<< (1 : UInt64)) + (1 : UInt64) <<< l.toUInt64).toNat = 2 * m.toNat + 2 ^ l := by
        have e1 : (m <<< (1 : UInt64)).toNat = 2 * m.toNat := by
          rw [UInt64.toNat_shiftLeft]
          simp only [UInt64.toNat_one, Nat.one_mod, Nat.shiftLeft_eq, Nat.pow_one]
          omega
        rw [UInt64.toNat_add, shl1_toNat l (by omega), e1]
        have : 2 ^ l ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mod_eq_of_lt (by omega)
      have hmult : (irrevConsts q F).mult.toNat = 2048 + q.mantissa := by
        simp only [irrevConsts, Nat.toUInt64_eq, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt hmu]; exact Nat.mod_eq_of_lt (by omega)
      generalize hT : (m <<< (1 : UInt64)) + (1 : UInt64) <<< l.toUInt64 = t at ht hok ⊢
      have hN : (t * (irrevConsts q F).mult).toNat = (2 * m.toNat + 2 ^ l) * (2048 + q.mantissa) := by
        rw [UInt64.toNat_mul, ht, hmult]
        have : 2 ^ l ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mod_eq_of_lt (by
          have : (2 * m.toNat + 2 ^ l) * (2048 + q.mantissa) ≤ (2 ^ 32 + 2 ^ 33) * 4096 :=
            Nat.mul_le_mul (by omega) (by omega)
          omega)
      have hNb : (2 * m.toNat + 2 ^ l) * (2048 + q.mantissa) < 2 ^ 46 := by
        have : 2 ^ l ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
        have : (2 * m.toNat + 2 ^ l) * (2048 + q.mantissa) ≤ (2 ^ 32 + 2 ^ 33) * 4095 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      generalize hn : t * (irrevConsts q F).mult = n at hN hok ⊢
      generalize hNdef : (2 * m.toNat + 2 ^ l) * (2048 + q.mantissa) = N at hN hNb
      -- the satSigned step
      generalize hr : scaleMag (irrevConsts q F) n = r at hok ⊢
      obtain ⟨hs1, hs2⟩ := satSigned_spec (decide (v < 0)) r r.toNat (Or.inl rfl)
      have hin := hs2.mp hok
      have hz : ((satSigned (decide (v < 0)) r).1.toInt : Int) =
          (if decide (v < 0) = true then -(r.toNat : Int) else r.toNat) := by
        rw [hs1]; exact sat32_toInt _ hin.1 hin.2
      rw [hz]
      have hd : decide (v < 0) = decide (v.toInt < 0) := by simp [Int32.lt_iff_toInt_lt]
      rw [hd]
      -- the exact value
      have hX : ((m.toNat : Rat) + ((2 ^ l : Nat) : Rat) / 2) * q.delta * ((2 ^ F : Nat) : Rat) =
          ((N * 2 ^ (q.range + F) : Nat) : Rat) / ((2 ^ (q.exponent + 12) : Nat) : Rat) := by
        unfold Spec.Quant.BandQuant.delta
        rw [scaled_value, ← hNdef]
      -- magnitude bound: |r − X| ≤ 1/2
      have hmag : (r.toNat : Rat) - ((N * 2 ^ (q.range + F) : Nat) : Rat) /
            ((2 ^ (q.exponent + 12) : Nat) : Rat) ≤ 1 / 2 ∧
          -(1 / 2) ≤ (r.toNat : Rat) - ((N * 2 ^ (q.range + F) : Nat) : Rat) /
            ((2 ^ (q.exponent + 12) : Nat) : Rat) := by
        have hin' := hin
        unfold scaleMag irrevConsts at hr
        simp only at hr
        by_cases hup : q.exponent + 12 ≤ q.range + F
        · simp only [hup, decide_true, ↓reduceIte] at hr
          by_cases hc : q.range + F - (q.exponent + 12) < 64 ∧
              n ≤ (0x7FFFFFFF : UInt64) >>> (q.range + F - (q.exponent + 12)).toUInt64
          · simp only [hc, and_self, ↓reduceIte] at hr
            have hsh := shr_toNat (0x7FFFFFFF : UInt64) _ hc.1
            have hle := hc.2
            rw [UInt64.le_iff_toNat_le, hsh, hN] at hle
            have h7 : (0x7FFFFFFF : UInt64).toNat = 2147483647 := rfl
            rw [h7] at hle
            have hrN : r.toNat = N * 2 ^ (q.range + F - (q.exponent + 12)) := by
              rw [← hr, UInt64.toNat_shiftLeft, hN, Nat.toUInt64_eq, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (by omega : q.range + F - (q.exponent + 12) < 2 ^ 64),
                Nat.mod_eq_of_lt hc.1, Nat.shiftLeft_eq]
              apply Nat.mod_eq_of_lt
              have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hle
              omega
            have hexp : ((N * 2 ^ (q.range + F) : Nat) : Rat) / ((2 ^ (q.exponent + 12) : Nat) : Rat)
                = (r.toNat : Rat) := by
              generalize he : q.range + F - (q.exponent + 12) = e at hrN
              have hsum : q.range + F = e + (q.exponent + 12) := by omega
              rw [hrN, hsum, Nat.pow_add, ← Nat.mul_assoc]
              have hp : ((2 ^ (q.exponent + 12) : Nat) : Rat) ≠ 0 := by
                have : 0 < 2 ^ (q.exponent + 12) := Nat.two_pow_pos _
                exact_mod_cast Nat.ne_of_gt this
              rw [Rat.natCast_mul]
              exact Rat.mul_div_cancel hp
            rw [hexp]; constructor <;> grind
          · simp only [hc, ↓reduceIte] at hr
            have : r.toNat = 0x10000000000 := by rw [← hr]; rfl
            simp only [this] at hin; omega
        · simp only [hup, decide_false, Bool.false_eq_true, ↓reduceIte] at hr
          have hP : (0 : Rat) < ((2 ^ (q.exponent + 12 - (q.range + F)) : Nat) : Rat) := by
            have : 0 < 2 ^ (q.exponent + 12 - (q.range + F)) := Nat.two_pow_pos _
            exact_mod_cast this
          have hdiv : ((N * 2 ^ (q.range + F) : Nat) : Rat) / ((2 ^ (q.exponent + 12) : Nat) : Rat)
              = (N : Rat) / ((2 ^ (q.exponent + 12 - (q.range + F)) : Nat) : Rat) := by
            generalize he : q.exponent + 12 - (q.range + F) = e at hP ⊢
            have hsum : q.exponent + 12 = e + (q.range + F) := by omega
            rw [hsum, Nat.pow_add 2 e (q.range + F), Rat.natCast_mul, Rat.natCast_mul]
            have hp1 : ((2 ^ (q.range + F) : Nat) : Rat) ≠ 0 := by
              have : 0 < 2 ^ (q.range + F) := Nat.two_pow_pos _
              exact_mod_cast Nat.ne_of_gt this
            exact mul_div_mul_right' _ _ _ hp1
          rw [hdiv]
          generalize hdd : q.exponent + 12 - (q.range + F) = d at hP hr
          have hd1 : 1 ≤ d := by omega
          apply half_bound _ _ _ hP
          · by_cases h48 : 48 ≤ d
            · simp only [h48, ↓reduceIte] at hr
              rw [← hr]
              have : 2 ^ 47 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have hh : ((2 ^ d : Nat) : Rat) / 2 = ((2 ^ (d - 1) : Nat) : Rat) := by
                rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; push_cast; grind
              rw [hh]; simp
              have : (0 : Rat) ≤ (N : Rat) := by exact_mod_cast Nat.zero_le N
              have : (0 : Rat) ≤ ((2 ^ (d - 1) : Nat) : Rat) := by exact_mod_cast Nat.zero_le _
              grind
            · simp only [h48, ↓reduceIte] at hr
              have hrv : r.toNat = (N + 2 ^ (d - 1)) / 2 ^ d := by
                rw [← hr, shr_toNat _ _ (by omega), UInt64.toNat_add, shl1_toNat _ (by omega), hN]
                have : 2 ^ (d - 1) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)
                rw [Nat.mod_eq_of_lt (by omega)]
              have hh : ((2 ^ d : Nat) : Rat) / 2 = ((2 ^ (d - 1) : Nat) : Rat) := by
                rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; push_cast; grind
              rw [hh, hrv]
              have := Nat.div_mul_le_self (N + 2 ^ (d - 1)) (2 ^ d)
              have : (((N + 2 ^ (d - 1)) / 2 ^ d * 2 ^ d : Nat) : Rat) ≤
                  ((N + 2 ^ (d - 1) : Nat) : Rat) := by exact_mod_cast this
              push_cast at this ⊢
              exact this
          · by_cases h48 : 48 ≤ d
            · simp only [h48, ↓reduceIte] at hr
              rw [← hr]
              have : N < 2 ^ (d - 1) := by
                have : 2 ^ 47 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hh : ((2 ^ d : Nat) : Rat) / 2 = ((2 ^ (d - 1) : Nat) : Rat) := by
                rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; push_cast; grind
              rw [hh]
              have : (N : Rat) ≤ ((2 ^ (d - 1) : Nat) : Rat) := by exact_mod_cast Nat.le_of_lt this
              simp; grind
            · simp only [h48, ↓reduceIte] at hr
              have hrv : r.toNat = (N + 2 ^ (d - 1)) / 2 ^ d := by
                rw [← hr, shr_toNat _ _ (by omega), UInt64.toNat_add, shl1_toNat _ (by omega), hN]
                have : 2 ^ (d - 1) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)
                rw [Nat.mod_eq_of_lt (by omega)]
              have hh : ((2 ^ d : Nat) : Rat) / 2 = ((2 ^ (d - 1) : Nat) : Rat) := by
                rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; push_cast; grind
              rw [hh, hrv]
              have hlt := Nat.lt_div_mul_add (a := N + 2 ^ (d - 1)) (Nat.two_pow_pos d)
              have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
                rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_comm]
              have : N ≤ (N + 2 ^ (d - 1)) / 2 ^ d * 2 ^ d + 2 ^ (d - 1) := by omega
              have : ((N : Nat) : Rat) ≤ (((N + 2 ^ (d - 1)) / 2 ^ d * 2 ^ d + 2 ^ (d - 1) : Nat) : Rat) := by
                exact_mod_cast this
              push_cast at this ⊢
              grind
      cases decide (v.toInt < 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hX]; push_cast at hmag ⊢; exact hmag
      · simp only [↓reduceIte]
        rw [show -(((m.toNat : Rat) + ((2 ^ l : Nat) : Rat) / 2) * q.delta) * ((2 ^ F : Nat) : Rat) =
          -(((m.toNat : Rat) + ((2 ^ l : Nat) : Rat) / 2) * q.delta * ((2 ^ F : Nat) : Rat)) by grind,
          hX]
        push_cast at hmag ⊢
        constructor <;> grind

end JPEG2000.Quant
