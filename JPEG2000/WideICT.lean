import JPEG2000.WideQuant
import JPEG2000.WideReversible

/-!
# Wide inverse ICT (Plan.md §§4, 5.1, 5.4, 7; T.800 G.3, G-11 to G-13)

The three reconstructed tile-components carry the binary precision selected before
dequantisation. The decimal matrix is exact at denominator 100000. Rounding each
complete row once leaves its output at the same binary precision for G.1.
-/

namespace JPEG2000.WideICT

open Tier2.Geometry (rectArea)
open WideReversible (SameShape)

/-- A spatial plane whose integer cells denote multiples of `2⁻ᶠ`. -/
structure Component extends WideQuant.Plane where
  /-- Binary fractional bits of every cell. -/
  fracBits : Nat

/-- Round a signed numerator over 100000 to nearest, with ties towards positive infinity. -/
@[inline] def roundRow (n : Int) : Int := (n + 50000) / 100000

/-- Red row of G.3 on fixed-point luma and red chroma. -/
@[inline] def red (y cr : Int) : Int := roundRow (100000 * y + 140200 * cr)

/-- Green row of G.3, rounding after both chroma contributions. -/
@[inline] def green (y cb cr : Int) : Int := roundRow (100000 * y - 34413 * cb - 71414 * cr)

/-- Blue row of G.3 on fixed-point luma and blue chroma. -/
@[inline] def blue (y cb : Int) : Int := roundRow (100000 * y + 177200 * cb)

/-! ### Fixed-width rows (task 8.2e)

On `Int32` inputs every row numerator stays below `2^50` in magnitude, so the rows can be
evaluated in `Int64` without the arbitrary-precision `Int` arithmetic of `red`/`green`/`blue`.
`roundRow64` adds `50000 + 100000·2^40` to make the numerator nonnegative, divides (truncating
and flooring agree there) and removes the `2^40` offset again. -/

/-- `roundRow` in `Int64`, exact for numerators of magnitude at most `2^51`
(`roundRow64_toInt`). -/
@[inline] def roundRow64 (n : Int64) : Int64 :=
  (n + 109951162777650000) / 100000 - 1099511627776

/-- `roundRow64` is `roundRow` on numerators of magnitude at most `2^51`. -/
theorem roundRow64_toInt (n : Int64) (h1 : -2251799813685248 ≤ n.toInt)
    (h2 : n.toInt ≤ 2251799813685248) : (roundRow64 n).toInt = roundRow n.toInt := by
  unfold roundRow64 roundRow
  have e1 : (109951162777650000 : Int64).toInt = 109951162777650000 := rfl
  have e2 : (100000 : Int64).toInt = 100000 := rfl
  have e3 : (1099511627776 : Int64).toInt = 1099511627776 := rfl
  rw [Int64.toInt_sub, Int64.toInt_div, Int64.toInt_add, e1, e2, e3]
  rw [Int.bmod_eq_of_le (n := n.toInt + 109951162777650000) (by omega) (by omega)]
  rw [Int.tdiv_eq_ediv]
  simp only [show 0 ≤ n.toInt + 109951162777650000 by omega, true_or, ↓reduceIte, Int.add_zero]
  rw [Int.bmod_eq_of_le (n := (n.toInt + 109951162777650000) / 100000) (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- `red` on `Int32` inputs with `Int64` intermediates (`red64_toInt`). -/
@[inline] def red64 (y cr : Int32) : Int64 :=
  roundRow64 (100000 * y.toInt64 + 140200 * cr.toInt64)

/-- `green` on `Int32` inputs with `Int64` intermediates (`green64_toInt`). -/
@[inline] def green64 (y cb cr : Int32) : Int64 :=
  roundRow64 (100000 * y.toInt64 - 34413 * cb.toInt64 - 71414 * cr.toInt64)

/-- `blue` on `Int32` inputs with `Int64` intermediates (`blue64_toInt`). -/
@[inline] def blue64 (y cb : Int32) : Int64 :=
  roundRow64 (100000 * y.toInt64 + 177200 * cb.toInt64)

/-- The `Int64` red row is exact on every pair of `Int32` inputs. -/
theorem red64_toInt (y cr : Int32) : (red64 y cr).toInt = red y.toInt cr.toInt := by
  have := y.toInt_lt; have := y.le_toInt; have := cr.toInt_lt; have := cr.le_toInt
  unfold red64 red
  have e1 : (100000 : Int64).toInt = 100000 := rfl
  have e2 : (140200 : Int64).toInt = 140200 := rfl
  have hs : (100000 * y.toInt64 + 140200 * cr.toInt64).toInt =
      100000 * y.toInt + 140200 * cr.toInt := by
    rw [Int64.toInt_add, Int64.toInt_mul, Int64.toInt_mul, e1, e2, Int32.toInt_toInt64,
      Int32.toInt_toInt64]
    rw [Int.bmod_eq_of_le (n := 100000 * y.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 140200 * cr.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  rw [roundRow64_toInt _ (by omega) (by omega), hs]

/-- The `Int64` green row is exact on every triple of `Int32` inputs. -/
theorem green64_toInt (y cb cr : Int32) :
    (green64 y cb cr).toInt = green y.toInt cb.toInt cr.toInt := by
  have := y.toInt_lt; have := y.le_toInt; have := cb.toInt_lt; have := cb.le_toInt
  have := cr.toInt_lt; have := cr.le_toInt
  unfold green64 green
  have e1 : (100000 : Int64).toInt = 100000 := rfl
  have e2 : (34413 : Int64).toInt = 34413 := rfl
  have e3 : (71414 : Int64).toInt = 71414 := rfl
  have hs : (100000 * y.toInt64 - 34413 * cb.toInt64 - 71414 * cr.toInt64).toInt =
      100000 * y.toInt - 34413 * cb.toInt - 71414 * cr.toInt := by
    rw [Int64.toInt_sub, Int64.toInt_sub, Int64.toInt_mul, Int64.toInt_mul, Int64.toInt_mul,
      e1, e2, e3, Int32.toInt_toInt64, Int32.toInt_toInt64, Int32.toInt_toInt64]
    rw [Int.bmod_eq_of_le (n := 100000 * y.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 34413 * cb.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 71414 * cr.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 100000 * y.toInt - 34413 * cb.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  rw [roundRow64_toInt _ (by omega) (by omega), hs]

/-- The `Int64` blue row is exact on every pair of `Int32` inputs. -/
theorem blue64_toInt (y cb : Int32) : (blue64 y cb).toInt = blue y.toInt cb.toInt := by
  have := y.toInt_lt; have := y.le_toInt; have := cb.toInt_lt; have := cb.le_toInt
  unfold blue64 blue
  have e1 : (100000 : Int64).toInt = 100000 := rfl
  have e2 : (177200 : Int64).toInt = 177200 := rfl
  have hs : (100000 * y.toInt64 + 177200 * cb.toInt64).toInt =
      100000 * y.toInt + 177200 * cb.toInt := by
    rw [Int64.toInt_add, Int64.toInt_mul, Int64.toInt_mul, e1, e2, Int32.toInt_toInt64,
      Int32.toInt_toInt64]
    rw [Int.bmod_eq_of_le (n := 100000 * y.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (n := 177200 * cb.toInt) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  rw [roundRow64_toInt _ (by omega) (by omega), hs]

/-- An ordered rectangle can represent an empty or nonempty component. -/
def Ordered (r : Header.Rect) : Prop := r.x0 ≤ r.x1 ∧ r.y0 ≤ r.y1

instance (r : Header.Rect) : Decidable (Ordered r) := by unfold Ordered; infer_instance

/-- Corresponding local coordinates have equal dimensions and all inputs use the same
binary scale. Each plane's vector already enforces its own raster length. -/
def Compatible (y cb cr : Component) : Prop :=
  SameShape y.rect cb.rect cr.rect ∧ Ordered y.rect ∧ Ordered cb.rect ∧ Ordered cr.rect ∧
    cb.fracBits = y.fracBits ∧ cr.fracBits = y.fracBits

instance (y cb cr : Component) : Decidable (Compatible y cb cr) := by
  unfold Compatible; infer_instance

/-- Materialise the three output rasters. Each retains its own component-grid origin,
and all carry the luma plane's common binary scale. -/
def colour (y cb cr : Component) (h : SameShape y.rect cb.rect cr.rect) :
    Component × Component × Component :=
  let hb : rectArea cb.rect = rectArea y.rect := by simp only [rectArea, h.1, h.2.1]
  let hr : rectArea cr.rect = rectArea y.rect := by simp only [rectArea, h.2.2.1, h.2.2.2]
  let r := Vector.ofFn fun i : Fin (rectArea y.rect) =>
    red y.samples[i] (cr.samples[i.val]'(by simpa only [hr] using i.isLt))
  let g := Vector.ofFn fun i : Fin (rectArea cb.rect) =>
    green (y.samples[i.val]'(by simpa only [hb] using i.isLt)) cb.samples[i]
      (cr.samples[i.val]'(by rw [hr, ← hb]; exact i.isLt))
  let b := Vector.ofFn fun i : Fin (rectArea cr.rect) =>
    blue (y.samples[i.val]'(by simpa only [hr] using i.isLt)) (cb.samples[i.val]'(by rw [hb, ← hr]; exact i.isLt))
  (⟨⟨y.rect, r⟩, y.fracBits⟩, ⟨⟨cb.rect, g⟩, y.fracBits⟩, ⟨⟨cr.rect, b⟩, y.fracBits⟩)

/-- Apply the wide ICT after checking the combined work budget, grid dimensions and
fixed-point precisions. The result is centred and ready for native G.1 output. -/
def ictInverse (L : Limits) (y cb cr : Component) : Except Error (Component × Component × Component) := do
  L.check (.at .mct) .workSamples (rectArea y.rect + rectArea cb.rect + rectArea cr.rect)
  if h : Compatible y cb cr then return colour y cb cr h.1
  else throw (.malformed (.at .mct) "incompatible wide ICT component grids or fractional bits")

end JPEG2000.WideICT
