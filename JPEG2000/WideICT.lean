import JPEG2000.WideQuant
import JPEG2000.WideReversible
import JPEG2000.WideWord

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

/-! ### Fixed-width rows on wide planes (task 9.17)

On samples in `[-2^59, 2^59]` the rows fit 64-bit words: writing a chroma sample as
`100000·a + b` leaves only `b` under the rounded division. `colourFast` chooses per sample
position between these rows and the reference ones. -/

open WideWord (toWord ofWord)

/-- `red` on words. The offset `10^18` makes the chroma sample nonnegative. -/
@[inline] def redWord (y cr : UInt64) : UInt64 :=
  let z := cr + 1000000000000000000
  y + 140200 * (z / 100000) + (140200 * (z % 100000) + 50000) / 100000 - 1402000000000000000

/-- `blue` on words. -/
@[inline] def blueWord (y cb : UInt64) : UInt64 :=
  let z := cb + 1000000000000000000
  y + 177200 * (z / 100000) + (177200 * (z % 100000) + 50000) / 100000 - 1772000000000000000

/-- `green` on words, from the negated chroma samples. -/
@[inline] def greenWord (y cb cr : UInt64) : UInt64 :=
  let u := 1000000000000000000 - cb
  let v := 1000000000000000000 - cr
  y + 34413 * (u / 100000) + 71414 * (v / 100000) +
    (34413 * (u % 100000) + 71414 * (v % 100000) + 50000) / 100000 - 1058270000000000000

/-- `x` lies in `[lo, hi]`. -/
@[inline] def within (lo hi x : Int) : Bool := decide (lo ≤ x) && decide (x ≤ hi)

private abbrev Small (x : Int) : Prop := -576460752303423488 ≤ x ∧ x ≤ 576460752303423488

private theorem split_row (n y c k r : Int) (h : n = 100000 * y + 100000 * c + r) (hk : k = y + c) :
    roundRow n = k + (r + 50000) / 100000 := by
  unfold roundRow; omega

/-- The wrapped sum `Y + A + B - C` is congruent to the sum of the parts. -/
private theorem row_word {Y A B C : UInt64} {y : Int} {a b c : Nat}
    (hY : (Y.toNat : Int) = y % 18446744073709551616) (hA : A.toNat = a) (hB : B.toNat = b)
    (_ : c < 18446744073709551616) (hC : C.toNat = c) :
    ((Y + A + B - C).toNat : Int) % 18446744073709551616 =
      (y + ((a : Int) - c) + b) % 18446744073709551616 := by
  have := C.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_add, hA, hB, hC]
  omega

private theorem redWord_eq {y cr : Int} (hy : Small y) (hc : Small cr) :
    ofWord (redWord (toWord y) (toWord cr)) = red y cr := by
  have ty := WideWord.toWord_toNat y
  have tc := WideWord.toWord_toNat cr
  obtain ⟨z, hz⟩ : ∃ z : Nat, (z : Int) = cr + 1000000000000000000 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have ez : (toWord cr + 1000000000000000000).toNat = z := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have e := split_row (100000 * y + 140200 * cr) y (140200 * ((z / 100000 : Nat) : Int) - 1402000000000000000)
    _ (140200 * ((z % 100000 : Nat) : Int)) (by omega) rfl
  unfold red
  rw [e]
  refine WideWord.ofWord_eq ?_ (by omega) (by omega)
  unfold redWord
  dsimp only
  generalize toWord cr + 1000000000000000000 = Z at ez ⊢
  have h1 : (140200 * (Z / 100000)).toNat = 140200 * (z / 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, ez, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h2 : ((140200 * (Z % 100000) + 50000) / 100000).toNat =
      (140200 * (z % 100000) + 50000) / 100000 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_add, ez,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  exact row_word ty h1 h2 (by decide) rfl

private theorem blueWord_eq {y cb : Int} (hy : Small y) (hc : Small cb) :
    ofWord (blueWord (toWord y) (toWord cb)) = blue y cb := by
  have ty := WideWord.toWord_toNat y
  have tc := WideWord.toWord_toNat cb
  obtain ⟨z, hz⟩ : ∃ z : Nat, (z : Int) = cb + 1000000000000000000 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have ez : (toWord cb + 1000000000000000000).toNat = z := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have e := split_row (100000 * y + 177200 * cb) y (177200 * ((z / 100000 : Nat) : Int) - 1772000000000000000)
    _ (177200 * ((z % 100000 : Nat) : Int)) (by omega) rfl
  unfold blue
  rw [e]
  refine WideWord.ofWord_eq ?_ (by omega) (by omega)
  unfold blueWord
  dsimp only
  generalize toWord cb + 1000000000000000000 = Z at ez ⊢
  have h1 : (177200 * (Z / 100000)).toNat = 177200 * (z / 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, ez, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h2 : ((177200 * (Z % 100000) + 50000) / 100000).toNat =
      (177200 * (z % 100000) + 50000) / 100000 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_add, ez,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  exact row_word ty h1 h2 (by decide) rfl

private theorem greenWord_eq {y cb cr : Int} (hy : Small y) (hb : Small cb) (hc : Small cr) :
    ofWord (greenWord (toWord y) (toWord cb) (toWord cr)) = green y cb cr := by
  have ty := WideWord.toWord_toNat y
  have tb := WideWord.toWord_toNat cb
  have tc := WideWord.toWord_toNat cr
  obtain ⟨u, hu⟩ : ∃ u : Nat, (u : Int) = 1000000000000000000 - cb := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨v, hv⟩ : ∃ v : Nat, (v : Int) = 1000000000000000000 - cr := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have eu : (1000000000000000000 - toWord cb).toNat = u := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have ev : (1000000000000000000 - toWord cr).toNat = v := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have e := split_row (100000 * y - 34413 * cb - 71414 * cr) y
    (34413 * ((u / 100000 : Nat) : Int) + 71414 * ((v / 100000 : Nat) : Int) - 1058270000000000000)
    _ (34413 * ((u % 100000 : Nat) : Int) + 71414 * ((v % 100000 : Nat) : Int)) (by omega) rfl
  unfold green
  rw [e]
  refine WideWord.ofWord_eq ?_ (by omega) (by omega)
  unfold greenWord
  dsimp only
  generalize 1000000000000000000 - toWord cb = U at eu ⊢
  generalize 1000000000000000000 - toWord cr = V at ev ⊢
  have h1 : (34413 * (U / 100000)).toNat = 34413 * (u / 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, eu, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h2 : (71414 * (V / 100000)).toNat = 71414 * (v / 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_div, ev, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h3 : (34413 * (U % 100000)).toNat = 34413 * (u % 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_mod, eu, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h4 : (71414 * (V % 100000)).toNat = 71414 * (v % 100000) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_mod, ev, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have h5 : (34413 * (U / 100000) + 71414 * (V / 100000)).toNat =
      34413 * (u / 100000) + 71414 * (v / 100000) := by
    rw [UInt64.toNat_add, h1, h2]; omega
  have h6 : ((34413 * (U % 100000) + 71414 * (V % 100000) + 50000) / 100000).toNat =
      (34413 * (u % 100000) + 71414 * (v % 100000) + 50000) / 100000 := by
    rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_add, h3, h4]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [UInt64.add_assoc (toWord y)]
  exact row_word ty h5 h6 (by decide) rfl

/-- Appends the rows of positions `i, i + 1, …` (`n` of them) to the three output rasters. -/
def rows (lo hi : Int) (y cb cr : Array Int) : Nat → Nat → Array Int → Array Int → Array Int →
    Array Int × Array Int × Array Int
  | 0, _, r, g, b => (r, g, b)
  | n + 1, i, r, g, b =>
    let p := y.getD i 0
    let q := cb.getD i 0
    let s := cr.getD i 0
    if within lo hi p && within lo hi q && within lo hi s then
      let p := toWord p
      let q := toWord q
      let s := toWord s
      rows lo hi y cb cr n (i + 1) (r.push (ofWord (redWord p s)))
        (g.push (ofWord (greenWord p q s))) (b.push (ofWord (blueWord p q)))
    else
      rows lo hi y cb cr n (i + 1) (r.push (red p s)) (g.push (green p q s)) (b.push (blue p q))

private theorem rows_eq {lo hi : Int} (hlo : -576460752303423488 ≤ lo) (hhi : hi ≤ 576460752303423488)
    (y cb cr : Array Int) : ∀ (n i : Nat) (r g b : Array Int),
    rows lo hi y cb cr n i r g b =
      (r ++ ((List.range' i n).map fun j => red (y.getD j 0) (cr.getD j 0)).toArray,
       g ++ ((List.range' i n).map fun j => green (y.getD j 0) (cb.getD j 0) (cr.getD j 0)).toArray,
       b ++ ((List.range' i n).map fun j => blue (y.getD j 0) (cb.getD j 0)).toArray) := by
  intro n
  induction n with
  | zero => intro i r g b; simp [rows]
  | succ n ih =>
    intro i r g b
    unfold rows
    dsimp only
    generalize ep : y.getD i 0 = p
    generalize eq : cb.getD i 0 = q
    generalize es : cr.getD i 0 = s
    split
    · rename_i h
      simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [ih, redWord_eq (by omega) (by omega), greenWord_eq (by omega) (by omega) (by omega),
        blueWord_eq (by omega) (by omega)]
      simp [List.range'_succ, ← ep, ← eq, ← es]
    · rw [ih]
      simp [List.range'_succ, ← ep, ← eq, ← es]

/-- The three filled rasters as components, with the luma plane's binary scale. -/
@[inline] def wrap (y cb cr : Component) (h : SameShape y.rect cb.rect cr.rect)
    (o : Array Int × Array Int × Array Int) : Component × Component × Component :=
  if hs : o.1.size = rectArea y.rect ∧ o.2.1.size = rectArea cb.rect ∧
      o.2.2.size = rectArea cr.rect then
    (⟨⟨y.rect, ⟨o.1, hs.1⟩⟩, y.fracBits⟩, ⟨⟨cb.rect, ⟨o.2.1, hs.2.1⟩⟩, y.fracBits⟩,
      ⟨⟨cr.rect, ⟨o.2.2, hs.2.2⟩⟩, y.fracBits⟩)
  else colour y cb cr h

/-- `colour` with 64-bit rows where the samples allow them (equal by `colour_eq_fast`). -/
def colourFast (y cb cr : Component) (h : SameShape y.rect cb.rect cr.rect) :
    Component × Component × Component :=
  let n := rectArea y.rect
  wrap y cb cr h (rows (-576460752303423488) 576460752303423488 y.samples.toArray
    cb.samples.toArray cr.samples.toArray n 0 (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n))

private theorem vector_ext {n m : Nat} (g : Fin n → Int) (a : Array Int) (hs : a.size = n)
    (f : Nat → Int) (_ : n = m) (ha : #[] ++ ((List.range' 0 m).map f).toArray = a)
    (e : ∀ i : Fin n, g i = f i.val) : Vector.ofFn g = ⟨a, hs⟩ := by
  subst ha
  apply Vector.ext
  intro i hi
  simp [e]

private theorem sample_getD {n : Nat} (v : Vector Int n) (i : Nat) (h : i < n) :
    v.toArray.getD i 0 = v[i] := by
  rw [← Array.getElem_eq_getD (h := by simpa using h)]; rfl

/-- The compiled decoder runs `colourFast`; it equals `colour` on every input. -/
@[csimp] theorem colour_eq_fast : @colour = @colourFast := by
  funext y cb cr h
  have hb : rectArea cb.rect = rectArea y.rect := by simp only [rectArea, h.1, h.2.1]
  have hr : rectArea cr.rect = rectArea y.rect := by simp only [rectArea, h.2.2.1, h.2.2.2]
  unfold colourFast
  dsimp only
  rw [rows_eq (by decide) (by decide)]
  generalize er : Array.mkEmpty (rectArea y.rect) ++ _ = r
  generalize eg : Array.mkEmpty (rectArea y.rect) ++ _ = g
  generalize eb : Array.mkEmpty (rectArea y.rect) ++ _ = b
  unfold wrap
  split
  rotate_left
  · rfl
  rename_i hs
  unfold colour
  dsimp only
  rw [vector_ext _ r hs.1 _ rfl er (fun i => by
      rw [sample_getD _ _ i.isLt, sample_getD _ _ (by rw [hr]; exact i.isLt)]; rfl),
    vector_ext _ g hs.2.1 _ hb eg (fun i => by
      have : i.val < rectArea y.rect := by rw [← hb]; exact i.isLt
      rw [sample_getD _ _ this, sample_getD _ _ i.isLt, sample_getD _ _ (by rw [hr]; exact this)]; rfl),
    vector_ext _ b hs.2.2 _ hr eb (fun i => by
      have : i.val < rectArea y.rect := by rw [← hr]; exact i.isLt
      rw [sample_getD _ _ this, sample_getD _ _ (by rw [hb]; exact this)])]

/-- Apply the wide ICT after checking the combined work budget, grid dimensions and
fixed-point precisions. The result is centred and ready for native G.1 output. -/
def ictInverse (L : Limits) (y cb cr : Component) : Except Error (Component × Component × Component) := do
  L.check (.at .mct) .workSamples (rectArea y.rect + rectArea cb.rect + rectArea cr.rect)
  if h : Compatible y cb cr then return colour y cb cr h.1
  else throw (.malformed (.at .mct) "incompatible wide ICT component grids or fractional bits")

end JPEG2000.WideICT
