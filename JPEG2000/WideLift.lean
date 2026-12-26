import JPEG2000.DWT53
import JPEG2000.WideWord

/-!
# Word-sized lifting for the wide inverse 9/7 (Plan.md §§3, 5.1, 5.4, 6; T.800 F.3, Table F.4)

`WideDWT97.synthesize` evaluates every lifting product in arbitrary precision. This file holds
the kernel that replaces it in compiled code when every coefficient lies in `[-2^56, 2^56]`
(task 9.17): one resolution level at a time, each pass over a whole raster of 64-bit cells.

* **Cells.** An `Array Nat` element is stored without allocation up to `2^63 - 1`. A cell holds
  the sample `x` as `x + 2^62` (`Holds`).
* **Products.** `mulDiv` computes `⌊(num·z + h) / den⌋` exactly, although `num·z` needs 111 bits: a
  quotient estimate from a 62-bit reciprocal is at most a few units low, so the remainder is
  exact modulo `2^64`.
* **Range.** One pass multiplies the largest magnitude by less than 32. The cells are checked
  against `2^56` before each of the two passes of a level (`bounded`); a failed check makes
  the caller use the reference.

`synthWith` and its proof `synthWith_spec` do not depend on the filter: `WideLift53` instantiates them for
the 5/3 (task 9.19).

The correctness statements are `filterH_spec` and `filterV_spec` (closed forms of a pass over a
raster); `WideDWT97` links them to the reference.
-/

namespace JPEG2000.WideLift

open DWT53 (lnb rnb srcIdx)

/-! ## Exact products -/

/-- `⌊(num·z + h) / den⌋`. `ch` and `cl` are the 31-bit limbs of `num / den`: its integer part at
scale `2^31`, and the next 31 bits. -/
@[inline] def mulDiv (num den h ch cl z : UInt64) : UInt64 :=
  let zh := z / 1073741824
  let zl := z % 1073741824
  let q := zh * ch / 2 + zh * cl / 4294967296 + zl * ch / 2147483648
  q + (num * z + h - q * den) / den

/-- Multiply by K (`c` holds the sample). -/
@[inline] def scaleEven (c _s : UInt64) : UInt64 :=
  mulDiv 1230174104914001 1000000000000000 500000000000000 2641778774 1064837484
    (c - 3411686018427387904) + 3135477092530586704

/-- Divide by K. -/
@[inline] def scaleOdd (c _s : UInt64) : UInt64 :=
  mulDiv 1000000000000000 1230174104914001 615087052457000 1745674567 121566563
    (c - 3135477092530586704) + 3411686018427387904

/-- The first lifting step; `s` is the sum of the two neighbour cells. -/
@[inline] def liftDelta (c s : UInt64) : UInt64 :=
  c + mulDiv 443506852043971 1000000000000000 500000000000000 952423712 1160463869
    (10423372036854775808 - s) - 532208222452765200

/-- The second lifting step. -/
@[inline] def liftGamma (c s : UInt64) : UInt64 :=
  c + mulDiv 882911075530934 1000000000000000 500000000000000 1896037097 731805912
    (10423372036854775808 - s) - 1059493290637120800

/-- The third lifting step. -/
@[inline] def liftBeta (c s : UInt64) : UInt64 :=
  c + mulDiv 52980118572961 1000000000000000 500000000000000 113773938 653983594
    (s - 8023372036854775808) - 63576142287553200

/-- The fourth lifting step. -/
@[inline] def liftAlpha (c s : UInt64) : UInt64 :=
  c + mulDiv 1586134342059924 1000000000000000 500000000000000 3406197563 225325636
    (s - 8023372036854775808) - 1903361210471908800

/-- `u` holds the sample `x`: it is `x + 2^62`. -/
def Holds (u : Nat) (x : Int) : Prop := (u : Int) = x + 4611686018427387904

/-- Sample magnitude at most `M`. -/
def Mag (M : Nat) (x : Int) : Prop := -(M : Int) ≤ x ∧ x ≤ M

private theorem mulDiv_core (num den h ch cl : Nat) (n d h' c l z : UInt64)
    (en : n.toNat = num) (ed : d.toNat = den) (eh : h'.toNat = h) (ec : c.toNat = ch)
    (el : l.toNat = cl) (hd : 0 < den)
    (h1 : z.toNat / 1073741824 * ch < 18446744073709551616)
    (h2 : z.toNat / 1073741824 * cl < 18446744073709551616)
    (h3 : z.toNat % 1073741824 * ch < 18446744073709551616)
    (q : Nat) (hq : q = z.toNat / 1073741824 * ch / 2 + z.toNat / 1073741824 * cl / 4294967296 +
      z.toNat % 1073741824 * ch / 2147483648)
    (lo : q * den ≤ num * z.toNat + h)
    (hi : num * z.toNat + h < q * den + 18446744073709551616)
    (small : (num * z.toNat + h) / den < 18446744073709551616) :
    (mulDiv n d h' c l z).toNat = (num * z.toNat + h) / den := by
  have hqs : q ≤ (num * z.toNat + h) / den := (Nat.le_div_iff_mul_le hd).mpr lo
  have e : (z / 1073741824 * c / 2 + z / 1073741824 * l / 4294967296 +
      z % 1073741824 * c / 2147483648).toNat = q := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod,
      UInt64.toNat_ofNat, ec, el, Nat.reducePow, Nat.reduceMod, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
    omega
  unfold mulDiv
  simp only
  generalize z / 1073741824 * c / 2 + z / 1073741824 * l / 4294967296 +
      z % 1073741824 * c / 2147483648 = Q at e
  have er : (n * z + h' - Q * d).toNat = num * z.toNat + h - q * den := by
    simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, en, ed, eh, e]
    generalize num * z.toNat = A at *
    generalize q * den = B at *
    omega
  rw [UInt64.toNat_add, UInt64.toNat_div, er, e, ed]
  have es : (num * z.toNat + h - q * den) / den = (num * z.toNat + h) / den - q := by
    rw [Nat.mul_comm q den, Nat.sub_mul_div]
  rw [es]
  omega

private theorem mulK (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 1230174104914001 1000000000000000 500000000000000 2641778774 1064837484 z).toNat =
      (1230174104914001 * z.toNat + 500000000000000) / 1000000000000000 :=
    mulDiv_core 1230174104914001 1000000000000000 500000000000000 2641778774 1064837484 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

private theorem mulKinv (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 1000000000000000 1230174104914001 615087052457000 1745674567 121566563 z).toNat =
      (1000000000000000 * z.toNat + 615087052457000) / 1230174104914001 :=
    mulDiv_core 1000000000000000 1230174104914001 615087052457000 1745674567 121566563 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

private theorem mulDelta (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 443506852043971 1000000000000000 500000000000000 952423712 1160463869 z).toNat =
      (443506852043971 * z.toNat + 500000000000000) / 1000000000000000 :=
    mulDiv_core 443506852043971 1000000000000000 500000000000000 952423712 1160463869 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

private theorem mulGamma (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 882911075530934 1000000000000000 500000000000000 1896037097 731805912 z).toNat =
      (882911075530934 * z.toNat + 500000000000000) / 1000000000000000 :=
    mulDiv_core 882911075530934 1000000000000000 500000000000000 1896037097 731805912 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

private theorem mulBeta (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 52980118572961 1000000000000000 500000000000000 113773938 653983594 z).toNat =
      (52980118572961 * z.toNat + 500000000000000) / 1000000000000000 :=
    mulDiv_core 52980118572961 1000000000000000 500000000000000 113773938 653983594 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

private theorem mulAlpha (z : UInt64) (hz : z.toNat < 2300000000000000000) :
    (mulDiv 1586134342059924 1000000000000000 500000000000000 3406197563 225325636 z).toNat =
      (1586134342059924 * z.toNat + 500000000000000) / 1000000000000000 :=
    mulDiv_core 1586134342059924 1000000000000000 500000000000000 3406197563 225325636 _ _ _ _ _ _ rfl rfl rfl rfl rfl
      (by decide) (by omega) (by omega) (by omega) _ rfl (by omega) (by omega) (by omega)

/-- A magnitude bound used for the operands of every product. -/
abbrev Operand (v : Int) : Prop := -1099511627776000000 ≤ v ∧ v ≤ 1099511627776000000

theorem scaleEven_holds {c s : UInt64} {x : Int} (h : Holds c.toNat x) (b : Operand x) :
    Holds (scaleEven c s).toNat ((1230174104914001 * x + 500000000000000) / 1000000000000000) := by
  unfold Holds Operand at *
  have e : ((c - 3411686018427387904).toNat : Int) = x + 1200000000000000000 := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulK (c - 3411686018427387904) (by omega)
  have sh := Int.add_mul_ediv_right (1230174104914001 * x + 500000000000000) 1476208925896801200
    (c := 1000000000000000) (by decide)
  rw [show 1230174104914001 * x + 500000000000000 + 1476208925896801200 * 1000000000000000 =
    1230174104914001 * ((c - 3411686018427387904).toNat : Int) + 500000000000000 by omega] at sh
  have m' : ((mulDiv 1230174104914001 1000000000000000 500000000000000 2641778774 1064837484
      (c - 3411686018427387904)).toNat : Int) =
      (1230174104914001 * ((c - 3411686018427387904).toNat : Int) + 500000000000000) / 1000000000000000 := by
    rw [m]; omega
  rw [sh] at m'
  unfold scaleEven
  rw [UInt64.toNat_add]
  generalize (mulDiv _ _ _ _ _ _).toNat = M at m' ⊢
  have bd : (1230174104914001 * x + 500000000000000) / 1000000000000000 ≤ 2000000000000000000 := by omega
  generalize (1230174104914001 * x + 500000000000000) / 1000000000000000 = D at m' bd ⊢
  simp only [UInt64.toNat_ofNat]
  omega

theorem scaleOdd_holds {c s : UInt64} {x : Int} (h : Holds c.toNat x) (b : Mag 288230376151711744 x) :
    Holds (scaleOdd c s).toNat ((1000000000000000 * x + 615087052457000) / 1230174104914001) := by
  unfold Holds Mag at *
  have e : ((c - 3135477092530586704).toNat : Int) = x + 1476208925896801200 := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulKinv (c - 3135477092530586704) (by omega)
  have sh := Int.add_mul_ediv_right (1000000000000000 * x + 615087052457000) 1200000000000000000
    (c := 1230174104914001) (by decide)
  rw [show 1000000000000000 * x + 615087052457000 + 1200000000000000000 * 1230174104914001 =
    1000000000000000 * ((c - 3135477092530586704).toNat : Int) + 615087052457000 by omega] at sh
  have m' : ((mulDiv 1000000000000000 1230174104914001 615087052457000 1745674567 121566563
      (c - 3135477092530586704)).toNat : Int) =
      (1000000000000000 * ((c - 3135477092530586704).toNat : Int) + 615087052457000) / 1230174104914001 := by
    rw [m]; omega
  rw [sh] at m'
  unfold scaleOdd
  rw [UInt64.toNat_add]
  generalize (mulDiv _ _ _ _ _ _).toNat = M at m' ⊢
  have bd : (1000000000000000 * x + 615087052457000) / 1230174104914001 ≤ 2000000000000000000 := by omega
  generalize (1000000000000000 * x + 615087052457000) / 1230174104914001 = D at m' bd ⊢
  simp only [UInt64.toNat_ofNat]
  omega

/-- `s` is the wrapped sum of two cells whose samples add up to `v`. -/
def HoldsSum (s : UInt64) (v : Int) : Prop := (s.toNat : Int) = v + 9223372036854775808

theorem holdsSum {a b : UInt64} {x y : Int} (hx : Holds a.toNat x) (hy : Holds b.toNat y)
    (b' : Operand (x + y)) : HoldsSum (a + b) (x + y) := by
  unfold Holds HoldsSum Operand at *
  rw [UInt64.toNat_add]; omega

theorem liftDelta_holds {c s : UInt64} {x v : Int} (h : Holds c.toNat x) (hs : HoldsSum s v)
    (bx : Operand x) (b : Operand v) :
    Holds (liftDelta c s).toNat (x + (-443506852043971 * v + 500000000000000) / 1000000000000000) := by
  unfold Holds HoldsSum Operand at *
  have e : ((10423372036854775808 - s).toNat : Int) = 1200000000000000000 - v := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulDelta (10423372036854775808 - s) (by omega)
  unfold liftDelta
  rw [UInt64.toNat_sub, UInt64.toNat_add, m]
  simp only [UInt64.toNat_ofNat]
  omega

theorem liftGamma_holds {c s : UInt64} {x v : Int} (h : Holds c.toNat x) (hs : HoldsSum s v)
    (bx : Operand x) (b : Operand v) :
    Holds (liftGamma c s).toNat (x + (-882911075530934 * v + 500000000000000) / 1000000000000000) := by
  unfold Holds HoldsSum Operand at *
  have e : ((10423372036854775808 - s).toNat : Int) = 1200000000000000000 - v := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulGamma (10423372036854775808 - s) (by omega)
  unfold liftGamma
  rw [UInt64.toNat_sub, UInt64.toNat_add, m]
  simp only [UInt64.toNat_ofNat]
  omega

theorem liftBeta_holds {c s : UInt64} {x v : Int} (h : Holds c.toNat x) (hs : HoldsSum s v)
    (bx : Operand x) (b : Operand v) :
    Holds (liftBeta c s).toNat (x + (52980118572961 * v + 500000000000000) / 1000000000000000) := by
  unfold Holds HoldsSum Operand at *
  have e : ((s - 8023372036854775808).toNat : Int) = 1200000000000000000 + v := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulBeta (s - 8023372036854775808) (by omega)
  unfold liftBeta
  rw [UInt64.toNat_sub, UInt64.toNat_add, m]
  simp only [UInt64.toNat_ofNat]
  omega

theorem liftAlpha_holds {c s : UInt64} {x v : Int} (h : Holds c.toNat x) (hs : HoldsSum s v)
    (bx : Operand x) (b : Operand v) :
    Holds (liftAlpha c s).toNat (x + (1586134342059924 * v + 500000000000000) / 1000000000000000) := by
  unfold Holds HoldsSum Operand at *
  have e : ((s - 8023372036854775808).toNat : Int) = 1200000000000000000 + v := by
    rw [UInt64.toNat_sub]; simp only [UInt64.toNat_ofNat]; omega
  have m := mulAlpha (s - 8023372036854775808) (by omega)
  unfold liftAlpha
  rw [UInt64.toNat_sub, UInt64.toNat_add, m]
  simp only [UInt64.toNat_ofNat]
  omega

/-! ## Passes over a raster -/

/-- A cell kernel: the cell and the sum of its two neighbour cells. -/
abbrev CellOp := UInt64 → UInt64 → UInt64

/-- What `f` stores for a cell and its two neighbour cells. -/
def app (f : CellOp) (c l r : Nat) : Nat := (f c.toUInt64 (l.toUInt64 + r.toUInt64)).toNat

/-- Updates the `cnt` cells `i, i + s, …` in place from the neighbours that start at `l` and `r`
and move along with them. -/
@[specialize f] def run (f : CellOp) (s : Nat) : Nat → Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, _, a => a
  | c + 1, i, l, r, a =>
    run f s c (i + s) (l + s) (r + s) (a.setIfInBounds i
      (f (a.getD i 0).toUInt64 ((a.getD l 0).toUInt64 + (a.getD r 0).toUInt64)).toNat)

/-- Updates the positions `k ≡ k0 (mod 2)` of the row of length `n ≥ 2` that starts at `b`. -/
@[specialize f] def row (f : CellOp) (k0 n b : Nat) (a : Array Nat) : Array Nat :=
  let a := if k0 = 0 then run f 2 1 b (b + 1) (b + 1) a else a
  let s0 := 2 - k0
  let a := run f 2 ((n - s0) / 2) (b + s0) (b + s0 - 1) (b + s0 + 1) a
  if (n - k0) % 2 = 1 then run f 1 1 (b + n - 1) (b + n - 2) (b + n - 2) a else a

/-- `row` on `cnt` consecutive rows of length `w`. -/
@[specialize f] def sweepH (f : CellOp) (k0 w : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | c + 1, b, a => sweepH f k0 w c (b + w) (row f k0 w b a)

/-- Updates the rows `k, k + 2, …` below `h` from the rows above and below them. -/
@[specialize f] def sweepV (f : CellOp) (w h : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | c + 1, k, a => sweepV f w h c (k + 2)
      (if k < h then run f 1 w (k * w) (lnb k * w) (rnb h k * w) a else a)

/-- Cells below `k` already hold `G`, the others still `g`. -/
structure Upto (N : Nat) (g G : Nat → Nat) (k : Nat) (a : Array Nat) : Prop where
  /-- The size never changes. -/
  size : a.size = N
  /-- Every cell. -/
  cell : ∀ i, i < N → a.getD i 0 = if i < k then G i else g i

private theorem getD_set (a : Array Nat) (i j v : Nat) (hj : j < a.size) :
    (a.setIfInBounds i v).getD j 0 = if i = j then v else a.getD j 0 := by
  rw [← Array.getElem_eq_getD (h := by simpa using hj), ← Array.getElem_eq_getD (h := hj),
    Array.getElem_setIfInBounds hj]

private theorem Upto.mono {N k m : Nat} {g G : Nat → Nat} {a : Array Nat} (h : Upto N g G k a)
    (km : k ≤ m) (e : ∀ j, k ≤ j → j < m → j < N → G j = g j) : Upto N g G m a := by
  refine ⟨h.size, fun i hi => ?_⟩
  rw [h.cell i hi]
  by_cases h1 : i < k
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · by_cases h2 : i < m
    · rw [ite_eq_right h1, ite_eq_left h2, e i (by omega) h2 hi]
    · rw [ite_eq_right h1, ite_eq_right h2]

private theorem run_upto (f : CellOp) (s : Nat) (hs : 0 < s) {N : Nat} {g G : Nat → Nat} :
    ∀ (c i l r : Nat) (a : Array Nat), Upto N g G i a →
    (∀ t, t < c → i + s * t < N ∧ l + s * t < N ∧ r + s * t < N ∧
      G (l + s * t) = g (l + s * t) ∧ G (r + s * t) = g (r + s * t) ∧
      G (i + s * t) = app f (g (i + s * t)) (g (l + s * t)) (g (r + s * t)) ∧
      ∀ j, i + s * t < j → j < i + s * t + s → j < N → G j = g j) →
    Upto N g G (i + s * c) (run f s c i l r a) := by
  intro c
  induction c with
  | zero => intro i l r a h _; exact h
  | succ c ih =>
    intro i l r a h H
    have H0 := H 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at H0
    obtain ⟨hi, hl, hr, el, er, ei, gap⟩ := H0
    unfold run
    have step : Upto N g G (i + s) (a.setIfInBounds i
        (f (a.getD i 0).toUInt64 ((a.getD l 0).toUInt64 + (a.getD r 0).toUInt64)).toNat) := by
      refine ⟨by simpa using h.size, fun j hj => ?_⟩
      rw [getD_set _ _ _ _ (by rw [h.size]; exact hj)]
      by_cases e : i = j
      · subst e
        rw [ite_eq_left rfl, ite_eq_left (by omega), ei]
        have c1 := h.cell i hi
        have c2 := h.cell l hl
        have c3 := h.cell r hr
        rw [ite_eq_right (by omega)] at c1
        rw [el, ite_self] at c2
        rw [er, ite_self] at c3
        rw [c1, c2, c3]; rfl
      · rw [ite_eq_right e, h.cell j hj]
        by_cases h1 : j < i
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · by_cases h2 : j < i + s
          · rw [ite_eq_right h1, ite_eq_left h2, gap j (by omega) h2 hj]
          · rw [ite_eq_right h1, ite_eq_right h2]
    have r := ih (i + s) (l + s) (r + s) _ step (fun t ht => by
      have q := H (t + 1) (by omega)
      rw [Nat.mul_succ] at q
      rw [show i + s + s * t = i + (s * t + s) by omega, show l + s + s * t = l + (s * t + s) by omega,
        show r + s + s * t = r + (s * t + s) by omega]
      exact q)
    rwa [show i + s + s * c = i + s * (c + 1) by rw [Nat.mul_succ]; omega] at r

/-- Closed form of a sweep: `idx u k` is position `k` of line `u`. Positions of parity `k0` are
updated from their reflected neighbours on the line, the others are unchanged. -/
structure Swept (idx : Nat → Nat → Nat) (cnt n : Nat) (f : CellOp) (k0 : Nat)
    (a a' : Array Nat) : Prop where
  /-- The size never changes. -/
  size : a'.size = a.size
  /-- Every cell of every line. -/
  cell : ∀ u k, u < cnt → k < n → a'.getD (idx u k) 0 =
    if k % 2 = k0 then app f (a.getD (idx u k) 0) (a.getD (idx u (lnb k)) 0)
      (a.getD (idx u (rnb n k)) 0)
    else a.getD (idx u k) 0

/-- New cells of a row sweep, by raster index. -/
private def goalH (f : CellOp) (k0 w : Nat) (g : Nat → Nat) (j : Nat) : Nat :=
  if j % w % 2 = k0 then app f (g j) (g (j / w * w + lnb (j % w))) (g (j / w * w + rnb w (j % w)))
  else g j

private theorem goalH_at (f : CellOp) (k0 w : Nat) (g : Nat → Nat) (y k : Nat) (hk : k < w) :
    goalH f k0 w g (y * w + k) =
      if k % 2 = k0 then app f (g (y * w + k)) (g (y * w + lnb k)) (g (y * w + rnb w k))
      else g (y * w + k) := by
  have e1 : (y * w + k) % w = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have e2 : (y * w + k) / w = y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  unfold goalH
  rw [e1, e2]

private theorem lnb_zero : lnb 0 = 1 := rfl
private theorem lnb_pos {i : Nat} (h : 1 ≤ i) : lnb i = i - 1 := by
  unfold lnb; exact ite_eq_right (by omega)
private theorem rnb_in {n i : Nat} (h : i + 1 < n) : rnb n i = i + 1 := by
  unfold rnb; exact ite_eq_left h
private theorem rnb_end {n i : Nat} (h : i + 1 = n) : rnb n i = i - 1 := by
  unfold rnb; exact ite_eq_right (by omega)

private theorem row_upto (f : CellOp) (k0 w y N : Nat) (g : Nat → Nat) (hw : 2 ≤ w) (hk : k0 < 2)
    (hN : y * w + w ≤ N) (a : Array Nat) (h : Upto N g (goalH f k0 w g) (y * w) a) :
    Upto N g (goalH f k0 w g) (y * w + w) (row f k0 w (y * w) a) := by
  have A := goalH_at f k0 w g y
  generalize hb : y * w = b at *
  have off : ∀ k, k < w → k % 2 ≠ k0 → goalH f k0 w g (b + k) = g (b + k) := by
    intro k hk' hp; rw [A k hk', ite_eq_right hp]
  have offj : ∀ j, b ≤ j → j < b + w → (j - b) % 2 ≠ k0 → goalH f k0 w g j = g j := by
    intro j h1 h2 h3
    have := off (j - b) (by omega) h3
    rwa [show b + (j - b) = j by omega] at this
  unfold row
  simp only
  -- the first target
  have h1 : Upto N g (goalH f k0 w g) (b + (2 - k0))
      (if k0 = 0 then run f 2 1 b (b + 1) (b + 1) a else a) := by
    by_cases e : k0 = 0
    · rw [ite_eq_left e]
      subst e
      refine run_upto f 2 (by omega) 1 b (b + 1) (b + 1) a h (fun t ht => ?_)
      have : t = 0 := by omega
      subst this
      simp only [Nat.mul_zero, Nat.add_zero]
      have o := off 1 (by omega) (by omega)
      have c := A 0 (by omega)
      simp only [Nat.add_zero, Nat.zero_mod, ↓reduceIte, lnb_zero] at c
      rw [rnb_in (by omega)] at c
      exact ⟨by omega, by omega, by omega, o, o, c, fun j h2 h3 _ => offj j (by omega) (by omega) (by omega)⟩
    · rw [ite_eq_right e]
      exact h.mono (by omega) fun j h2 h3 _ => offj j h2 (by omega) (by omega)
  generalize (if k0 = 0 then run f 2 1 b (b + 1) (b + 1) a else a) = a1 at h1 ⊢
  -- the interior
  have h2 := run_upto f 2 (by omega) ((w - (2 - k0)) / 2) (b + (2 - k0)) (b + (2 - k0) - 1)
    (b + (2 - k0) + 1) a1 h1 (fun t ht => by
      have c := A (2 - k0 + 2 * t) (by omega)
      rw [ite_eq_left (by omega), lnb_pos (by omega), rnb_in (by omega)] at c
      refine ⟨by omega, by omega, by omega, offj _ (by omega) (by omega) (by omega),
        offj _ (by omega) (by omega) (by omega), ?_,
        fun j h2 h3 _ => offj j (by omega) (by omega) (by omega)⟩
      rw [show b + (2 - k0) + 2 * t = b + (2 - k0 + 2 * t) by omega, c]
      congr 2 <;> omega)
  generalize run f 2 ((w - (2 - k0)) / 2) (b + (2 - k0)) (b + (2 - k0) - 1) (b + (2 - k0) + 1) a1 =
    a2 at h2 ⊢
  -- the last target
  by_cases e : (w - k0) % 2 = 1
  · rw [ite_eq_left e]
    have h3 : Upto N g (goalH f k0 w g) (b + w - 1) a2 := by
      rwa [show b + (2 - k0) + 2 * ((w - (2 - k0)) / 2) = b + w - 1 by omega] at h2
    have u : Upto N g (goalH f k0 w g) (b + w - 1 + 1 * 1)
        (run f 1 1 (b + w - 1) (b + w - 2) (b + w - 2) a2) :=
      run_upto f 1 (by omega) 1 _ _ _ a2 h3 (fun t ht => by
        have : t = 0 := by omega
        subst this
        have c := A (w - 1) (by omega)
        rw [ite_eq_left (by omega), lnb_pos (by omega), rnb_end (by omega)] at c
        simp only [Nat.mul_zero, Nat.add_zero]
        refine ⟨by omega, by omega, by omega, offj _ (by omega) (by omega) (by omega),
          offj _ (by omega) (by omega) (by omega), ?_, fun j h2 h3 _ => by omega⟩
        rw [show b + w - 1 = b + (w - 1) by omega, c]
        congr 2 <;> omega)
    rw [show b + w - 1 + 1 * 1 = b + w by omega] at u
    exact u
  · rw [ite_eq_right e]
    exact h2.mono (by omega) fun j h3 h4 _ => offj j (by omega) h4 (by omega)

private theorem sweepH_upto (f : CellOp) (k0 w N : Nat) (g : Nat → Nat) (hw : 2 ≤ w) (hk : k0 < 2) :
    ∀ (c y : Nat) (a : Array Nat), (y + c) * w ≤ N → Upto N g (goalH f k0 w g) (y * w) a →
    Upto N g (goalH f k0 w g) ((y + c) * w) (sweepH f k0 w c (y * w) a) := by
  intro c
  induction c with
  | zero => intro y a _ h; exact h
  | succ c ih =>
    intro y a hN h
    unfold sweepH
    have m : (y + 1) * w ≤ (y + (c + 1)) * w := Nat.mul_le_mul_right w (by omega)
    have r := row_upto f k0 w y N g hw hk (by rw [Nat.succ_mul] at m; omega) a h
    rw [← Nat.succ_mul] at r ⊢
    have q := ih (y + 1) _ (by rwa [show y + 1 + c = y + (c + 1) by omega]) r
    rwa [show y + 1 + c = y + (c + 1) by omega] at q

private theorem index_lt {u k w h : Nat} (hu : u < h) (hk : k < w) : u * w + k < h * w := by
  have := Nat.mul_le_mul_right w (show u + 1 ≤ h by omega)
  rw [Nat.succ_mul] at this
  omega

private theorem lnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : lnb k < n := by
  unfold lnb; split <;> omega

private theorem rnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : rnb n k < n := by
  unfold rnb; split <;> omega

/-- Closed form of a horizontal sweep. -/
theorem sweepH_swept (f : CellOp) (k0 w h : Nat) (a : Array Nat) (hw : 2 ≤ w) (hk : k0 < 2)
    (hs : a.size = h * w) :
    Swept (fun u k => u * w + k) h w f k0 a (sweepH f k0 w h 0 a) := by
  have start : Upto (h * w) (fun i => a.getD i 0) (goalH f k0 w (fun i => a.getD i 0)) (0 * w) a :=
    ⟨hs, fun i _ => by rw [ite_eq_right (by omega)]⟩
  have r := sweepH_upto f k0 w (h * w) _ hw hk h 0 a (by rw [Nat.zero_add]; exact Nat.le_refl _) start
  rw [Nat.zero_mul, Nat.zero_add] at r
  refine ⟨by rw [r.size, hs], fun u k hu hk' => ?_⟩
  have i := index_lt hu hk'
  rw [r.cell _ i, ite_eq_left i, goalH_at _ _ _ _ _ _ hk']

/-- New cells of a column sweep, by raster index. -/
private def goalV (f : CellOp) (k0 w h : Nat) (g : Nat → Nat) (j : Nat) : Nat :=
  if j / w % 2 = k0 then
    app f (g j) (g (lnb (j / w) * w + j % w)) (g (rnb h (j / w) * w + j % w))
  else g j

private theorem goalV_at (f : CellOp) (k0 w h : Nat) (g : Nat → Nat) (k x : Nat) (hx : x < w) :
    goalV f k0 w h g (k * w + x) =
      if k % 2 = k0 then app f (g (k * w + x)) (g (lnb k * w + x)) (g (rnb h k * w + x))
      else g (k * w + x) := by
  have e1 : (k * w + x) % w = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have e2 : (k * w + x) / w = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold goalV
  rw [e1, e2]

private theorem goalV_off (f : CellOp) (k0 w h : Nat) (g : Nat → Nat) (k j : Nat) (hk : k % 2 ≠ k0) (h1 : k * w ≤ j) (h2 : j < k * w + w) : goalV f k0 w h g j = g j := by
  have := goalV_at f k0 w h g k (j - k * w) (by omega)
  rwa [ite_eq_right hk, show k * w + (j - k * w) = j by omega] at this

private theorem sweepV_upto (f : CellOp) (k0 w h : Nat) (g : Nat → Nat) (hh : 2 ≤ h) :
    ∀ (c k : Nat) (a : Array Nat), k % 2 = k0 → h ≤ k + 2 * c →
    Upto (h * w) g (goalV f k0 w h g) (k * w) a →
    Upto (h * w) g (goalV f k0 w h g) (h * w) (sweepV f w h c k a) := by
  intro c
  induction c with
  | zero =>
    intro k a _ hk H
    have := Nat.mul_le_mul_right w (show h ≤ k by omega)
    unfold sweepV
    exact ⟨H.size, fun i hi => by rw [H.cell i hi, ite_eq_left (by omega), ite_eq_left hi]⟩
  | succ c ih =>
    intro k a kp hk H
    unfold sweepV
    refine ih (k + 2) _ (by omega) (by omega) ?_
    by_cases hlt : k < h
    · rw [ite_eq_left hlt]
      have e : (k + 2) * w = k * w + w + w := by rw [Nat.add_mul]; omega
      have r := run_upto f 1 (by omega) w (k * w) (lnb k * w) (rnb h k * w) a H (fun t ht => by
        simp only [Nat.one_mul]
        have nl : lnb k % 2 ≠ k0 := by unfold lnb; split <;> omega
        have nr : rnb h k % 2 ≠ k0 := by unfold rnb; split <;> omega
        have c := goalV_at f k0 w h g k t ht
        rw [ite_eq_left kp] at c
        exact ⟨index_lt hlt ht, index_lt (lnb_lt hh hlt) ht, index_lt (rnb_lt hh hlt) ht,
          goalV_off f k0 w h g _ _ nl (by omega) (by omega),
          goalV_off f k0 w h g _ _ nr (by omega) (by omega), c, fun j h2 h3 _ => by omega⟩)
      rw [Nat.one_mul] at r
      refine r.mono (by omega) fun j h1 h2 _ => ?_
      have s : (k + 1) * w = k * w + w := Nat.succ_mul ..
      exact goalV_off f k0 w h g (k + 1) j (by omega) (by omega) (by omega)
    · rw [ite_eq_right hlt]
      have m1 := Nat.mul_le_mul_right w (show h ≤ k by omega)
      exact H.mono (Nat.mul_le_mul_right w (by omega)) fun j h1 _ h3 => by omega

/-- Closed form of a vertical sweep. -/
theorem sweepV_swept (f : CellOp) (k0 w h : Nat) (a : Array Nat) (hh : 2 ≤ h) (hk : k0 < 2)
    (hs : a.size = h * w) :
    Swept (fun x k => k * w + x) w h f k0 a (sweepV f w h ((h + 1) / 2) k0 a) := by
  have start : Upto (h * w) (fun i => a.getD i 0) (goalV f k0 w h (fun i => a.getD i 0)) (k0 * w) a := by
    refine Upto.mono (k := 0) ⟨hs, fun i _ => by rw [ite_eq_right (by omega)]⟩ (by omega) ?_
    intro j _ h2 _
    have : k0 = 1 := by
      rcases (show k0 = 0 ∨ k0 = 1 by omega) with e | e
      · subst e; omega
      · exact e
    subst this
    exact goalV_off f 1 w h _ 0 j (by omega) (by omega) (by omega)
  have r := sweepV_upto f k0 w h _ hh ((h + 1) / 2) k0 a (by omega) (by omega) start
  refine ⟨by rw [r.size, hs], fun u k hu hk' => ?_⟩
  have i := index_lt hk' hu
  rw [r.cell _ i, ite_eq_left i, goalV_at _ _ _ _ _ _ _ hu]

/-! ## The six sweeps of one axis -/

/-- One synthesis line on integers: the F-7 scaling, then the four lifting steps in order. `e` is
the parity of the low-pass positions. -/
def synthLine (e n : Nat) (x : Nat → Int) : Nat → Int :=
  let nb := fun (x : Nat → Int) k => x (lnb k) + x (rnb n k)
  let s := fun k => if k % 2 = e then (1230174104914001 * x k + 500000000000000) / 1000000000000000
    else (1000000000000000 * x k + 615087052457000) / 1230174104914001
  let d := fun k => if k % 2 = e then
    s k + (-443506852043971 * nb s k + 500000000000000) / 1000000000000000 else s k
  let g := fun k => if k % 2 = 1 - e then
    d k + (-882911075530934 * nb d k + 500000000000000) / 1000000000000000 else d k
  let b := fun k => if k % 2 = e then
    g k + (52980118572961 * nb g k + 500000000000000) / 1000000000000000 else g k
  fun k => if k % 2 = 1 - e then
    b k + (1586134342059924 * nb b k + 500000000000000) / 1000000000000000 else b k

/-- The cells of `a`, read by lines, hold the samples `L` of magnitude at most `M`. -/
def Lines (idx : Nat → Nat → Nat) (cnt n M : Nat) (a : Array Nat) (L : Nat → Nat → Int) : Prop :=
  ∀ u k, u < cnt → k < n → Holds (a.getD (idx u k) 0) (L u k) ∧ Mag M (L u k)

/-- `f` computes `φ` on samples of magnitude at most `M`, with results at most `M'`. -/
def Computes (f : CellOp) (φ : Int → Int → Int) (M M' : Nat) : Prop :=
  ∀ c s x v, Holds (UInt64.toNat c) x → HoldsSum s v → Mag M x → Mag (2 * M) v →
    Holds (f c s).toNat (φ x v) ∧ Mag M' (φ x v)

private theorem word_of_holds {c M : Nat} {x : Int} (h : Holds c x) (m : Mag M x)
    (hM : M ≤ 4611686018427387904) : c.toUInt64.toNat = c := by
  unfold Holds Mag at *
  exact Nat.mod_eq_of_lt (by omega : c < 18446744073709551616)

/-- One sweep on lines: `φ` at the positions of parity `k0`, the other samples unchanged. -/
theorem sweep_lines {idx : Nat → Nat → Nat} {cnt n k0 M M' : Nat} {f : CellOp}
    {φ : Int → Int → Int} {a a' : Array Nat} {L : Nat → Nat → Int} (hn : 2 ≤ n)
    (S : Swept idx cnt n f k0 a a') (C : Computes f φ M M') (le : M ≤ M')
    (hM : M ≤ 549755813888000000) (h : Lines idx cnt n M a L) :
    Lines idx cnt n M' a' fun u k =>
      if k % 2 = k0 then φ (L u k) (L u (lnb k) + L u (rnb n k)) else L u k := by
  intro u k hu hk
  rw [S.cell u k hu hk]
  obtain ⟨hx, mx⟩ := h u k hu hk
  by_cases e : k % 2 = k0
  · simp only [e, ↓reduceIte]
    obtain ⟨hl, ml⟩ := h u _ hu (lnb_lt hn hk)
    obtain ⟨hr, mr⟩ := h u _ hu (rnb_lt hn hk)
    have wx := word_of_holds hx mx (by omega)
    have wl := word_of_holds hl ml (by omega)
    have wr := word_of_holds hr mr (by omega)
    refine C _ _ _ _ (by rwa [wx]) (holdsSum (by rwa [wl]) (by rwa [wr]) ?_) mx ?_
    · unfold Mag Operand at *; omega
    · unfold Mag at *; omega
  · simp only [e, ↓reduceIte]
    refine ⟨hx, ?_⟩
    unfold Mag at *; omega

private theorem c1 : Computes scaleEven
    (fun x _ => (1230174104914001 * x + 500000000000000) / 1000000000000000)
    72057594037927936 90000000000000000 := by
  intro c s x v h _ m _
  unfold Mag at *
  exact ⟨scaleEven_holds h (by unfold Operand; omega), by constructor <;> dsimp only <;> omega⟩

private theorem c2 : Computes scaleOdd
    (fun x _ => (1000000000000000 * x + 615087052457000) / 1230174104914001)
    90000000000000000 90000000000000000 := by
  intro c s x v h _ m _
  unfold Mag at *
  exact ⟨scaleOdd_holds h (by unfold Mag; omega), by constructor <;> dsimp only <;> omega⟩

private theorem c3 : Computes liftDelta
    (fun x v => x + (-443506852043971 * v + 500000000000000) / 1000000000000000)
    90000000000000000 170000000000000000 := by
  intro c s x v h hs m m'
  unfold Mag at *
  exact ⟨liftDelta_holds h hs (by unfold Operand; omega) (by unfold Operand; omega),
    by constructor <;> dsimp only <;> omega⟩

private theorem c4 : Computes liftGamma
    (fun x v => x + (-882911075530934 * v + 500000000000000) / 1000000000000000)
    170000000000000000 471000000000000000 := by
  intro c s x v h hs m m'
  unfold Mag at *
  exact ⟨liftGamma_holds h hs (by unfold Operand; omega) (by unfold Operand; omega),
    by constructor <;> dsimp only <;> omega⟩

private theorem c5 : Computes liftBeta
    (fun x v => x + (52980118572961 * v + 500000000000000) / 1000000000000000)
    471000000000000000 522000000000000000 := by
  intro c s x v h hs m m'
  unfold Mag at *
  exact ⟨liftBeta_holds h hs (by unfold Operand; omega) (by unfold Operand; omega),
    by constructor <;> dsimp only <;> omega⟩

private theorem c6 : Computes liftAlpha
    (fun x v => x + (1586134342059924 * v + 500000000000000) / 1000000000000000)
    522000000000000000 2305843009213693952 := by
  intro c s x v h hs m m'
  unfold Mag at *
  exact ⟨liftAlpha_holds h hs (by unfold Operand; omega) (by unfold Operand; omega),
    by constructor <;> dsimp only <;> omega⟩

private theorem six {idx : Nat → Nat → Nat} {cnt n e : Nat} {a a1 a2 a3 a4 a5 a6 : Array Nat}
    {L : Nat → Nat → Int} (hn : 2 ≤ n) (he : e < 2)
    (s1 : Swept idx cnt n scaleEven e a a1) (s2 : Swept idx cnt n scaleOdd (1 - e) a1 a2)
    (s3 : Swept idx cnt n liftDelta e a2 a3) (s4 : Swept idx cnt n liftGamma (1 - e) a3 a4)
    (s5 : Swept idx cnt n liftBeta e a4 a5) (s6 : Swept idx cnt n liftAlpha (1 - e) a5 a6)
    (h : Lines idx cnt n 72057594037927936 a L) :
    Lines idx cnt n 2305843009213693952 a6 fun u => synthLine e n (L u) := by
  have h2 := sweep_lines hn s2 c2 (by decide) (by decide)
    (sweep_lines hn s1 c1 (by decide) (by decide) h)
  have h2' : Lines idx cnt n 90000000000000000 a2 fun u k =>
      if k % 2 = e then (1230174104914001 * L u k + 500000000000000) / 1000000000000000
      else (1000000000000000 * L u k + 615087052457000) / 1230174104914001 := by
    intro u k hu hk
    have := h2 u k hu hk
    dsimp only at this ⊢
    by_cases c : k % 2 = e
    · rw [ite_eq_right (by omega), ite_eq_left c] at this
      rwa [ite_eq_left c]
    · rw [ite_eq_left (by omega), ite_eq_right c] at this
      rwa [ite_eq_right c]
  exact sweep_lines hn s6 c6 (by decide) (by decide)
    (sweep_lines hn s5 c5 (by decide) (by decide)
      (sweep_lines hn s4 c4 (by decide) (by decide)
        (sweep_lines hn s3 c3 (by decide) (by decide) h2')))

/-- The horizontal pass over `h` rows of length `w`. -/
@[noinline] def filterH (x0 w h : Nat) (a : Array Nat) : Array Nat :=
  let e := x0 % 2
  let o := 1 - e
  let a := sweepH scaleEven e w h 0 a
  let a := sweepH scaleOdd o w h 0 a
  let a := sweepH liftDelta e w h 0 a
  let a := sweepH liftGamma o w h 0 a
  let a := sweepH liftBeta e w h 0 a
  sweepH liftAlpha o w h 0 a

/-- The vertical pass over `w` columns of length `h`. -/
@[noinline] def filterV (y0 w h : Nat) (a : Array Nat) : Array Nat :=
  let e := y0 % 2
  let o := 1 - e
  let c := (h + 1) / 2
  let a := sweepV scaleEven w h c e a
  let a := sweepV scaleOdd w h c o a
  let a := sweepV liftDelta w h c e a
  let a := sweepV liftGamma w h c o a
  let a := sweepV liftBeta w h c e a
  sweepV liftAlpha w h c o a

/-- The horizontal pass computes `synthLine` on every row. -/
theorem filterH_spec (x0 w h : Nat) (a : Array Nat) (L : Nat → Nat → Int) (hw : 2 ≤ w)
    (hs : a.size = h * w) (H : Lines (fun u k => u * w + k) h w 72057594037927936 a L) :
    (filterH x0 w h a).size = h * w ∧ Lines (fun u k => u * w + k) h w 2305843009213693952
      (filterH x0 w h a) fun u => synthLine (x0 % 2) w (L u) := by
  have he : x0 % 2 < 2 := by omega
  unfold filterH
  dsimp only
  generalize x0 % 2 = e at *
  have ho : 1 - e < 2 := by omega
  have s1 := sweepH_swept scaleEven e w h a hw he hs
  generalize sweepH scaleEven e w h 0 a = a1 at *
  have s2 := sweepH_swept scaleOdd (1 - e) w h a1 hw ho (s1.size.trans hs)
  generalize sweepH scaleOdd (1 - e) w h 0 a1 = a2 at *
  have z2 := s2.size.trans (s1.size.trans hs)
  have s3 := sweepH_swept liftDelta e w h a2 hw he z2
  generalize sweepH liftDelta e w h 0 a2 = a3 at *
  have s4 := sweepH_swept liftGamma (1 - e) w h a3 hw ho (s3.size.trans z2)
  generalize sweepH liftGamma (1 - e) w h 0 a3 = a4 at *
  have z4 := s4.size.trans (s3.size.trans z2)
  have s5 := sweepH_swept liftBeta e w h a4 hw he z4
  generalize sweepH liftBeta e w h 0 a4 = a5 at *
  have s6 := sweepH_swept liftAlpha (1 - e) w h a5 hw ho (s5.size.trans z4)
  exact ⟨s6.size.trans (s5.size.trans z4), six hw he s1 s2 s3 s4 s5 s6 H⟩

/-- The vertical pass computes `synthLine` on every column. -/
theorem filterV_spec (y0 w h : Nat) (a : Array Nat) (L : Nat → Nat → Int) (hh : 2 ≤ h)
    (hs : a.size = h * w) (H : Lines (fun x k => k * w + x) w h 72057594037927936 a L) :
    (filterV y0 w h a).size = h * w ∧ Lines (fun x k => k * w + x) w h 2305843009213693952
      (filterV y0 w h a) fun x => synthLine (y0 % 2) h (L x) := by
  have he : y0 % 2 < 2 := by omega
  unfold filterV
  dsimp only
  generalize y0 % 2 = e at *
  have ho : 1 - e < 2 := by omega
  have s1 := sweepV_swept scaleEven e w h a hh he hs
  generalize sweepV scaleEven w h _ e a = a1 at *
  have s2 := sweepV_swept scaleOdd (1 - e) w h a1 hh ho (s1.size.trans hs)
  generalize sweepV scaleOdd w h _ (1 - e) a1 = a2 at *
  have z2 := s2.size.trans (s1.size.trans hs)
  have s3 := sweepV_swept liftDelta e w h a2 hh he z2
  generalize sweepV liftDelta w h _ e a2 = a3 at *
  have s4 := sweepV_swept liftGamma (1 - e) w h a3 hh ho (s3.size.trans z2)
  generalize sweepV liftGamma w h _ (1 - e) a3 = a4 at *
  have z4 := s4.size.trans (s3.size.trans z2)
  have s5 := sweepV_swept liftBeta e w h a4 hh he z4
  generalize sweepV liftBeta w h _ e a4 = a5 at *
  have s6 := sweepV_swept liftAlpha (1 - e) w h a5 hh ho (s5.size.trans z4)
  exact ⟨s6.size.trans (s5.size.trans z4), six hh he s1 s2 s3 s4 s5 s6 H⟩

/-! ## One axis -/

/-- Annex F `1D_SR` of a line of length `n` with origin `i0`: an odd-origin singleton is halved. -/
def lineVal (i0 n : Nat) (x : Nat → Int) (k : Nat) : Int :=
  if n ≤ 1 then if i0 % 2 = 0 then x k else x k / 2 else synthLine (i0 % 2) n x k

/-- Raster `a` of `h` rows of length `w` holds `F y x` at column `x` of row `y`. -/
structure Raster (w h M : Nat) (a : Array Nat) (F : Nat → Nat → Int) : Prop where
  /-- One cell per coordinate. -/
  size : a.size = h * w
  /-- Every cell. -/
  cell : ∀ y x, y < h → x < w → Holds (a.getD (y * w + x) 0) (F y x) ∧ Mag M (F y x)

/-- Every sample lies in `[-2^56, 2^56]`. -/
@[noinline] def bounded (a : Array Nat) : Bool :=
  a.all fun c => decide (c.toUInt64 - 4539628424389459968 ≤ 144115188075855872)

/-- Floor division of every sample by two. -/
def halve (a : Array Nat) : Array Nat :=
  a.map fun c => ((c.toUInt64 + 4611686018427387904) / 2).toNat

/-- Synthesis along one axis (lines of length `n` with origin `i0`) of a `w × h` raster; `none`
when a sample leaves the checked range. `pass` handles lines of two or more samples. -/
@[inline] def axisWith (pass : Nat → Nat → Nat → Array Nat → Array Nat) (i0 n w h : Nat)
    (a : Array Nat) : Option (Array Nat) :=
  if !bounded a then none
  else if n ≤ 1 then some (if i0 % 2 = 0 then a else halve a)
  else some (pass i0 w h a)

/-- Horizontal synthesis; `none` when a sample leaves the checked range. -/
@[noinline] def axisH (x0 w h : Nat) (a : Array Nat) : Option (Array Nat) :=
  axisWith filterH x0 w w h a

/-- Vertical synthesis; `none` when a sample leaves the checked range. -/
@[noinline] def axisV (y0 w h : Nat) (a : Array Nat) : Option (Array Nat) :=
  axisWith filterV y0 h w h a

private theorem getD_eq (a : Array Nat) (i d : Nat) (h : i < a.size) : a.getD i d = a[i] :=
  (Array.getElem_eq_getD (h := h) d).symm

private theorem bounded_spec {w h : Nat} {a : Array Nat} {F : Nat → Nat → Int}
    (H : Raster w h 2305843009213693952 a F) (b : bounded a = true) :
    Raster w h 72057594037927936 a F := by
  refine ⟨H.size, fun y x hy hx => ⟨(H.cell y x hy hx).1, ?_⟩⟩
  obtain ⟨h1, h2⟩ := H.cell y x hy hx
  have i : y * w + x < a.size := by rw [H.size]; exact index_lt hy hx
  unfold bounded at b
  rw [Array.all_eq_true] at b
  have c := of_decide_eq_true (b _ i)
  rw [getD_eq _ _ _ i] at h1
  have hw := word_of_holds h1 h2 (by decide)
  generalize a[y * w + x] = c' at *
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub, hw] at c
  simp only [UInt64.toNat_ofNat] at c
  unfold Holds Mag at *
  omega

private theorem halve_spec {w h : Nat} {a : Array Nat} {F : Nat → Nat → Int}
    (H : Raster w h 72057594037927936 a F) :
    Raster w h 2305843009213693952 (halve a) fun y x => F y x / 2 := by
  refine ⟨by simpa [halve] using H.size, fun y x hy hx => ?_⟩
  obtain ⟨h1, h2⟩ := H.cell y x hy hx
  have i : y * w + x < a.size := by rw [H.size]; exact index_lt hy hx
  rw [getD_eq _ _ _ i] at h1
  have hw := word_of_holds h1 h2 (by decide)
  have i' : y * w + x < (halve a).size := by simpa [halve] using i
  rw [getD_eq _ _ _ i']
  simp only [halve, Array.getElem_map]
  generalize a[y * w + x] = c' at *
  unfold Holds Mag at *
  rw [UInt64.toNat_div, UInt64.toNat_add, hw]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem Raster.weaken {w h M M' : Nat} {a : Array Nat} {F : Nat → Nat → Int}
    (H : Raster w h M a F) (le : M ≤ M') : Raster w h M' a F :=
  ⟨H.size, fun y x hy hx => ⟨(H.cell y x hy hx).1, by
    have := (H.cell y x hy hx).2; unfold Mag at *; omega⟩⟩

private theorem Raster.congr {w h M : Nat} {a : Array Nat} {F G : Nat → Nat → Int}
    (H : Raster w h M a F) (e : ∀ y x, y < h → x < w → F y x = G y x) : Raster w h M a G :=
  ⟨H.size, fun y x hy hx => by rw [← e y x hy hx]; exact H.cell y x hy hx⟩

/-- `line` on a line of at most one sample: an odd-origin sample is halved (F.3.6). -/
def Singleton (line : Nat → Nat → (Nat → Int) → Nat → Int) : Prop :=
  ∀ i0 n x k, n ≤ 1 → line i0 n x k = if i0 % 2 = 0 then x k else x k / 2

/-- `pass` applies `line` to every row. -/
def PassH (pass : Nat → Nat → Nat → Array Nat → Array Nat)
    (line : Nat → Nat → (Nat → Int) → Nat → Int) : Prop :=
  ∀ (x0 w h : Nat) (a : Array Nat) (L : Nat → Nat → Int), 2 ≤ w → a.size = h * w →
    Lines (fun u k => u * w + k) h w 72057594037927936 a L →
    (pass x0 w h a).size = h * w ∧
      Lines (fun u k => u * w + k) h w 2305843009213693952 (pass x0 w h a) fun u => line x0 w (L u)

/-- `pass` applies `line` to every column. -/
def PassV (pass : Nat → Nat → Nat → Array Nat → Array Nat)
    (line : Nat → Nat → (Nat → Int) → Nat → Int) : Prop :=
  ∀ (y0 w h : Nat) (a : Array Nat) (L : Nat → Nat → Int), 2 ≤ h → a.size = h * w →
    Lines (fun x k => k * w + x) w h 72057594037927936 a L →
    (pass y0 w h a).size = h * w ∧
      Lines (fun x k => k * w + x) w h 2305843009213693952 (pass y0 w h a) fun x => line y0 h (L x)

/-- A successful horizontal axis holds `line` of every row. -/
theorem axisWith_rows {pass : Nat → Nat → Nat → Array Nat → Array Nat}
    {line : Nat → Nat → (Nat → Int) → Nat → Int} (one : Singleton line) (P : PassH pass line)
    {x0 w h : Nat} {a b : Array Nat} {F : Nat → Nat → Int}
    (H : Raster w h 2305843009213693952 a F) (e : axisWith pass x0 w w h a = some b) :
    Raster w h 2305843009213693952 b fun y => line x0 w (F y) := by
  unfold axisWith at e
  cases hb : bounded a
  · simp [hb] at e
  have B := bounded_spec H hb
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
  by_cases hw : w ≤ 1
  · simp only [hw, ↓reduceIte, Option.some.injEq] at e
    subst e
    refine Raster.congr ?_ fun y x _ _ => (one x0 w (F y) x hw).symm
    by_cases p : x0 % 2 = 0 <;> simp only [p, ↓reduceIte]
    · exact H
    · exact halve_spec B
  · simp only [hw, ↓reduceIte, Option.some.injEq] at e
    subst e
    have r := P x0 w h a F (by omega) H.size fun u k hu hk => B.cell u k hu hk
    exact ⟨r.1, r.2⟩

/-- A successful vertical axis holds `line` of every column. -/
theorem axisWith_cols {pass : Nat → Nat → Nat → Array Nat → Array Nat}
    {line : Nat → Nat → (Nat → Int) → Nat → Int} (one : Singleton line) (P : PassV pass line)
    {y0 w h : Nat} {a b : Array Nat} {F : Nat → Nat → Int}
    (H : Raster w h 2305843009213693952 a F) (e : axisWith pass y0 h w h a = some b) :
    Raster w h 2305843009213693952 b fun y x => line y0 h (fun k => F k x) y := by
  unfold axisWith at e
  cases hb : bounded a
  · simp [hb] at e
  have B := bounded_spec H hb
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
  by_cases hh : h ≤ 1
  · simp only [hh, ↓reduceIte, Option.some.injEq] at e
    subst e
    refine Raster.congr ?_ fun y x _ _ => (one y0 h (fun k => F k x) y hh).symm
    by_cases p : y0 % 2 = 0 <;> simp only [p, ↓reduceIte]
    · exact H
    · exact halve_spec B
  · simp only [hh, ↓reduceIte, Option.some.injEq] at e
    subst e
    have r := P y0 w h a (fun x k => F k x) (by omega) H.size fun u k hu hk => B.cell k u hk hu
    exact ⟨r.1, fun y x hy hx => r.2 x y hx hy⟩

private theorem lineVal_one : Singleton lineVal := by
  intro i0 n x k h
  unfold lineVal
  rw [ite_eq_left h]

private theorem lineVal_passH : PassH filterH lineVal := by
  intro x0 w h a L hw hs H
  have e : (fun u => lineVal x0 w (L u)) = fun u => synthLine (x0 % 2) w (L u) := by
    funext u k; unfold lineVal; rw [ite_eq_right (by omega)]
  rw [e]
  exact filterH_spec x0 w h a L hw hs H

private theorem lineVal_passV : PassV filterV lineVal := by
  intro y0 w h a L hh hs H
  have e : (fun x => lineVal y0 h (L x)) = fun x => synthLine (y0 % 2) h (L x) := by
    funext u k; unfold lineVal; rw [ite_eq_right (by omega)]
  rw [e]
  exact filterV_spec y0 w h a L hh hs H

/-! ## Interleaving -/

/-- The cell of the sample zero, also used outside a raster. -/
def zeroCell : Nat := 4611686018427387904

/-- Appends `cnt` cells taken alternately from `x` at `i` and `y` at `j`. -/
def weave : Nat → Array Nat → Nat → Array Nat → Nat → Array Nat → Array Nat
  | 0, _, _, _, _, acc => acc
  | c + 1, x, i, y, j, acc => weave c y j x (i + 1) (acc.push (x.getD i zeroCell))

/-- Appends `cnt` consecutive cells of `x` from `i`. -/
def copyRun (x : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | c + 1, i, acc => copyRun x c (i + 1) (acc.push (x.getD i zeroCell))

/-- Appends rows `y, y + 1, …` of length `w` of a plane with the given stride. -/
def copyRows (p : Array Nat) (stride w : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | c + 1, y, acc => copyRows p stride w c (y + 1) (copyRun p w (y * stride) acc)

/-- Appends the interleaved rows `y, y + 1, …` of a level: low-pass samples of even rows from
`ll`, everything else from the Mallat plane `p`. -/
def weaveRows (ll p : Array Nat) (stride lw lh w x0 y0 : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | c + 1, y, acc =>
    let q := srcIdx y0 lh y
    let hi := q * stride + lw
    weaveRows ll p stride lw lh w x0 y0 c (y + 1) <|
      if (y0 + y) % 2 = 0 then
        if x0 % 2 = 0 then weave w ll (q * lw) p hi acc else weave w p hi ll (q * lw) acc
      else if x0 % 2 = 0 then weave w p (q * stride) p hi acc else weave w p hi p (q * stride) acc

private theorem getD_push (a : Array Nat) (v i : Nat) :
    (a.push v).getD i 0 = if i = a.size then v else a.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- `b` is `a` followed by `n` cells `g 0, g 1, …`. -/
private structure Grown (a b : Array Nat) (n : Nat) (g : Nat → Nat) : Prop where
  size : b.size = a.size + n
  old : ∀ i, i < a.size → b.getD i 0 = a.getD i 0
  new : ∀ t, t < n → b.getD (a.size + t) 0 = g t

private theorem grown_cons {a b : Array Nat} {n v : Nat} {g g' : Nat → Nat}
    (h : Grown (a.push v) b n g') (h0 : g 0 = v) (hs : ∀ t, t < n → g (t + 1) = g' t) :
    Grown a b (n + 1) g := by
  have s : (a.push v).size = a.size + 1 := Array.size_push ..
  refine ⟨by rw [h.size, s]; omega, fun i hi => ?_, fun t ht => ?_⟩
  · rw [h.old i (by omega), getD_push, ite_eq_right (by omega)]
  · cases t with
    | zero => rw [Nat.add_zero, h.old _ (by omega), getD_push, ite_eq_left rfl, h0]
    | succ t =>
      have := h.new t (by omega)
      rw [s] at this
      rw [hs t (by omega), ← this]
      congr 1; omega

private theorem weave_grown : ∀ (c i j : Nat) (x y acc : Array Nat),
    Grown acc (weave c x i y j acc) c fun t =>
      if t % 2 = 0 then x.getD (i + t / 2) zeroCell else y.getD (j + t / 2) zeroCell := by
  intro c
  induction c with
  | zero => intro i j x y acc; exact ⟨rfl, fun _ _ => rfl, fun t ht => by omega⟩
  | succ c ih =>
    intro i j x y acc
    unfold weave
    refine grown_cons (ih j (i + 1) y x _) rfl fun t _ => ?_
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e | e
    · rw [ite_eq_right (by omega), ite_eq_left e, show (t + 1) / 2 = t / 2 by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show i + (t + 1) / 2 = i + 1 + t / 2 by omega]

private theorem copyRun_grown (x : Array Nat) : ∀ (c i : Nat) (acc : Array Nat),
    Grown acc (copyRun x c i acc) c fun t => x.getD (i + t) zeroCell := by
  intro c
  induction c with
  | zero => intro i acc; exact ⟨rfl, fun _ _ => rfl, fun t ht => by omega⟩
  | succ c ih =>
    intro i acc
    unfold copyRun
    refine grown_cons (ih (i + 1) _) rfl fun t _ => ?_
    congr 1; omega

/-- The first `y` rows of a raster are in place. -/
private structure Rows (w y : Nat) (a : Array Nat) (g : Nat → Nat → Nat) : Prop where
  size : a.size = y * w
  cell : ∀ v x, v < y → x < w → a.getD (v * w + x) 0 = g v x

private theorem Rows.grow {w y : Nat} {a b : Array Nat} {g : Nat → Nat → Nat} (h : Rows w y a g)
    (e : Grown a b w (g y)) : Rows w (y + 1) b g := by
  refine ⟨by rw [e.size, h.size, Nat.succ_mul], fun v x hv hx => ?_⟩
  by_cases c : v < y
  · rw [e.old _ (by rw [h.size]; exact index_lt c hx), h.cell v x c hx]
  · have : v = y := by omega
    subst this
    rw [← h.size]; exact e.new x hx

private theorem copyRows_rows (p : Array Nat) (stride w : Nat) : ∀ (c y : Nat) (acc : Array Nat),
    Rows w y acc (fun v x => p.getD (v * stride + x) zeroCell) →
    Rows w (y + c) (copyRows p stride w c y acc) fun v x => p.getD (v * stride + x) zeroCell := by
  intro c
  induction c with
  | zero => intro y acc h; exact h
  | succ c ih =>
    intro y acc h
    unfold copyRows
    have := ih (y + 1) _ (h.grow (copyRun_grown p w (y * stride) acc))
    rwa [show y + 1 + c = y + (c + 1) by omega] at this

/-- Cell of an interleaved level. -/
private def woven (ll p : Array Nat) (stride lw lh x0 y0 y x : Nat) : Nat :=
  if (x0 + x) % 2 = 0 ∧ (y0 + y) % 2 = 0 then
    ll.getD (srcIdx y0 lh y * lw + srcIdx x0 lw x) zeroCell
  else p.getD (srcIdx y0 lh y * stride + srcIdx x0 lw x) zeroCell

private theorem srcIdx_even {a0 sn k : Nat} (h : (a0 + k) % 2 = 0) : srcIdx a0 sn k = k / 2 := by
  unfold srcIdx; exact ite_eq_left h

private theorem srcIdx_odd {a0 sn k : Nat} (h : (a0 + k) % 2 ≠ 0) : srcIdx a0 sn k = sn + k / 2 := by
  unfold srcIdx; exact ite_eq_right h

private theorem Grown.congr {a b : Array Nat} {n : Nat} {g g' : Nat → Nat} (h : Grown a b n g)
    (e : ∀ t, t < n → g t = g' t) : Grown a b n g' :=
  ⟨h.size, h.old, fun t ht => by rw [← e t ht]; exact h.new t ht⟩

private theorem weaveRows_rows (ll p : Array Nat) (stride lw lh w x0 y0 : Nat) :
    ∀ (c y : Nat) (acc : Array Nat), Rows w y acc (woven ll p stride lw lh x0 y0) →
    Rows w (y + c) (weaveRows ll p stride lw lh w x0 y0 c y acc) (woven ll p stride lw lh x0 y0) := by
  intro c
  induction c with
  | zero => intro y acc h; exact h
  | succ c ih =>
    intro y acc h
    unfold weaveRows
    dsimp only
    rw [show y + (c + 1) = y + 1 + c by omega]
    refine ih (y + 1) _ (h.grow ?_)
    by_cases hy : (y0 + y) % 2 = 0
    · rw [ite_eq_left hy]
      by_cases hx : x0 % 2 = 0
      · rw [ite_eq_left hx]
        refine (weave_grown w _ _ _ _ acc).congr fun t _ => ?_
        unfold woven
        by_cases ht : t % 2 = 0
        · rw [ite_eq_left ht, ite_eq_left ⟨by omega, hy⟩, srcIdx_even (a0 := x0) (by omega)]
        · rw [ite_eq_right ht, ite_eq_right (by omega), srcIdx_odd (a0 := x0) (by omega), Nat.add_assoc]
      · rw [ite_eq_right hx]
        refine (weave_grown w _ _ _ _ acc).congr fun t _ => ?_
        unfold woven
        by_cases ht : t % 2 = 0
        · rw [ite_eq_left ht, ite_eq_right (by omega), srcIdx_odd (a0 := x0) (by omega), Nat.add_assoc]
        · rw [ite_eq_right ht, ite_eq_left ⟨by omega, hy⟩, srcIdx_even (a0 := x0) (by omega)]
    · rw [ite_eq_right hy]
      by_cases hx : x0 % 2 = 0
      · rw [ite_eq_left hx]
        refine (weave_grown w _ _ _ _ acc).congr fun t _ => ?_
        unfold woven
        rw [ite_eq_right (c := (x0 + t) % 2 = 0 ∧ (y0 + y) % 2 = 0) (by omega)]
        by_cases ht : t % 2 = 0
        · rw [ite_eq_left ht, srcIdx_even (a0 := x0) (by omega)]
        · rw [ite_eq_right ht, srcIdx_odd (a0 := x0) (by omega), Nat.add_assoc]
      · rw [ite_eq_right hx]
        refine (weave_grown w _ _ _ _ acc).congr fun t _ => ?_
        unfold woven
        rw [ite_eq_right (c := (x0 + t) % 2 = 0 ∧ (y0 + y) % 2 = 0) (by omega)]
        by_cases ht : t % 2 = 0
        · rw [ite_eq_left ht, srcIdx_odd (a0 := x0) (by omega), Nat.add_assoc]
        · rw [ite_eq_right ht, srcIdx_even (a0 := x0) (by omega)]

/-! ## All levels -/

open Header (Rect)
open DWT53 (halfRect)

/-- `n` synthesis levels ending at rectangle `r`, on the Mallat plane `p` of cells, with the given
horizontal and vertical synthesis. -/
def synthWith (axH axV : Nat → Nat → Nat → Array Nat → Option (Array Nat)) (p : Array Nat)
    (stride : Nat) (r : Rect) : Nat → Option (Array Nat)
  | 0 => some (copyRows p stride r.width r.height 0 (Array.mkEmpty (r.width * r.height)))
  | n + 1 =>
    let low := halfRect r
    match synthWith axH axV p stride low n with
    | none => none
    | some ll =>
      match axH r.x0 r.width r.height (weaveRows ll p stride low.width low.height r.width r.x0 r.y0
          r.height 0 (Array.mkEmpty (r.width * r.height))) with
      | none => none
      | some a => axV r.y0 r.width r.height a

/-- `synthWith` for the 9/7 filter. -/
def synth (p : Array Nat) (stride : Nat) (r : Rect) (n : Nat) : Option (Array Nat) :=
  synthWith axisH axisV p stride r n

/-- The samples `synthWith` stands for when each axis applies `line`: row `y`, column `x` of the
synthesized rectangle. -/
def synthValWith (line : Nat → Nat → (Nat → Int) → Nat → Int) (p : Nat → Int) (stride : Nat)
    (r : Rect) : Nat → Nat → Nat → Int
  | 0 => fun y x => p (y * stride + x)
  | n + 1 =>
    let low := halfRect r
    let ll := synthValWith line p stride low n
    let read := fun y x =>
      if (r.x0 + x) % 2 = 0 ∧ (r.y0 + y) % 2 = 0 then
        ll (srcIdx r.y0 low.height y) (srcIdx r.x0 low.width x)
      else p (srcIdx r.y0 low.height y * stride + srcIdx r.x0 low.width x)
    fun y x => line r.y0 r.height (fun k => line r.x0 r.width (read k) x) y

/-- The samples `synth` stands for. -/
def synthVal (p : Nat → Int) (stride : Nat) (r : Rect) (n : Nat) : Nat → Nat → Int :=
  synthValWith lineVal p stride r n

/-- The low band covers every even absolute position. -/
theorem low_lt {a0 a1 sn k : Nat} (hs : sn = (a1 + 1) / 2 - (a0 + 1) / 2) (hk : k < a1 - a0)
    (he : (a0 + k) % 2 = 0) : srcIdx a0 sn k < sn := by
  rw [srcIdx_even he]; omega

private theorem empty_rows (w n : Nat) (g : Nat → Nat → Nat) : Rows w 0 (Array.mkEmpty n) g :=
  ⟨by rw [Nat.zero_mul]; rfl, fun v x hv => by omega⟩

/-- A successful `synthWith` holds `synthValWith`, when the cells of `q` hold `p` and each axis
applies `line`. -/
theorem synthWith_spec {axH axV : Nat → Nat → Nat → Array Nat → Option (Array Nat)}
    {line : Nat → Nat → (Nat → Int) → Nat → Int}
    (hH : ∀ {x0 w h a b F}, Raster w h 2305843009213693952 a F → axH x0 w h a = some b →
      Raster w h 2305843009213693952 b fun y => line x0 w (F y))
    (hV : ∀ {y0 w h a b F}, Raster w h 2305843009213693952 a F → axV y0 w h a = some b →
      Raster w h 2305843009213693952 b fun y x => line y0 h (fun k => F k x) y)
    (q : Array Nat) (p : Nat → Int) (stride : Nat)
    (hq : ∀ i, Holds (q.getD i zeroCell) (p i) ∧ Mag 72057594037927936 (p i)) :
    ∀ (n : Nat) (r : Rect) (a : Array Nat), synthWith axH axV q stride r n = some a →
      Raster r.width r.height 2305843009213693952 a (synthValWith line p stride r n) := by
  have wk : ∀ i, Mag 2305843009213693952 (p i) := fun i => by
    have := (hq i).2; unfold Mag at *; omega
  intro n
  induction n with
  | zero =>
    intro r a h
    simp only [synthWith, Option.some.injEq] at h
    subst h
    have R := copyRows_rows q stride r.width r.height 0 _ (empty_rows r.width (r.width * r.height) _)
    rw [Nat.zero_add] at R
    exact ⟨R.size, fun y x hy hx => by rw [R.cell y x hy hx]; exact ⟨(hq _).1, wk _⟩⟩
  | succ n ih =>
    intro r a h
    unfold synthWith at h
    dsimp only at h
    cases e1 : synthWith axH axV q stride (halfRect r) n with
    | none => rw [e1] at h; exact absurd h (by simp)
    | some ll =>
      rw [e1] at h
      dsimp only at h
      have LL := ih _ _ e1
      have R := weaveRows_rows ll q stride (halfRect r).width (halfRect r).height r.width r.x0 r.y0
        r.height 0 _ (empty_rows r.width (r.width * r.height) _)
      rw [Nat.zero_add] at R
      generalize weaveRows ll q stride (halfRect r).width (halfRect r).height r.width r.x0 r.y0
        r.height 0 (Array.mkEmpty (r.width * r.height)) = b at h R
      cases e2 : axH r.x0 r.width r.height b with
      | none => rw [e2] at h; exact absurd h (by simp)
      | some c =>
        rw [e2] at h
        have I : Raster r.width r.height 2305843009213693952 b fun y x =>
            if (r.x0 + x) % 2 = 0 ∧ (r.y0 + y) % 2 = 0 then
              synthValWith line p stride (halfRect r) n (srcIdx r.y0 (halfRect r).height y)
                (srcIdx r.x0 (halfRect r).width x)
            else p (srcIdx r.y0 (halfRect r).height y * stride + srcIdx r.x0 (halfRect r).width x) := by
          refine ⟨R.size, fun y x hy hx => ?_⟩
          rw [R.cell y x hy hx]
          unfold woven
          by_cases c : (r.x0 + x) % 2 = 0 ∧ (r.y0 + y) % 2 = 0
          · simp only [c, and_self, ↓reduceIte]
            have b1 := low_lt (sn := (halfRect r).width) rfl hx c.1
            have b2 := low_lt (sn := (halfRect r).height) rfl hy c.2
            have i := index_lt b2 b1
            have := LL.cell _ _ b2 b1
            rw [← LL.size] at i
            rwa [getD_eq _ _ _ i, ← getD_eq _ _ 0 i]
          · simp only [c, ↓reduceIte]
            exact ⟨(hq _).1, wk _⟩
        exact hV (hH I e2) h

/-- A successful `synth` holds `synthVal`, when the cells of `q` hold `p`. -/
theorem synth_spec (q : Array Nat) (p : Nat → Int) (stride : Nat)
    (hq : ∀ i, Holds (q.getD i zeroCell) (p i) ∧ Mag 72057594037927936 (p i)) :
    ∀ (n : Nat) (r : Rect) (a : Array Nat), synth q stride r n = some a →
      Raster r.width r.height 2305843009213693952 a (synthVal p stride r n) :=
  synthWith_spec (axH := axisH) (axV := axisV) (line := lineVal)
    (fun H e => axisWith_rows lineVal_one lineVal_passH H e)
    (fun H e => axisWith_cols lineVal_one lineVal_passV H e) q p stride hq

/-! ## Entry and exit -/

/-- The cell of a sample. -/
@[inline] def encode (x : Int) : Nat := (WideWord.toWord x + 4611686018427387904).toNat

/-- The sample of a cell. -/
@[inline] def decode (c : Nat) : Int := WideWord.ofWord (c.toUInt64 - 4611686018427387904)

/-- The cells of a plane, when every sample lies in `[lo, hi]`. -/
def pack (lo hi : Int) (p : Array Int) : Option (Array Nat) :=
  if p.all fun x => decide (lo ≤ x) && decide (x ≤ hi) then some (p.map encode) else none

theorem encode_holds {x : Int} (h : Mag 72057594037927936 x) : Holds (encode x) x := by
  unfold encode Holds Mag at *
  have := WideWord.toWord_toNat x
  rw [UInt64.toNat_add]
  simp only [UInt64.toNat_ofNat]
  omega

theorem decode_eq {c : Nat} {x : Int} (h : Holds c x) (m : Mag 2305843009213693952 x) :
    decode c = x := by
  have w := word_of_holds h m (by decide)
  unfold decode Holds Mag at *
  refine WideWord.ofWord_eq ?_ (by omega) (by omega)
  rw [UInt64.toNat_sub, w]
  simp only [UInt64.toNat_ofNat]
  omega

private theorem holds_zero : Holds zeroCell 0 := (Int.zero_add _).symm

/-- The cells of a packed plane hold its samples, and the sample zero outside it. -/
theorem pack_spec {lo hi : Int} {p : Array Int} {q : Array Nat} (hlo : -72057594037927936 ≤ lo)
    (hhi : hi ≤ 72057594037927936) (h : pack lo hi p = some q) (i : Nat) :
    Holds (q.getD i zeroCell) (p.getD i 0) ∧ Mag 72057594037927936 (p.getD i 0) := by
  unfold pack at h
  by_cases b : (p.all fun x => decide (lo ≤ x) && decide (x ≤ hi)) = true
  · rw [ite_eq_left b] at h
    rw [Array.all_eq_true] at b
    rw [← Option.some.inj h]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    by_cases hi' : i < p.size
    · have m := b i hi'
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at m
      rw [Array.getElem?_eq_getElem hi', Option.map_some, Option.getD_some, Option.getD_some]
      have m' : Mag 72057594037927936 p[i] := by unfold Mag; omega
      exact ⟨encode_holds m', m'⟩
    · rw [Array.getElem?_eq_none (xs := p) (i := i) (by omega), Option.map_none, Option.getD_none,
        Option.getD_none]
      have z : Mag 72057594037927936 0 := by unfold Mag; omega
      exact ⟨holds_zero, z⟩
  · rw [ite_eq_right b] at h
    exact absurd h (by simp)

end JPEG2000.WideLift
