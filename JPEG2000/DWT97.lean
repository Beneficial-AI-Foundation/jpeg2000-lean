import JPEG2000.Bytes
import JPEG2000.Header
import JPEG2000.DWT53
import Spec.DWT97

/-!
# Fixed-point inverse 9/7 wavelet and theorem C8 (DWT part)

Plan.md §4 (C8), §5.2 "DWT", §5.4 (fixed point, fractional bits per bit depth, C8 bound vs
the T.803 thresholds), §6 item 5, §10 (open question "fixed-point precision for 9/7"), §11
(risk "fixed-point 9/7 misses conformance thresholds"); T.800 Annex F.3 (`IDWT`, `2D_SR`,
`1D_SR` F.3.6, `1D_EXTR` F-4, `1D_FILTR_9-7I` F.3.8.2, equations F-7, Table F.4).

## Number format

A cell `z : Int32` stands for `z / 2^F` (`F` fractional bits, `fracBits depth = 26 − depth`;
the transform itself never looks at `F`: lifting is scale-invariant, so everything below is
stated in units of `2^−F`, "ulps"). Constants have `C = 30` fractional bits
(`kQ … mAlphaQ = round(c · 2^30)`). A lifting step is
`x += rnd(cq · (l + r))`, a scaling `x := rnd(q · x)`, with `rnd t = ⌊(t + 2^29) / 2^30⌋`,
computed in `Int64` from `Int32` operands: `|cq| < 2^31` and `|l + r| ≤ 2^32` keep the
product below `2^63` (`liftStep_exact`, `scaleStep_exact`); `C = 30` is the largest value
with this property. Narrowing back to `Int32` is checked (a flag, no branch in the loop);
if any narrowing would overflow, the tile-component is recomputed by the exact `Rat`
specification (`idwt97Spec`), rounded and saturated.

Layout is that of `JPEG2000.DWT53` (Mallat layout, bands at `Tier2.Geometry.bandRect`).
Compiled code runs `idwt97Word` (task 8.2i): the row and column loops of `DWT53.idwt53Word`
(word indices, columns in batches, results stored straight into the plane) around `sweep97`,
which does the scaling and the four lifting steps in one sweep over a line.
`idwt97Fast_eq_word` (`@[csimp]`) proves it equal to `idwt97Fast`, whose loops are the
reference: `levelLines` (task 8.2b2) loads each row and each column of a level
straight from the plane, de-interleaving the Mallat halves, into an unboxed `Vector Int32`
line (boxed scalars: no allocation per element, one access per read or write), lifts it with
`kernel97` and stores it back. The older loops `levels` reuse the 5/3 load/store loops
through a packed scratch buffer with the buffer kernel `lift1d97`; the proofs are stated for
them, and `Spec.DWTPlane.levelLines_sim` transfers them to the line loops.

## Theorem C8 (DWT)

* Model: `QStep`/`qchain`/`qsr1d`/`qsr2d`/`qsrMulti` — the kernel's arithmetic on integer
  signals with the F-4 extension, structured exactly like `Spec.DWT97`.
* Kernel = model: `lift1d97_eq` (every length, offset, start parity; when the flag stays
  set it also yields `Ok1d`, the no-overflow hypothesis of C8), via `lift1d97_agree` (the
  line kernel equals the in-place packed passes `lift1d97Ref`, cell by cell and flag). The
  plane loops and the level composition are proved in `Spec.DWTPlane` (`idwt97Fast_spec`)
  and exercised by `Tests/DWT97.lean`.
* Error: each fixed-point step = the exact step + a residual bounded by
  `1/2 + |ĉ/2^30 − c| · (operand bound)` (`step_resid`; operands are `Int32`, bound `2^31`).
  The exact chain is linear, local and translation-invariant, so the residuals and the input
  error propagate through the remaining steps with the sharp convolution bound
  `Spec.DWT97.gb`. Result: `qsr1d_err` (1-D, any input error `ε` → `E1 ε`), `qsr2d_err`
  (one level → `E1 (E1 ε)`), `qsrMulti_err` (`n` levels → `En n ε`, by induction),
  `qsrMulti_err_exact` (exact integer inputs → `En n 0` ulps) and `qsrMulti_err_frac`
  (inputs `z / 2^F` → `En n 0 / 2^F` in sample units, via homogeneity of the spec).

## The numbers (the Plan §10 question)

`E1 0 ≈ 12.54` ulps (1-D gain ≈ 2.178), and the per-level growth is `≈ 2.178² ≈ 4.74`:
`En n 0 ≈ 40, 229, 1126, 5380, 25559, 121281` ulps for `n = 1 … 6` (printed by the tests).
With `F = 26 − depth`: 8-bit `F = 18`, bound `0.02 / 0.10 / 0.46` samples at NL = 4/5/6;
12-bit `F = 14`: `0.33 / 1.6 / 7.4`; 16-bit `F = 10`: `5.3 / 25 / 118`. The T.803 class-1
peak thresholds of the 9/7 streams in the corpus (8-bit: 1–6 except three streams with peak
0; 12-bit: ≥ 378) are met on paper for 8 and 12 bits except the peak-0 streams, which no
error bound can guarantee (an exact value near `k + 1/2` can round either way) and are
checked by test. The bound is the product of per-level `ℓ∞` gains and is pessimistic: the
measured errors are far smaller (tests). For 16-bit 9/7 the proved bound is loose; a
tighter multi-level analysis or an `Int64`-cell path would be needed to prove sub-sample
accuracy there.
-/

namespace JPEG2000.DWT97

open JPEG2000.Spec.DWT97
open JPEG2000.Spec.DWT53 (pse pse_mem pse_id)

/-! ## Fixed-point constants (`C = 30` fractional bits) -/

/-- `2^30`, the scale of the fixed-point constants. -/
def cScale : Int := 1073741824

/-- `2^29`, the rounding offset (`½` of `cScale`). -/
def cHalf : Int := 536870912

/-- Round-to-nearest (ties up) of `t / 2^30`: `⌊(t + 2^29) / 2^30⌋`. -/
def rnd (t : Int) : Int := (t + 536870912) / 1073741824

/-- `round(K · 2^30)`. -/
def kQ : Int := 1320889387
/-- `round((1/K) · 2^30)`. -/
def invKQ : Int := 872837284
/-- `round(−δ · 2^30)`. -/
def mDeltaQ : Int := -476211856
/-- `round(−γ · 2^30)`. -/
def mGammaQ : Int := -948018549
/-- `round(−β · 2^30)`. -/
def mBetaQ : Int := 56886969
/-- `round(−α · 2^30)`. -/
def mAlphaQ : Int := 1703098782

/-! ## The fixed-point model on integer signals -/

/-- A fixed-point step together with the exact step it approximates. -/
inductive QStep where
  /-- Lifting on parity `p`: `f j + rnd(cq · (f (j−1) + f (j+1)))`, approximating `lift p c`. -/
  | lifting (p : Int) (c : Rat) (cq : Int)
  /-- Scaling: `rnd(qe · f j)` (even), `rnd(qo · f j)` (odd), approximating `scale ce co`. -/
  | scaling (ce co : Rat) (qe qo : Int)

/-- The action of a fixed-point step on an integer signal. -/
def QStep.apply : QStep → (Int → Int) → (Int → Int)
  | .lifting p _ cq, f => fun j =>
    if j % 2 = p then f j + rnd (cq * (f (j - 1) + f (j + 1))) else f j
  | .scaling _ _ qe qo, f => fun j =>
    if j % 2 = 0 then rnd (qe * f j) else rnd (qo * f j)

/-- The exact step approximated. -/
def QStep.toStep : QStep → Step
  | .lifting p c _ => .lifting p c
  | .scaling ce co _ _ => .scaling ce co

/-- Parity classes are 0 or 1. -/
def QStep.WF : QStep → Prop
  | .lifting p _ _ => p = 0 ∨ p = 1
  | .scaling _ _ _ _ => True

/-- A sequence of fixed-point steps. -/
def qchain : List QStep → (Int → Int) → (Int → Int)
  | [], f => f
  | s :: l, f => qchain l (s.apply f)

/-- The fixed-point inverse 9/7 (F-7 with 30-bit constants). -/
def invQ : List QStep :=
  [.scaling K (1 / K) kQ invKQ, .lifting 0 (-delta) mDeltaQ, .lifting 1 (-gamma) mGammaQ,
   .lifting 0 (-beta) mBetaQ, .lifting 1 (-alpha) mAlphaQ]

/-- `invQ` approximates `invSteps`. -/
theorem invQ_toStep : invQ.map QStep.toStep = invSteps := rfl

/-- The steps of `invQ` are well formed. -/
private theorem invQ_wf : ∀ s ∈ invQ, s.WF := by
  intro s hs
  simp only [invQ, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h <;> subst h <;> simp [QStep.WF]

/-- An integer signal read as a rational one. -/
def castS (q : Int → Int) : Sig := fun k => (q k : Rat)

/-- The residuals of a fixed-point trajectory: after step `i`, the fixed-point value minus
the exact step applied to the previous fixed-point values. -/
def resids : List QStep → (Int → Int) → List Sig
  | [], _ => []
  | s :: l, q => (fun j => (s.apply q j : Rat) - s.toStep.apply (castS q) j) :: resids l (s.apply q)

/-- A fixed-point trajectory is the exact chain perturbed by its residuals. -/
theorem qchain_pert (l : List QStep) : ∀ q,
    castS (qchain l q) = pert (l.map QStep.toStep) (resids l q) (castS q) := by
  induction l with
  | nil => intro q; rfl
  | cons s l ih =>
    intro q
    simp only [qchain, List.map_cons, resids, pert]
    rw [ih]
    congr 1
    funext j
    simp only [castS, add]
    grind

/-! ## Residual bounds -/

/-- `|rnd t − t / 2^30| ≤ 1/2`. -/
theorem rnd_err (t : Int) : ((rnd t : Rat) - (t : Rat) / 1073741824).abs ≤ 1 / 2 := by
  have h1 : 1073741824 * rnd t ≤ t + 536870912 := by unfold rnd; omega
  have h2 : t + 536870912 < 1073741824 * rnd t + 1073741824 := by unfold rnd; omega
  have h1' := Rat.intCast_le_intCast.mpr h1
  have h2' := Rat.intCast_lt_intCast.mpr h2
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at h1' h2'
  apply abs_le_iff.mpr
  constructor <;> grind

/-- The per-parity residual bound `(even, odd)` of a step whose input is bounded by `M`:
rounding (`1/2`) plus the constant's error times the largest operand. -/
def qη (s : QStep) (M : Rat) : Rat × Rat :=
  match s with
  | .lifting p c cq =>
    let e := 1 / 2 + ((cq : Rat) / 1073741824 - c).abs * (2 * M)
    if p = 0 then (e, 0) else (0, e)
  | .scaling ce co qe qo =>
    (1 / 2 + ((qe : Rat) / 1073741824 - ce).abs * M,
     1 / 2 + ((qo : Rat) / 1073741824 - co).abs * M)

/-- `|a·b| ≤ |a|·B` when `|b| ≤ B`. -/
private theorem abs_mul_le_bound (a b B : Rat) (hb : b.abs ≤ B) : (a * b).abs ≤ a.abs * B := by
  have h := abs_mul_le b a B hb
  rw [Rat.mul_comm b a, Rat.mul_comm B] at h
  exact h

/-- Residual of one fixed-point lifting at a lifted position. -/
private theorem lift_res (qk a b cq : Int) (c M : Rat) (ha : ((a : Int) : Rat).abs ≤ M)
    (hb : ((b : Int) : Rat).abs ≤ M) :
    (((qk + rnd (cq * (a + b)) : Int) : Rat) - ((qk : Rat) + c * ((a : Rat) + (b : Rat)))).abs
      ≤ 1 / 2 + ((cq : Rat) / 1073741824 - c).abs * (2 * M) := by
  have e : (((qk + rnd (cq * (a + b)) : Int) : Rat) - ((qk : Rat) + c * ((a : Rat) + (b : Rat))))
      = (((rnd (cq * (a + b)) : Int) : Rat) - ((cq * (a + b) : Int) : Rat) / 1073741824)
        + ((cq : Rat) / 1073741824 - c) * ((a : Rat) + (b : Rat)) := by
    push_cast; grind
  rw [e]
  have h1 := rnd_err (cq * (a + b))
  have hab : ((a : Rat) + (b : Rat)).abs ≤ 2 * M := by
    have := abs_add_le (a : Rat) (b : Rat); grind
  have h2 := abs_mul_le_bound ((cq : Rat) / 1073741824 - c) _ _ hab
  have h3 := abs_add_le (((rnd (cq * (a + b)) : Int) : Rat) - ((cq * (a + b) : Int) : Rat) / 1073741824)
    (((cq : Rat) / 1073741824 - c) * ((a : Rat) + (b : Rat)))
  grind

/-- Residual of one fixed-point scaling. -/
private theorem scale_res (x qe : Int) (ce M : Rat) (hx : ((x : Int) : Rat).abs ≤ M) :
    (((rnd (qe * x) : Int) : Rat) - ce * (x : Rat)).abs
      ≤ 1 / 2 + ((qe : Rat) / 1073741824 - ce).abs * M := by
  have e : (((rnd (qe * x) : Int) : Rat) - ce * (x : Rat))
      = (((rnd (qe * x) : Int) : Rat) - ((qe * x : Int) : Rat) / 1073741824)
        + ((qe : Rat) / 1073741824 - ce) * (x : Rat) := by
    push_cast; grind
  rw [e]
  have h1 := rnd_err (qe * x)
  have h2 := abs_mul_le_bound ((qe : Rat) / 1073741824 - ce) _ _ hx
  have h3 := abs_add_le (((rnd (qe * x) : Int) : Rat) - ((qe * x : Int) : Rat) / 1073741824)
    (((qe : Rat) / 1073741824 - ce) * (x : Rat))
  grind

/-- One step's residual is bounded by `qη` when its input is bounded by `M`. -/
theorem step_resid (s : QStep) (hs : s.WF) (M : Rat) (q : Int → Int)
    (hq : ∀ k, ((q k : Int) : Rat).abs ≤ M) (k : Int) :
    (((s.apply q k : Int) : Rat) - s.toStep.apply (castS q) k).abs
      ≤ pb (qη s M).1 (qη s M).2 k := by
  cases s with
  | lifting p c cq =>
    simp only [QStep.WF] at hs
    simp only [QStep.apply, QStep.toStep, Step.apply, lift, castS, qη, pb]
    by_cases hk : k % 2 = p
    · have := lift_res (q k) (q (k - 1)) (q (k + 1)) cq c M (hq _) (hq _)
      rcases hs with hp | hp <;> subst hp <;>
        simp only [hk, ↓reduceIte, show ¬ (1 : Int) = 0 by decide] <;>
        first | exact this | (simp only [show ¬ (1 : Int) = 0 by omega, ↓reduceIte]; exact this)
    · simp only [hk, ↓reduceIte, Rat.sub_self, Rat.abs_zero]
      rcases hs with hp | hp <;> subst hp <;> split <;> simp_all <;> omega
  | scaling ce co qe qo =>
    simp only [QStep.apply, QStep.toStep, Step.apply, scale, castS, qη, pb]
    split
    · exact scale_res _ _ _ _ (hq k)
    · exact scale_res _ _ _ _ (hq k)

/-- Every state before a step of the fixed-point trajectory is bounded by `M` everywhere. -/
def StagesBounded : List QStep → (Int → Int) → Rat → Prop
  | [], _, _ => True
  | s :: l, q, M => (∀ k, ((q k : Int) : Rat).abs ≤ M) ∧ StagesBounded l (s.apply q) M

/-- Bounded stages give bounded residuals. -/
theorem resids_bound (l : List QStep) (hl : ∀ s ∈ l, s.WF) (M : Rat) : ∀ q,
    StagesBounded l q M →
    ResBound (resids l q) ((l.map fun s => qη s M).map fun e => pb e.1 e.2) := by
  induction l with
  | nil => intro q _; trivial
  | cons s l ih =>
    intro q h
    simp only [resids, List.map_cons, ResBound]
    exact ⟨fun k => step_resid s (hl s List.mem_cons_self) M q h.1 k,
      ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ h.2⟩

/-! ## C8, one dimension -/

/-- `2^31`: every value held in an `Int32` cell is at most this in magnitude. -/
def M32 : Rat := 2147483648

/-- The per-step residual bounds of `invQ` with operands bounded by `2^31`. -/
def ηInv : List (Rat × Rat) := invQ.map fun s => qη s M32

/-- The 1-D error bound at output parity `p` for input errors `≤ ε`: the propagated input
error plus the injected rounding/constant errors. -/
def B1 (p : Int) (ε : Rat) : Rat :=
  gb invSteps p (pb ε ε) + injBound invSteps (ηInv.map fun e => pb e.1 e.2) p

/-- Maximum of two rationals. -/
def rmax (a b : Rat) : Rat := if a ≤ b then b else a

private theorem le_rmax_left (a b : Rat) : a ≤ rmax a b := by unfold rmax; split <;> grind
private theorem le_rmax_right (a b : Rat) : b ≤ rmax a b := by unfold rmax; split <;> grind

/-- **The 1-D error bound** (in units of the last fixed-point bit): the inverse 9/7 pass of
`qsr1d` on inputs within `ε` of the exact ones is within `E1 ε` of `sr1d` (both parities;
`ε + 1/2` covers length-1 signals). -/
def E1 (ε : Rat) : Rat := rmax (rmax (B1 0 ε) (B1 1 ε)) (ε + 1 / 2)

private theorem B1_le_E1 (j : Int) (ε : Rat) : B1 (j % 2) ε ≤ E1 ε := by
  unfold E1
  have h1 := le_rmax_left (rmax (B1 0 ε) (B1 1 ε)) (ε + 1 / 2)
  rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h | h <;> rw [h]
  · exact Rat.le_trans (le_rmax_left _ _) h1
  · exact Rat.le_trans (le_rmax_right _ _) h1

private theorem le_E1 (ε : Rat) : ε + 1 / 2 ≤ E1 ε := le_rmax_right _ _

/-- The fixed-point signal extended by periodic symmetric extension (F-4). -/
def qext (i0 i1 : Int) (y : Int → Int) : Int → Int := fun j => y (pse i0 i1 j)

/-- The fixed-point `1D_SR` model: length 0 unchanged, length 1 copied (even start) or
`⌊y/2⌋` (odd start), otherwise `invQ` on the extended signal. -/
def qsr1d (i0 i1 : Int) (y : Int → Int) : Int → Int :=
  if i1 ≤ i0 then y
  else if i1 = i0 + 1 then (fun j => if i0 % 2 = 0 then y j else y j / 2)
  else qchain invQ (qext i0 i1 y)

/-- No intermediate value of the fixed-point 1-D pass exceeds `2^31` (what the `Int32`
kernel's overflow flag guarantees). -/
def Ok1d (i0 i1 : Int) (y : Int → Int) : Prop :=
  i0 + 2 ≤ i1 → StagesBounded invQ (qext i0 i1 y) M32

/-- **C8 (1-D)**: if the fixed-point inputs are within `ε` of the exact inputs on
`[i0, i1)` and no intermediate value overflows, then every output of the fixed-point
inverse 9/7 is within `E1 ε` of `1D_SR` (`Spec.DWT97.sr1d`) of the exact inputs. -/
theorem qsr1d_err (i0 i1 : Int) (y : Int → Int) (x : Sig) (ε : Rat)
    (hx : ∀ k, i0 ≤ k → k < i1 → (((y k : Int) : Rat) - x k).abs ≤ ε) (hok : Ok1d i0 i1 y)
    (j : Int) (h0 : i0 ≤ j) (h1 : j < i1) :
    (((qsr1d i0 i1 y j : Int) : Rat) - sr1d i0 i1 x j).abs ≤ E1 ε := by
  unfold qsr1d sr1d
  by_cases he : i1 ≤ i0
  · omega
  · by_cases h2 : i1 = i0 + 1
    · subst h2
      have hj : j = i0 := by omega
      subst hj
      have hxe := hx j (by omega) (by omega)
      have hε := le_E1 ε
      have hnn : 0 ≤ ε := Rat.le_trans Rat.abs_nonneg hxe
      simp only [show ¬ j + 1 ≤ j by omega, ↓reduceIte]
      by_cases hp : j % 2 = 0
      · simp only [hp, ↓reduceIte]; grind
      · simp only [hp, ↓reduceIte]
        have ha := abs_le_iff.mp hxe
        have k1 : 2 * (y j / 2) ≤ y j := by omega
        have k2 : y j ≤ 2 * (y j / 2) + 1 := by omega
        have k1' := Rat.intCast_le_intCast.mpr k1
        have k2' := Rat.intCast_le_intCast.mpr k2
        simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at k1' k2'
        apply Rat.le_trans _ hε
        apply abs_le_iff.mpr
        constructor <;> grind
    · have hl : i0 + 2 ≤ i1 := by omega
      simp only [he, h2, ↓reduceIte]
      have hp := congrFun (qchain_pert invQ (qext i0 i1 y)) j
      simp only [castS] at hp
      rw [hp, invQ_toStep, pert_eq]
      have hlin : chain invSteps (castS (qext i0 i1 y)) j - chain invSteps (ext i0 i1 x) j
          = chain invSteps (add (castS (qext i0 i1 y)) (smul (-1) (ext i0 i1 x))) j := by
        rw [chain_add, chain_smul]; simp only [add, smul]; grind
      have hb1 := chain_bound invSteps (add (castS (qext i0 i1 y)) (smul (-1) (ext i0 i1 x))) j
        (pb ε ε) (by
          intro k
          have := hx _ (pse_mem hl k).1 (pse_mem hl k).2
          simp only [add, smul, castS, qext, ext, pb]
          split <;> (have e : ((y (pse i0 i1 k) : Int) : Rat) + -1 * x (pse i0 i1 k)
              = ((y (pse i0 i1 k) : Int) : Rat) - x (pse i0 i1 k) := by grind) <;> rw [e] <;>
            exact this)
      have hb2 := pert_zero_bound invSteps _ _ (resids_bound invQ invQ_wf M32 _ (hok hl)) j
      rw [gb_mod] at hb1
      rw [injBound_mod] at hb2
      have hB := B1_le_E1 j ε
      unfold B1 at hB
      simp only [add]
      have := abs_add_le (chain invSteps (add (castS (qext i0 i1 y)) (smul (-1) (ext i0 i1 x))) j)
        (pert invSteps (resids invQ (qext i0 i1 y)) zero j)
      have e : chain invSteps (castS (qext i0 i1 y)) j + pert invSteps (resids invQ (qext i0 i1 y)) zero j
          - chain invSteps (ext i0 i1 x) j
          = chain invSteps (add (castS (qext i0 i1 y)) (smul (-1) (ext i0 i1 x))) j
            + pert invSteps (resids invQ (qext i0 i1 y)) zero j := by rw [← hlin]; grind
      rw [e]
      simp only [ηInv] at hB
      grind

/-! ## C8, two dimensions and multi-level -/

open JPEG2000.Spec.DWT53 (Rect)

/-- An integer grid read as a rational one. -/
def castG (g : Spec.DWT53.Grid) : Grid := ⟨fun u v => (g.get u v : Rat)⟩

/-- Fixed-point `HOR_SR`: `qsr1d` on every row. -/
def qhorSR (r : Rect) (g : Spec.DWT53.Grid) : Spec.DWT53.Grid :=
  ⟨fun u v => qsr1d r.u0 r.u1 (fun u' => g.get u' v) u⟩

/-- Fixed-point `VER_SR`: `qsr1d` on every column. -/
def qverSR (r : Rect) (g : Spec.DWT53.Grid) : Spec.DWT53.Grid :=
  ⟨fun u v => qsr1d r.v0 r.v1 (fun v' => g.get u v') v⟩

/-- Fixed-point `2D_SR` (rows, then columns), materialised per pass. -/
def qsr2d (r : Rect) (g : Spec.DWT53.Grid) : Spec.DWT53.Grid :=
  Spec.DWT53.memo r (qverSR r (Spec.DWT53.memo r (qhorSR r g)))

/-- No 1-D pass of `qsr2d` overflows `Int32`. -/
def Ok2d (r : Rect) (g : Spec.DWT53.Grid) : Prop :=
  (∀ v, r.v0 ≤ v → v < r.v1 → Ok1d r.u0 r.u1 (fun u' => g.get u' v)) ∧
  (∀ u, r.u0 ≤ u → u < r.u1 → Ok1d r.v0 r.v1 (fun v' => (qhorSR r g).get u v'))

/-- **C8 (2-D, one level)**: inputs within `ε` on the rectangle and no overflow give outputs
within `E1 (E1 ε)` of `sr2d` (rows then columns). -/
theorem qsr2d_err (r : Rect) (g : Spec.DWT53.Grid) (x : Grid) (ε : Rat)
    (hx : ∀ u v, r.mem u v → (((g.get u v : Int) : Rat) - x.get u v).abs ≤ ε)
    (hok : Ok2d r g) (u v : Int) (h : r.mem u v) :
    ((((qsr2d r g).get u v : Int) : Rat) - (sr2d r x).get u v).abs ≤ E1 (E1 ε) := by
  simp only [qsr2d, sr2d, Spec.DWT53.memo_eq, memo_eq, qverSR, verSR]
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply qsr1d_err _ _ _ _ _ _ (hok.2 u h0 h1) v h2 h3
  intro k hk0 hk1
  simp only [qhorSR, horSR]
  apply qsr1d_err _ _ _ _ _ _ (hok.1 k hk0 hk1) u h0 h1
  intro m hm0 hm1
  exact hx m k ⟨hm0, hm1, hk0, hk1⟩

/-- Fixed-point `IDWT` over `n` levels (the structure of `Spec.DWT97.srMulti`). -/
def qsrMulti : Rect → Nat → Spec.DWT53.Dec → Spec.DWT53.Grid
  | _, 0, d => d.ll
  | r, n + 1, ⟨ll, (hl, lh, hh) :: rest⟩ =>
    qsr2d r (Spec.DWT53.interleave (qsrMulti r.half n ⟨ll, rest⟩) hl lh hh)
  | _, _ + 1, ⟨ll, []⟩ => ll

/-- No 1-D pass of `qsrMulti` overflows `Int32`. -/
def OkMulti : Rect → Nat → Spec.DWT53.Dec → Prop
  | _, 0, _ => True
  | r, n + 1, ⟨ll, (hl, lh, hh) :: rest⟩ =>
    OkMulti r.half n ⟨ll, rest⟩ ∧
    Ok2d r (Spec.DWT53.interleave (qsrMulti r.half n ⟨ll, rest⟩) hl lh hh)
  | _, _ + 1, ⟨_, []⟩ => True

/-- An integer grid within `ε` of a rational one, everywhere. -/
def GClose (ε : Rat) (gq : Spec.DWT53.Grid) (gx : Grid) : Prop :=
  ∀ u v, (((gq.get u v : Int) : Rat) - gx.get u v).abs ≤ ε

/-- Detail bands within `ε`, level by level (equal numbers of levels). -/
def DetClose (ε : Rat) :
    List (Spec.DWT53.Grid × Spec.DWT53.Grid × Spec.DWT53.Grid) → List (Grid × Grid × Grid) → Prop
  | [], [] => True
  | (a, b, c) :: l, (a', b', c') :: l' =>
    GClose ε a a' ∧ GClose ε b b' ∧ GClose ε c c' ∧ DetClose ε l l'
  | _, _ => False

/-- A fixed-point decomposition within `ε` of a rational one. -/
def DecClose (ε : Rat) (dq : Spec.DWT53.Dec) (dx : Dec) : Prop :=
  GClose ε dq.ll dx.ll ∧ DetClose ε dq.details dx.details

/-- **The multi-level error bound** `E(NL)` (units of the last fixed-point bit) for input
errors `≤ ε`: each level applies `E1` twice (rows, columns) to the larger of the LL error
and `ε`. -/
def En : Nat → Rat → Rat
  | 0, ε => ε
  | n + 1, ε => E1 (E1 (rmax (En n ε) ε))

private theorem le_En (n : Nat) (ε : Rat) : ε ≤ En n ε := by
  cases n with
  | zero => exact Rat.le_refl
  | succ n =>
    simp only [En]
    have a := le_E1 (rmax (En n ε) ε)
    have b := le_E1 (E1 (rmax (En n ε) ε))
    have c := le_rmax_right (En n ε) ε
    grind

/-- **C8 (multi-level)**: for every number of levels `n`, every rectangle and every
fixed-point decomposition within `ε` of a rational one, if no 1-D pass overflows `Int32`,
the fixed-point inverse 9/7 `qsrMulti` is within `En n ε` of `Spec.DWT97.srMulti` at every
sample of the rectangle. -/
theorem qsrMulti_err (n : Nat) : ∀ (r : Rect) (dq : Spec.DWT53.Dec) (dx : Dec) (ε : Rat),
    DecClose ε dq dx → OkMulti r n dq → ∀ u v, r.mem u v →
    ((((qsrMulti r n dq).get u v : Int) : Rat) - (srMulti r n dx).get u v).abs ≤ En n ε := by
  induction n with
  | zero => intro r dq dx ε h _ u v _; exact h.1 u v
  | succ n ih =>
    intro r dq dx ε h hok u v hm
    obtain ⟨llq, detq⟩ := dq
    obtain ⟨llx, detx⟩ := dx
    obtain ⟨hll, hdet⟩ := h
    cases detq with
    | nil =>
      cases detx with
      | nil =>
        simp only [qsrMulti, srMulti]
        exact Rat.le_trans (hll u v) (le_En (n + 1) ε)
      | cons _ _ => exact absurd hdet (by simp [DetClose])
    | cons bq restq =>
      cases detx with
      | nil => exact absurd hdet (by simp [DetClose])
      | cons bx restx =>
        obtain ⟨hlq, lhq, hhq⟩ := bq
        obtain ⟨hlx, lhx, hhx⟩ := bx
        obtain ⟨c1, c2, c3, crest⟩ := hdet
        obtain ⟨hok1, hok2⟩ := hok
        simp only [qsrMulti, srMulti, En]
        apply qsr2d_err _ _ _ _ _ hok2 u v hm
        intro u' v' hm'
        have m1 := le_rmax_left (En n ε) ε
        have m2 := le_rmax_right (En n ε) ε
        simp only [Spec.DWT53.interleave, interleave]
        by_cases hu : u' % 2 = 0 <;> by_cases hv : v' % 2 = 0 <;> simp only [hu, hv, ↓reduceIte]
        · have hr : r.half.mem (u' / 2) (v' / 2) := by
            obtain ⟨a, b, c, d⟩ := hm'
            simp only [Rect.half, Rect.mem]; omega
          exact Rat.le_trans (ih r.half ⟨llq, restq⟩ ⟨llx, restx⟩ ε ⟨hll, crest⟩ hok1 _ _ hr) m1
        · exact Rat.le_trans (c2 _ _) m2
        · exact Rat.le_trans (c1 _ _) m2
        · exact Rat.le_trans (c3 _ _) m2

/-- An integer decomposition read as a rational one (the exact inputs `z`, in units of the
last fixed-point bit). -/
def castDec (d : Spec.DWT53.Dec) : Dec :=
  ⟨castG d.ll, d.details.map fun b => (castG b.1, castG b.2.1, castG b.2.2)⟩

theorem castDec_close (d : Spec.DWT53.Dec) : DecClose 0 d (castDec d) := by
  have hg : ∀ g : Spec.DWT53.Grid, GClose 0 g (castG g) := by
    intro g u v; simp [castG, Rat.sub_self]
  refine ⟨hg _, ?_⟩
  obtain ⟨_, det⟩ := d
  simp only [castDec]
  induction det with
  | nil => trivial
  | cons b rest ih => exact ⟨hg _, hg _, hg _, ih⟩

/-- **C8 (multi-level, exact fixed-point inputs)**: the inputs are the integers `z` of the
decomposition (a value `z` stands for `z / 2^F`); if no pass overflows, every output sample
of `qsrMulti` is within `En n 0` units of `2^−F` of `Spec.DWT97.srMulti` applied to the
exact inputs. -/
theorem qsrMulti_err_exact (n : Nat) (r : Rect) (d : Spec.DWT53.Dec) (hok : OkMulti r n d)
    (u v : Int) (hm : r.mem u v) :
    ((((qsrMulti r n d).get u v : Int) : Rat) - (srMulti r n (castDec d)).get u v).abs
      ≤ En n 0 :=
  qsrMulti_err n r d (castDec d) 0 (castDec_close d) hok u v hm

/-- **C8 for the inverse 9/7 (multi-level, `F` fractional bits)**: a fixed-point
decomposition `d` (each cell `z` standing for `z / 2^F`) is reconstructed by `qsrMulti`
(the arithmetic of the `Int32` kernel) within `En n 0 / 2^F` of the exact `Rat`
specification `Spec.DWT97.srMulti` applied to the exact inputs `z / 2^F`, at every sample of
the rectangle, for every number of levels, provided no 1-D pass overflows `Int32`. -/
theorem qsrMulti_err_frac (F n : Nat) (r : Rect) (d : Spec.DWT53.Dec) (hok : OkMulti r n d)
    (u v : Int) (hm : r.mem u v) :
    ((((qsrMulti r n d).get u v : Int) : Rat) / ((2 ^ F : Nat) : Rat)
      - (srMulti r n ((castDec d).smul (1 / ((2 ^ F : Nat) : Rat)))).get u v).abs
      ≤ En n 0 / ((2 ^ F : Nat) : Rat) := by
  have h := qsrMulti_err_exact n r d hok u v hm
  rw [srMulti_smul]
  have hD : (0 : Rat) < ((2 ^ F : Nat) : Rat) := by
    have : 0 < 2 ^ F := Nat.two_pow_pos F
    exact_mod_cast this
  generalize ((2 ^ F : Nat) : Rat) = D at hD ⊢
  generalize (((qsrMulti r n d).get u v : Int) : Rat) = a at h ⊢
  simp only [Grid.smul]
  generalize (srMulti r n (castDec d)).get u v = b at h ⊢
  have hk : (0 : Rat) ≤ 1 / D := by
    have := Rat.le_of_lt (Rat.inv_pos.mpr hD)
    rw [Rat.div_def, Rat.one_mul]; exact this
  have e : a / D - 1 / D * b = (a - b) * (1 / D) := by grind
  rw [e]
  have := abs_mul_le (a - b) (1 / D) (En n 0) h
  rw [Rat.abs_of_nonneg hk] at this
  have e2 : En n 0 * (1 / D) = En n 0 / D := by grind
  rw [e2] at this
  exact this

end JPEG2000.DWT97

namespace JPEG2000.DWT97

open JPEG2000.Bytes
open JPEG2000.Header (Rect)
open JPEG2000.DWT53 (Buf idx_lt lnb rnb loadRow storeRow loadCols storeCols batch halfN halfN_le
  toDec specRect ofGrid sat32)
open JPEG2000.Spec.DWT97 (srMulti)

/-- The error location of this module. -/
def loc : Location := .at .dwt

/-! ## Fixed-point 1-D kernel on `Int32` cells -/

/-- `round(K·2^30)` as `Int64`. -/ def kQ64 : Int64 := 1320889387
/-- `round((1/K)·2^30)` as `Int64`. -/ def invKQ64 : Int64 := 872837284
/-- `round(−δ·2^30)` as `Int64`. -/ def mDeltaQ64 : Int64 := -476211856
/-- `round(−γ·2^30)` as `Int64`. -/ def mGammaQ64 : Int64 := -948018549
/-- `round(−β·2^30)` as `Int64`. -/ def mBetaQ64 : Int64 := 56886969
/-- `round(−α·2^30)` as `Int64`. -/ def mAlphaQ64 : Int64 := 1703098782

/-- `rnd` in `Int64`: `(t + 2^29) >>> 30`. -/
@[inline] def rnd64 (t : Int64) : Int64 := (t + 536870912) >>> 30

/-- One fixed-point lifting pass over cells `[off, off + n)` (`n ≥ 2`), visiting
`i, i + 2, …`: `x += rnd(cq · (l + r))` with the neighbours mirrored at both ends (F-4), in
`Int64`; `ok` becomes `false` if a result does not fit in `Int32`. -/
def liftPass97 {N : Nat} (cq : Int64) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (ok : Bool) : Buf N × Bool :=
  if hi : i < n then
    let l := lnb i
    let r := rnb n i
    have hl : l < n := by simp only [l, lnb]; split <;> omega
    have hr : r < n := by simp only [r, rnb]; split <;> omega
    let xl := (b.get (off + l) (by omega)).toInt64
    let xr := (b.get (off + r) (by omega)).toInt64
    let xi := (b.get (off + i) (by omega)).toInt64
    let v : Int64 := xi + rnd64 (cq * (xl + xr))
    let w := v.toInt32
    liftPass97 cq off n hN hn (b.set (off + i) w (by omega)) (i + 2) (ok && w.toInt64 == v)
  else (b, ok)
termination_by n - i

/-- The fixed-point scaling pass over cells `[off, off + n)`, from `i`: `x := rnd(q · x)`
with `q = qe` at absolute even positions (`(par + i)` even) and `qo` at odd ones. -/
def scalePass97 {N : Nat} (qe qo : Int64) (par off n : Nat) (hN : off + n ≤ N)
    (b : Buf N) (i : Nat) (ok : Bool) : Buf N × Bool :=
  if hi : i < n then
    let q := if (par + i) % 2 = 0 then qe else qo
    let v : Int64 := rnd64 (q * (b.get (off + i) (by omega)).toInt64)
    let w := v.toInt32
    scalePass97 qe qo par off n hN (b.set (off + i) w (by omega)) (i + 1) (ok && w.toInt64 == v)
  else (b, ok)
termination_by n - i

/-- Reference form of the kernel: fixed-point `1D_SR` (F.3.6 with F-7) in place on cells `[off, off + n)` holding
interleaved coefficients whose first has absolute parity `par`: length 1 at an odd position
is halved (`⌊y/2⌋`); length ≥ 2 runs the scaling, then δ (even), γ (odd), β (even),
α (odd). -/
def lift1d97Ref {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool) :
    Buf N × Bool :=
  if hn : 2 ≤ n then
    let s0 := scalePass97 kQ64 invKQ64 par off n hN b 0 ok
    let s1 := liftPass97 mDeltaQ64 off n hN hn s0.1 (par % 2) s0.2
    let s2 := liftPass97 mGammaQ64 off n hN hn s1.1 ((par + 1) % 2) s1.2
    let s3 := liftPass97 mBetaQ64 off n hN hn s2.1 (par % 2) s2.2
    liftPass97 mAlphaQ64 off n hN hn s3.1 ((par + 1) % 2) s3.2
  else if h1 : n = 1 then
    if par % 2 = 1 then
      (b.set off (b.get off (by omega) >>> 1) (by omega), ok)
    else (b, ok)
  else (b, ok)

/-! ## The production kernel on an unboxed line

The passes above read and write four packed bytes per access. The production kernel loads the
line once into a `Vector Int32 n` (boxed scalars: no allocation per element), runs the same five
passes on it with single-element accesses, and stores it back once. `lift1d97_agree` proves it
equal, cell by cell and flag included, to `lift1d97Ref`. -/

/-- `liftPass97` on an unboxed line. -/
def liftLine (cq : Int64) (n : Nat) (hn : 2 ≤ n) (v : Vector Int32 n) (i : Nat) (ok : Bool) :
    Vector Int32 n × Bool :=
  if hi : i < n then
    let l := lnb i
    let r := rnb n i
    have hl : l < n := by simp only [l, lnb]; split <;> omega
    have hr : r < n := by simp only [r, rnb]; split <;> omega
    let x : Int64 := v[i].toInt64 + rnd64 (cq * (v[l].toInt64 + v[r].toInt64))
    let w := x.toInt32
    liftLine cq n hn (v.set i w hi) (i + 2) (ok && w.toInt64 == x)
  else (v, ok)
termination_by n - i

/-- `scalePass97` on an unboxed line. -/
def scaleLine (qe qo : Int64) (par n : Nat) (v : Vector Int32 n) (i : Nat) (ok : Bool) :
    Vector Int32 n × Bool :=
  if hi : i < n then
    let q := if (par + i) % 2 = 0 then qe else qo
    let x : Int64 := rnd64 (q * v[i].toInt64)
    let w := x.toInt32
    scaleLine qe qo par n (v.set i w hi) (i + 1) (ok && w.toInt64 == x)
  else (v, ok)
termination_by n - i

/-- Copy cells `[off + i, off + n)` of a buffer into positions `[i, n)` of a line. -/
def loadLine {N : Nat} (off n : Nat) (hN : off + n ≤ N) (b : Buf N) (v : Vector Int32 n)
    (i : Nat) : Vector Int32 n :=
  if hi : i < n then loadLine off n hN b (v.set i (b.get (off + i) (by omega)) hi) (i + 1) else v
termination_by n - i

/-- Copy a line back to cells `[off, off + n)`, from position `i`. -/
def storeLine {N : Nat} (off n : Nat) (hN : off + n ≤ N) (v : Vector Int32 n) (b : Buf N)
    (i : Nat) : Buf N :=
  if hi : i < n then storeLine off n hN v (b.set (off + i) v[i] (by omega)) (i + 1) else b
termination_by n - i

/-- Fixed-point `1D_SR` (F.3.6 with F-7) on an unboxed line of `n` interleaved coefficients
whose first has absolute parity `par`: length 1 at an odd position is halved (`⌊y/2⌋`);
length ≥ 2 runs the scaling, then δ (even), γ (odd), β (even), α (odd). `ok` becomes `false`
if a result does not fit in `Int32`. -/
def kernel97 (n par : Nat) (v : Vector Int32 n) (ok : Bool) : Vector Int32 n × Bool :=
  if hn : 2 ≤ n then
    let s0 := scaleLine kQ64 invKQ64 par n v 0 ok
    let s1 := liftLine mDeltaQ64 n hn s0.1 (par % 2) s0.2
    let s2 := liftLine mGammaQ64 n hn s1.1 ((par + 1) % 2) s1.2
    let s3 := liftLine mBetaQ64 n hn s2.1 (par % 2) s2.2
    liftLine mAlphaQ64 n hn s3.1 ((par + 1) % 2) s3.2
  else if h1 : n = 1 then
    if par % 2 = 1 then (v.set 0 (v[0] >>> 1), ok) else (v, ok)
  else (v, ok)

/-- Fixed-point `1D_SR` in place on cells `[off, off + n)` of a buffer: load the line, run
`kernel97`, store it back. Equal to `lift1d97Ref` (`lift1d97_agree`). This is the kernel of
the reference loops; the line loops call `kernel97` directly. -/
def lift1d97 {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool) :
    Buf N × Bool :=
  let s := kernel97 n par (loadLine off n hN b (Vector.replicate n 0) 0) ok
  (storeLine off n hN s.1 b 0, s.2)

/-! ## Reference row and column passes, levels (the 5/3 loops of `JPEG2000.DWT53` with
`lift1d97`, through a packed scratch buffer; the proofs in `Spec.DWTPlane` run on these) -/

/-- `HOR_SR` on rows `y, …, H − 1` of the level `[u0, u1) × [v0, v1)`. -/
def rowPass {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat) (hW : u1 - u0 ≤ pw)
    (hH : H ≤ N / pw) (hT : u1 - u0 ≤ T) (P : Buf N) (tmp : Buf T) (ok : Bool) (y : Nat) :
    Buf N × Buf T × Bool :=
  if hy : y < H then
    let tmp := loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0
    let (tmp, ok) := lift1d97 0 (u1 - u0) (u0 % 2) (by omega) tmp ok
    let P := storeRow pw hN (u1 - u0) y hW (by omega) tmp hT P 0
    rowPass pw hN u0 u1 H hW hH hT P tmp ok (y + 1)
  else (P, tmp, ok)
termination_by H - y

/-- Lifts the `bw` columns held in `tmp` (column `c` at `[c·H, c·H + H)`), from `c`. -/
def liftCols {T : Nat} (H par bw : Nat) (hT : bw * H ≤ T) (tmp : Buf T) (ok : Bool)
    (c : Nat) : Buf T × Bool :=
  if hc : c < bw then
    have : c * H + H ≤ bw * H := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    let (tmp, ok) := lift1d97 (c * H) H par (by omega) tmp ok
    liftCols H par bw hT tmp ok (c + 1)
  else (tmp, ok)
termination_by bw - c

/-- `VER_SR` on columns `x, …, W − 1` of the level, in batches of up to `batch` columns. -/
def colPass {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat) (hW : W ≤ pw)
    (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (P : Buf N) (tmp : Buf T)
    (ok : Bool) (x : Nat) : Buf N × Buf T × Bool :=
  if hx : x < W then
    let bw := min batch (W - x)
    have hbw : bw * (v1 - v0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hT
    have hxb : x + bw ≤ pw := by omega
    let tmp := loadCols pw hN v0 v1 x bw hxb hH hbw P tmp 0 0
    let (tmp, ok) := liftCols (v1 - v0) (v0 % 2) bw hbw tmp ok 0
    let P := storeCols pw hN (v1 - v0) x bw hxb hH hbw tmp P 0 0
    have : 0 < bw := by simp only [bw, batch]; omega
    colPass pw hN W v0 v1 hW hH hT P tmp ok (x + bw)
  else (P, tmp, ok)
termination_by W - x

/-- Runs levels `k, k − 1, …, 1`. -/
def levels {N T : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw)
    (hT : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    Nat → Buf N → Buf T → Bool → Buf N × Bool
  | 0, P, _, ok => (P, ok)
  | k + 1, P, tmp, ok =>
    let r := halfN tc k
    have hr : r.x1 - r.x0 ≤ tc.x1 - tc.x0 ∧ r.y1 - r.y0 ≤ tc.y1 - tc.y0 := halfN_le tc k
    let (P, tmp, ok) := rowPass pw hN r.x0 r.x1 (r.y1 - r.y0) (by omega) (by omega) (by omega)
      P tmp ok 0
    let (P, tmp, ok) := colPass pw hN (r.x1 - r.x0) r.y0 r.y1 (by omega) (by omega)
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT) P tmp ok 0
    levels tc pw hN hpw hph hT hT2 k P tmp ok

/-! ## Line loops: lines loaded straight from the plane

`HOR_SR` loads each row of the level, de-interleaving the Mallat halves, directly into an
unboxed line, runs `kernel97` and stores it back; `VER_SR` does the same per column. No packed
scratch buffer is involved. `Spec.DWTPlane.levelLines_sim` proves the result cell for cell
(and the flag) equal to the reference loops above. -/

/-- Load row `y` of the level `[u0, u1)` interleaved (Mallat cell `srcIdx i`) into a line, from `i`. -/
def loadRowLine {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 y : Nat) (hW : u1 - u0 ≤ pw)
    (hy : y < N / pw) (P : Buf N) (v : Vector Int32 (u1 - u0)) (i : Nat) : Vector Int32 (u1 - u0) :=
  if hi : i < u1 - u0 then
    let s := DWT53.srcIdx u0 ((u1 + 1) / 2 - (u0 + 1) / 2) i
    have hs : s < u1 - u0 := DWT53.srcIdx_lt hi
    loadRowLine pw hN u0 u1 y hW hy P (v.set i (P.get (y * pw + s) (by rw [hN]; exact idx_lt (by omega) hy)) hi) (i + 1)
  else v
termination_by u1 - u0 - i

/-- Store a line to row `y`, positions `[i, W)`. -/
def storeRowLine {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat) (hW : W ≤ pw)
    (hy : y < N / pw) (v : Vector Int32 W) (P : Buf N) (i : Nat) : Buf N :=
  if hi : i < W then
    storeRowLine pw hN W y hW hy v (P.set (y * pw + i) v[i] (by rw [hN]; exact idx_lt (by omega) hy)) (i + 1)
  else P
termination_by W - i

/-- `HOR_SR` (F.3.4) on rows `y, …, H − 1` of the level `[u0, u1)`, one unboxed line per row. -/
def rowLines {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat) (hW : u1 - u0 ≤ pw)
    (hH : H ≤ N / pw) (P : Buf N) (ok : Bool) (y : Nat) : Buf N × Bool :=
  if hy : y < H then
    let v := loadRowLine pw hN u0 u1 y hW (by omega) P (Vector.replicate (u1 - u0) 0) 0
    let (v, ok) := kernel97 (u1 - u0) (u0 % 2) v ok
    let P := storeRowLine pw hN (u1 - u0) y hW (by omega) v P 0
    rowLines pw hN u0 u1 H hW hH P ok (y + 1)
  else (P, ok)
termination_by H - y

/-- Load column `x` of the level `[v0, v1)` interleaved (Mallat row `srcIdx i`) into a line, from `i`. -/
def loadColLine {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x : Nat) (hx : x < pw)
    (hH : v1 - v0 ≤ N / pw) (P : Buf N) (v : Vector Int32 (v1 - v0)) (i : Nat) : Vector Int32 (v1 - v0) :=
  if hi : i < v1 - v0 then
    let s := DWT53.srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) i
    have hs : s < v1 - v0 := DWT53.srcIdx_lt hi
    loadColLine pw hN v0 v1 x hx hH P (v.set i (P.get (s * pw + x) (by rw [hN]; exact idx_lt hx (by omega))) hi) (i + 1)
  else v
termination_by v1 - v0 - i

/-- Store a line to column `x`, rows `[i, H)`. -/
def storeColLine {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x : Nat) (hx : x < pw)
    (hH : H ≤ N / pw) (v : Vector Int32 H) (P : Buf N) (i : Nat) : Buf N :=
  if hi : i < H then
    storeColLine pw hN H x hx hH v (P.set (i * pw + x) v[i] (by rw [hN]; exact idx_lt hx (by omega))) (i + 1)
  else P
termination_by H - i

/-- `VER_SR` (F.3.5) on columns `x, …, W − 1` of the level `[v0, v1)`, one unboxed line per column. -/
def colLines {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat) (hW : W ≤ pw)
    (hH : v1 - v0 ≤ N / pw) (P : Buf N) (ok : Bool) (x : Nat) : Buf N × Bool :=
  if hx : x < W then
    let v := loadColLine pw hN v0 v1 x (by omega) hH P (Vector.replicate (v1 - v0) 0) 0
    let (v, ok) := kernel97 (v1 - v0) (v0 % 2) v ok
    let P := storeColLine pw hN (v1 - v0) x (by omega) hH v P 0
    colLines pw hN W v0 v1 hW hH P ok (x + 1)
  else (P, ok)
termination_by W - x

/-- Runs levels `k, k − 1, …, 1` with the line loops (`idwt97Word` is the compiled form). -/
def levelLines {N : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw) :
    Nat → Buf N → Bool → Buf N × Bool
  | 0, P, ok => (P, ok)
  | k + 1, P, ok =>
    let r := halfN tc k
    have hr : r.x1 - r.x0 ≤ tc.x1 - tc.x0 ∧ r.y1 - r.y0 ≤ tc.y1 - tc.y0 := halfN_le tc k
    let (P, ok) := rowLines pw hN r.x0 r.x1 (r.y1 - r.y0) (by omega) (by omega) P ok 0
    let (P, ok) := colLines pw hN (r.x1 - r.x0) r.y0 r.y1 (by omega) (by omega) P ok 0
    levelLines tc pw hN hpw hph k P ok

/-! ## Entry points -/

/-- The fractional bits `F` used for a component of bit depth `depth` (≤ 26): `26 − depth`.
With `F` bits the integer part has `31 − F = depth + 5` bits, enough for the worst-case
9/7 intermediate growth (worst-case `ℓ1` gain of every intermediate lifting value over
the image samples ≈ 4.85 per dimension, ≈ 23.5 in 2-D, computed offline from impulse
responses of forward + inverse) with a factor 2 margin for quantisation noise. Dequantisation (task
5.1) must deliver `round(value · 2^F)`. -/
def fracBits (depth : Nat) : Nat := 26 - depth

/-- Fast path: in-place fixed-point lifting; `none` if some intermediate value does not fit
`Int32`. `p` must be `(tc.x1 − tc.x0) × (tc.y1 − tc.y0)`. -/
def idwt97Fast (p : Plane) (tc : Rect) (nl : Nat) : Option Plane :=
  if hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    if hz : p.width = 0 ∨ p.height = 0 then some p
    else
      let pw := p.width
      let N := pw * p.height
      have hpw : 0 < pw := by omega
      have hdiv : N / pw = p.height := by simp only [N]; rw [Nat.mul_div_cancel_left _ hpw]
      have hN : N = pw * (N / pw) := by rw [hdiv]
      let (P, ok) := levelLines tc pw hN (by omega) (by rw [hdiv]; omega) nl ⟨p, rfl⟩ true
      if ok then some P.1 else none
  else none

/-! ## Compiled loops: the five steps in one sweep, machine-word indices

`idwt97Fast` above is the reference form. `idwt97Word` below computes the same option and
replaces it in compiled code (`idwt97Fast_eq_word`, `@[csimp]`). It has the shape of
`DWT53.idwt53Word`, whose plane reads, writes and interleaving loads it reuses: `USize`
indices, columns loaded `batch` at a time, results stored straight into the plane. Only the
line kernel differs: `sweep97` runs the scaling and the lifting steps δ, γ, β, α (F-7) in one
sweep, holding one pending value of each step in a register. -/

open JPEG2000.DWT53 (Cells Axis loadRowWord loadColsWord batchWord)

/-! ### Exact machine-word index arithmetic below `2^32` -/

/-- `USize` addition below `2^32` is exact. -/
private theorem uadd {a b : USize} (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

private theorem u0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_32 (by decide)
private theorem u1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
private theorem u2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt_32 (by decide)
private theorem u3 : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt_32 (by decide)
private theorem u4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- `a + 1`, exact. -/
private theorem uadd1 {a : USize} (h : a.toNat < 4294967295) : (a + 1).toNat = a.toNat + 1 := by
  rw [uadd (by rw [u1]; omega), u1]

/-- `a + 2`, exact. -/
private theorem uadd2 {a : USize} (h : a.toNat < 4294967294) : (a + 2).toNat = a.toNat + 2 := by
  rw [uadd (by rw [u2]; omega), u2]

/-! ### The line kernel -/

/-- `round(K·2^30)` as a machine word (an `Int64` literal would be read from a lazily
initialised cell at every use). -/
@[inline] def kW : UInt64 := 1320889387
/-- `round((1/K)·2^30)` as a machine word. -/ @[inline] def invKW : UInt64 := 872837284
/-- `round(−δ·2^30)` as a machine word. -/ @[inline] def mDeltaW : UInt64 := 18446744073233339760
/-- `round(−γ·2^30)` as a machine word. -/ @[inline] def mGammaW : UInt64 := 18446744072761533067
/-- `round(−β·2^30)` as a machine word. -/ @[inline] def mBetaW : UInt64 := 56886969
/-- `round(−α·2^30)` as a machine word. -/ @[inline] def mAlphaW : UInt64 := 1703098782

/-- `rnd64 (c · x)`. -/
@[inline] def mulW (c : UInt64) (x : Int64) : Int64 :=
  (c.toInt64 * x + (536870912 : UInt64).toInt64) >>> (30 : UInt64).toInt64

/-- One scaling, before narrowing. -/
@[inline] def scaleW (c : UInt64) (x : Int32) : Int64 := mulW c x.toInt64

/-- One lifting step, before narrowing. -/
@[inline] def liftW (c : UInt64) (l r x : Int32) : Int64 :=
  x.toInt64 + mulW c (l.toInt64 + r.toInt64)

/-- Zero exactly when `z` fits in `Int32`. -/
@[inline] def spill (z : Int64) : UInt64 := z.toUInt64 ^^^ z.toInt32.toInt64.toUInt64

/-- The sweep from odd-class position `i` of a line `v[vb, vb + n)`. Registers: `s` the scaled
input at `i`, `d` the δ result at `i − 1`, `g` the γ result at `i − 2`, `b` the β result at
`i − 3`; `dst` is the plane cell of position `i − 2`; `acc` collects the bits lost by
narrowing (0: none). -/
def sweep97 {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst i : USize) (s d g b : Int32) (acc : UInt64) (h2 : 2 ≤ i.toNat)
    (hin : i.toNat ≤ n.toNat)
    (hd : ∀ m, i.toNat + m < n.toNat + 2 → dst.toNat + m * st.toNat < N) : Cells N × Bool :=
  have d0 := hd 0 (by omega)
  have d1 := hd 1 (by omega)
  have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
  if hi : i < n then
    have hi' : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hi
    have i1 : (i + 1).toNat = i.toNat + 1 := uadd1 (by omega)
    have i2 : (i + 2).toNat = i.toNat + 2 := uadd2 (by omega)
    have d2 := hd 2 (by omega)
    have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
      rw [uadd (by omega), t1]
    if hj : i + 1 < n then
      have hj' : i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      let xs : Int64 := if hk : i + 2 < n then
          scaleW invKW (v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega))
        else s.toInt64
      let s' := xs.toInt32
      let xe := scaleW kW (v.uget (vb + (i + 1)) (by rw [uadd (by omega), i1]; omega))
      let xd := liftW mDeltaW s s' xe.toInt32
      let d' := xd.toInt32
      let xg := liftW mGammaW d d' s
      let g' := xg.toInt32
      let xb := liftW mBetaW g g' d
      let b' := xb.toInt32
      let xa := liftW mAlphaW b b' g
      let P := P.uset dst xa.toInt32 (by omega) hN
      let P := P.uset (dst + st) b' (by omega) hN
      sweep97 hN hT v n vb st hv hst P (dst + st + st) (i + 2) s' d' g' b'
        (acc ||| spill xs ||| spill xe ||| spill xd ||| spill xg ||| spill xb ||| spill xa)
        (by omega) (by omega)
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
    else
      let xg := liftW mGammaW d d s
      let g' := xg.toInt32
      let xb := liftW mBetaW g g' d
      let b' := xb.toInt32
      let xa := liftW mAlphaW b b' g
      let xz := liftW mAlphaW b' b' g'
      let P := P.uset dst xa.toInt32 (by omega) hN
      let P := P.uset (dst + st) b' (by omega) hN
      (P.uset (dst + st + st) xz.toInt32 (by omega) hN,
        (acc ||| spill xg ||| spill xb ||| spill xa ||| spill xz) == 0)
  else
    let xb := liftW mBetaW g g d
    let b' := xb.toInt32
    let xa := liftW mAlphaW b b' g
    let P := P.uset dst xa.toInt32 (by omega) hN
    (P.uset (dst + st) b' (by omega) hN, (acc ||| spill xb ||| spill xa) == 0)
termination_by n.toNat - i.toNat
decreasing_by rw [i2]; omega

/-- Stores positions `m, m + 1, …` of a short line into the plane cells `dst, dst + st, …`. -/
def shortStore {N k : Nat} (hN : N < 1073741824) (w : Vector Int32 k) (st : USize)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (m : Nat)
    (hd : ∀ j, m + j < k → dst.toNat + j * st.toNat < N) : Cells N :=
  if h : m < k then
    have d0 := hd 0 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    shortStore hN w st hst (P.uset dst w[m] (by omega) hN) (dst + st) (m + 1)
      (fun j hj => by have := hd (j + 1) (by omega); rw [Nat.succ_mul] at this; omega)
  else P
termination_by k - m

/-- `1D_SR` of a line of fewer than four positions: `kernel97` itself on a copy. -/
def shortTo {N T : Nat} (hN : N < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : Cells N × Bool :=
  let r := kernel97 n.toNat par.toNat
    (Vector.ofFn fun k : Fin n.toNat => v[vb.toNat + k.val]) ok
  (shortStore hN r.1 st hst P dst 0 (fun j hj => hd j (by omega)), r.2)

/-- `1D_SR` (F.3.6 with F-7) of the line `v[vb, vb + n)`, whose first position has parity
`par`, stored into the plane cells `dst, dst + st, …`. -/
@[inline] def lineTo97 {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : Cells N × Bool :=
  if hn : 3 < n then
    have hn' : 3 < n.toNat := by rw [USize.lt_iff_toNat_lt, u3] at hn; exact hn
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have p1 : (vb + 1).toNat = vb.toNat + 1 := uadd1 (by omega)
    have p2 : (vb + 2).toNat = vb.toNat + 2 := uadd2 (by omega)
    have p3 : (vb + 3).toNat = vb.toNat + 3 := by rw [uadd (by rw [u3]; omega), u3]
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    let acc : UInt64 := if ok then 0 else 1
    let v0 := v.uget vb (by omega)
    let v1 := v.uget (vb + 1) (by omega)
    let v2 := v.uget (vb + 2) (by omega)
    let v3 := v.uget (vb + 3) (by omega)
    if par = 0 then
      let x0 := scaleW kW v0
      let x1 := scaleW invKW v1
      let x2 := scaleW kW v2
      let x3 := scaleW invKW v3
      let s1 := x1.toInt32
      let s3 := x3.toInt32
      let y0 := liftW mDeltaW s1 s1 x0.toInt32
      let y2 := liftW mDeltaW s1 s3 x2.toInt32
      let y1 := liftW mGammaW y0.toInt32 y2.toInt32 s1
      let g1 := y1.toInt32
      let z0 := liftW mBetaW g1 g1 y0.toInt32
      sweep97 hN hT v n vb st hv hst (P.uset dst z0.toInt32 (by omega) hN) (dst + st) 3
        s3 y2.toInt32 g1 z0.toInt32
        (acc ||| spill x0 ||| spill x1 ||| spill x2 ||| spill x3 ||| spill y0 ||| spill y2 |||
          spill y1 ||| spill z0) (by rw [u3]; omega) (by rw [u3]; omega)
        (fun m hm => by
          have := hd (m + 1) (by rw [u3] at hm; omega); rw [Nat.succ_mul] at this; omega)
    else
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        have := hd 2 (by omega)
        rw [uadd (by omega), t1]
      let x0 := scaleW invKW v0
      let x1 := scaleW kW v1
      let x2 := scaleW invKW v2
      let x3 := scaleW kW v3
      let s0 := x0.toInt32
      let s2 := x2.toInt32
      let x4 : Int64 := if hk : 4 < n then
          scaleW invKW (v.uget (vb + 4) (by
            rw [USize.lt_iff_toNat_lt, u4] at hk; rw [uadd (by rw [u4]; omega), u4]; omega))
        else s2.toInt64
      let s4 := x4.toInt32
      let y1 := liftW mDeltaW s0 s2 x1.toInt32
      let y3 := liftW mDeltaW s2 s4 x3.toInt32
      let y0 := liftW mGammaW y1.toInt32 y1.toInt32 s0
      let y2 := liftW mGammaW y1.toInt32 y3.toInt32 s2
      let g0 := y0.toInt32
      let g2 := y2.toInt32
      let z1 := liftW mBetaW g0 g2 y1.toInt32
      let b1 := z1.toInt32
      let z0 := liftW mAlphaW b1 b1 g0
      let P := P.uset dst z0.toInt32 (by omega) hN
      let P := P.uset (dst + st) b1 (by omega) hN
      sweep97 hN hT v n vb st hv hst P (dst + st + st) 4 s4 y3.toInt32 g2 b1
        (acc ||| spill x0 ||| spill x1 ||| spill x2 ||| spill x3 ||| spill x4 ||| spill y1 |||
          spill y3 ||| spill y0 ||| spill y2 ||| spill z1 ||| spill z0)
        (by rw [u4]; omega) (by rw [u4]; omega)
        (fun m hm => by
          have := hd (m + 2) (by rw [u4] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
  else shortTo hN v n par vb st hv hst P dst ok hd

/-- `HOR_SR` (F.3.4) on `cnt` rows, the first starting at cell `base`. -/
def rowsWord {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw : USize)
    (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N) :
    Cells N × Vector Int32 T × Bool :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have b0 := hb 0 hc
    have b1 : (base + pw).toNat = base.toNat + pw.toNat := uadd (by omega)
    let v := loadRowWord hN hT n par sn A hn P base (by omega) v
    let s := lineTo97 hN hT v n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) P base ok
      (fun m hm => by rw [A.len] at hm; rw [u1]; omega)
    rowsWord hN hT n par sn pw A hn hW hpw s.1 v s.2 (base + pw) (cnt - 1)
      (fun y hy => by have := hb (y + 1) (by omega); rw [Nat.succ_mul] at this; omega)
  else (P, v, ok)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- Lifts `cnt` column lines of length `H`, the first at line position `vb`, and stores each
into its plane column (`dst, dst + 1, …`). -/
def colLinesTo {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (H par pw : USize) (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool)
    (vb dst cnt : USize) (hv : vb.toNat + cnt.toNat * H.toNat ≤ T)
    (hd : ∀ m, m < H.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) : Cells N × Bool :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have hv' : vb.toNat + (cnt.toNat - 1) * H.toNat + H.toNat ≤ T := by
      have : cnt.toNat * H.toNat = (cnt.toNat - 1) * H.toNat + H.toNat := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    let s := lineTo97 hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    if h1 : 1 < cnt then
      have h1' : 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      have v1 : (vb + H).toNat = vb.toNat + H.toNat := uadd (by omega)
      if hH : 0 < H then
        have hH' : 0 < H.toNat := by rw [USize.lt_iff_toNat_lt, u0] at hH; exact hH
        have e1 : (dst + 1).toNat = dst.toNat + 1 := uadd1 (by have := hd 0 hH'; omega)
        colLinesTo hN hT v H par pw hpw s.1 s.2 (vb + H) (dst + 1) (cnt - 1)
          (by rw [v1, hc1]; omega) (fun m hm => by have := hd m hm; omega)
      else s
    else s
  else (P, ok)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- `batchWord` is `min batch (W − x)`. -/
private theorem batchWord_eq {W x : USize} (hW : W.toNat < 1073741824) (hx : x < W) :
    (batchWord W x).toNat = min batch (W.toNat - x.toNat) := by
  have hx' := USize.lt_iff_toNat_lt.mp hx
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_32 (by decide)
  have e : (x + 8).toNat = x.toNat + 8 := by rw [uadd (by omega), h8]
  unfold batchWord batch
  split
  · rename_i h; rw [USize.le_iff_toNat_le, e] at h; omega
  · rename_i h; rw [USize.le_iff_toNat_le, e] at h
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega)]; omega

/-- `VER_SR` (F.3.5) on columns `x, …, W − 1`, in batches of up to `batch` columns. -/
def colsWord {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw W : USize)
    (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824) (hH : (a1 - a0) * pw.toNat ≤ N)
    (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T) (P : Cells N) (v : Vector Int32 T)
    (ok : Bool) (x : USize) : Cells N × Vector Int32 T × Bool :=
  if hx : x < W then
    have hx' := USize.lt_iff_toNat_lt.mp hx
    let bw := batchWord W x
    have hb : bw.toNat = min batch (W.toNat - x.toNat) := batchWord_eq (by omega) hx
    have hle : x.toNat + bw.toNat ≤ W.toNat := by
      have := Nat.min_le_right batch (W.toNat - x.toNat); omega
    have hbw : bw.toNat * (a1 - a0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by rw [hb]; exact Nat.min_le_left _ _)) hbT
    have e1 : (x + bw).toNat = x.toNat + bw.toNat := uadd (by omega)
    have pos : 0 < bw.toNat := by rw [hb]; simp only [batch]; omega
    let v := loadColsWord hN hT n par sn pw A hpw hH P x bw (by omega) hbw
      (by simp only [batch] at hbT; omega) v
    let s := colLinesTo hN hT v n par pw hpw P ok 0 x bw
      (by rw [u0, A.len]; omega)
      (fun m hm => by
        rw [A.len] at hm
        have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
        rw [Nat.succ_mul] at this; omega)
    colsWord hN hT n par sn pw W A hpw hH hW hbT s.1 v s.2 (x + bw)
  else (P, v, ok)
termination_by W.toNat - x.toNat
decreasing_by rw [e1]; omega

private theorem ofNat_small {n : Nat} (h : n < 4294967296) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

/-- The axis words of `[a0, a1)`. -/
private theorem axis_of (a0 a1 : Nat) (h : a1 - a0 < 1073741824) :
    Axis a0 a1 (USize.ofNat (a1 - a0)) (USize.ofNat (a0 % 2))
      (USize.ofNat ((a1 + 1) / 2 - (a0 + 1) / 2)) :=
  ⟨ofNat_small (by omega), ofNat_small (by omega), ofNat_small (by omega)⟩

/-- One level: `HOR_SR` then `VER_SR` on the rectangle `r`. -/
def levelWord {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (r : Rect) (pw : Nat)
    (hW : r.x1 - r.x0 ≤ pw) (hH : (r.y1 - r.y0) * pw ≤ N) (hpw : pw < 1073741824)
    (hT1 : batch * (r.y1 - r.y0) ≤ T) (hT2 : r.x1 - r.x0 ≤ T) (P : Cells N)
    (v : Vector Int32 T) (ok : Bool) : Cells N × Vector Int32 T × Bool :=
  have hy : r.y1 - r.y0 < 1073741824 := by simp only [batch] at hT1; omega
  have epw : (USize.ofNat pw).toNat = pw := ofNat_small (by omega)
  have ew : (USize.ofNat (r.x1 - r.x0)).toNat = r.x1 - r.x0 := ofNat_small (by omega)
  have eh : (USize.ofNat (r.y1 - r.y0)).toNat = r.y1 - r.y0 := ofNat_small (by omega)
  let s := rowsWord hN hT _ _ _ (USize.ofNat pw) (axis_of r.x0 r.x1 (by omega)) hT2
    (by omega) (by omega) P v ok 0 (USize.ofNat (r.y1 - r.y0)) (fun y hy => by
      have := Nat.mul_le_mul_right pw (show y + 1 ≤ r.y1 - r.y0 by omega)
      rw [Nat.succ_mul] at this; rw [u0, epw]; omega)
  colsWord hN hT _ _ _ (USize.ofNat pw) (USize.ofNat (r.x1 - r.x0)) (axis_of r.y0 r.y1 hy)
    (by omega) (by rw [epw]; exact hH) (by omega) hT1 s.1 s.2.1 s.2.2 0

/-- Runs levels `k, k − 1, …, 1` (compiled form of `levelLines`). -/
def levelsWord {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (tc : Rect) (pw : Nat)
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : (tc.y1 - tc.y0) * pw ≤ N) (hpos : pw < 1073741824)
    (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    Nat → Cells N → Vector Int32 T → Bool → Cells N × Bool
  | 0, P, _, ok => (P, ok)
  | k + 1, P, v, ok =>
    have hr := halfN_le tc k
    let s := levelWord hN hT (halfN tc k) pw (Nat.le_trans hr.1 hpw)
      (Nat.le_trans (Nat.mul_le_mul_right _ hr.2) hph) hpos
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT1) (Nat.le_trans hr.1 hT2) P v ok
    levelsWord hN hT tc pw hpw hph hpos hT1 hT2 k s.1 s.2.1 s.2.2

/-- `idwt97Fast` with the one-sweep word-indexed loops; planes of `2^30` or more cells (or a
line buffer that long) run `idwt97Fast` itself. Equal to `idwt97Fast` (`idwt97Fast_eq_word`).
Its one scratch allocation is a line buffer of `max width (batch · height)` boxed scalars,
8 bytes each, as in `DWT53.idwt53Word`. -/
def idwt97Word (p : Plane) (tc : Rect) (nl : Nat) : Option Plane :=
  if hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    if hz : p.width = 0 ∨ p.height = 0 then some p
    else
      let N := p.width * p.height
      let T := max p.width (batch * p.height)
      if hg : N < 1073741824 ∧ T < 1073741824 then
        let s := levelsWord hg.1 hg.2 tc p.width (by omega)
          (by rw [← hw.2, Nat.mul_comm]; exact Nat.le_refl _)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg.2)
          (by rw [← hw.2]; exact Nat.le_max_right _ _)
          (by rw [← hw.1]; exact Nat.le_max_left _ _)
          nl ⟨p.data, p.size_eq⟩ (Vector.replicate T 0) true
        if s.2 then some { width := p.width, height := p.height, data := s.1.1, size_eq := s.1.2 }
        else none
      else idwt97Fast p tc nl
  else none

/-! ## `idwt97Word = idwt97Fast`

As in `DWT53`: both sides of a pass get one closed form (`RowCF`, `ColCF`: every cell after the
pass as a function of the cells before it, and when the flag survives), in terms of what
`kernel97` leaves of a line (`outV`, `outOk`). For four positions or more, `kernel97` is
unfolded into the line after each of its five passes (`Stages`), which is what the registers
of `sweep97` hold. -/

section WordProof

open JPEG2000.DWT53 (srcIdx srcIdx_lt fits lineSet)
/-- `dwt53% x` is the private declaration `x` of `JPEG2000.DWT53`: the facts about its plane
reads, writes and loads, which this module reuses together with the loads themselves. -/
local macro:max "dwt53% " x:ident : term =>
  return Lean.mkIdent (.num `_private.JPEG2000.DWT53 0 ++ `JPEG2000.DWT53 ++ x.getId.eraseMacroScopes)

/-- Cell `i` of a buffer (0 out of range). -/
local macro:max "rdb" : term => `(dwt53% rdb)
/-- Cell `i` of a packed array (0 out of range). -/
local macro:max "rdc" : term => `(dwt53% rdc)
/-- Position `i` of a line (0 out of range). -/
local macro:max "rdl" : term => `(dwt53% rdl)

private theorem rdl_def {n : Nat} (v : Vector Int32 n) (i : Nat) :
    rdl v i = if h : i < n then v[i] else 0 := rfl

private theorem ift {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem iff' {α : Type} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

private theorem idx_inj' {x x' y y' w : Nat} (hx : x < w) (hx' : x' < w)
    (h : y * w + x = y' * w + x') : y = y' ∧ x = x' := dwt53% idx_inj' hx hx' h

private theorem rdb_get {N : Nat} (b : Buf N) (i : Nat) (h : i < N) : b.get i h = rdb b i :=
  dwt53% rdb_get b i h

private theorem rdb_set {N : Nat} (b : Buf N) (i : Nat) (v : Int32) (h : i < N) (j : Nat) :
    rdb (b.set i v h) j = if i = j then v else rdb b j := dwt53% rdb_set b i v h j

private theorem rdc_set {N : Nat} (d : Cells N) (i : USize) (v : Int32) (h : i.toNat < N)
    (hN : N < 1073741824) (j : Nat) :
    rdc (d.uset i v h hN) j = if i.toNat = j then v else rdc d j := dwt53% rdc_set d i v h hN j

private theorem line_get {T : Nat} (v : Vector Int32 T) (i : USize) (h : i.toNat < T) :
    v.uget i h = rdl v i.toNat := dwt53% line_get v i h

private theorem vget {n : Nat} (v : Vector Int32 n) (i : Nat) (h : i < n) : v[i] = rdl v i := by
  simp only [rdl_def, h, ↓reduceDIte]

private theorem vset {n : Nat} (v : Vector Int32 n) (i : Nat) (x : Int32) (h : i < n) (j : Nat) :
    rdl (v.set i x h) j = if i = j then x else rdl v j := by
  simp only [rdl_def]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte, Vector.getElem_set]
  · have : i ≠ j := by omega
    simp only [hj, this, ↓reduceDIte, ↓reduceIte]

/-! ### What `kernel97` leaves of a line -/

/-- The first `n` values of `g` as a line. -/
private def lineOf (n : Nat) (g : Nat → Int32) : Vector Int32 n := Vector.ofFn fun k => g k.val

private theorem lineOf_get {n : Nat} {g : Nat → Int32} (k : Nat) (h : k < n) :
    rdl (lineOf n g) k = g k := by
  rw [← vget _ _ h]; simp only [lineOf, Vector.getElem_ofFn]

private theorem lineOf_eq {n : Nat} {g : Nat → Int32} (v : Vector Int32 n)
    (h : ∀ k, k < n → rdl v k = g k) : v = lineOf n g := by
  apply Vector.ext
  intro k hk
  rw [vget, vget, h k hk, lineOf_get k hk]

private theorem lineOf_congr {n : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k) :
    lineOf n g = lineOf n g' :=
  lineOf_eq _ fun k hk => by rw [lineOf_get k hk, h k hk]

/-- What `1D_SR` leaves at position `k` of a line `g` of length `n` and start parity `par`. -/
private def outV (n par : Nat) (g : Nat → Int32) (k : Nat) : Int32 :=
  rdl (kernel97 n par (lineOf n g) true).1 k

/-- Every narrowing of the line fits. -/
private def outOk (n par : Nat) (g : Nat → Int32) : Prop :=
  (kernel97 n par (lineOf n g) true).2 = true

private theorem outV_congr {n par : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k)
    (k : Nat) (_ : k < n) : outV n par g k = outV n par g' k := by
  unfold outV; rw [lineOf_congr h]

private theorem outOk_congr {n par : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k) :
    outOk n par g ↔ outOk n par g' := by
  unfold outOk; rw [lineOf_congr h]

private theorem outOk_small {n par : Nat} {g : Nat → Int32} (h : n < 2) : outOk n par g := by
  unfold outOk kernel97
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ 2 ≤ n by omega))]
  split
  · split <;> rfl
  · rfl

/-- One lifting value on the line `L`. -/
private def lw (c : UInt64) (n : Nat) (L : Nat → Int32) (k : Nat) : Int64 :=
  liftW c (L (lnb k)) (L (rnb n k)) (L k)

/-- The line after a lifting pass on the class `q`. -/
private def la (c : UInt64) (n q : Nat) (L : Nat → Int32) (k : Nat) : Int32 :=
  if k % 2 = q % 2 then (lw c n L k).toInt32 else L k

/-- One scaled value. -/
private def sw (par : Nat) (g : Nat → Int32) (k : Nat) : Int64 :=
  scaleW (if k % 2 = par % 2 then kW else invKW) (g k)

private theorem fits_def (z : Int64) : (z.toInt32.toInt64 == z) = fits z := rfl

private theorem lnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : lnb k < n := by
  unfold lnb; split <;> omega

private theorem rnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : rnb n k < n := by
  unfold rnb; split <;> omega

/-- The scaling pass in closed form. -/
private theorem scaleLine_cells (qe qo : Int64) (he : qe = kW.toInt64) (ho : qo = invKW.toInt64)
    (par n : Nat) (g : Nat → Int32) (v : Vector Int32 n) (i : Nat) (ok : Bool)
    (H : ∀ k, k < n → rdl v k = if k < i then (sw par g k).toInt32 else g k) :
    (∀ k, k < n → rdl (scaleLine qe qo par n v i ok).1 k = (sw par g k).toInt32) ∧
    ((scaleLine qe qo par n v i ok).2 = true ↔
      ok = true ∧ ∀ k, i ≤ k → k < n → fits (sw par g k) = true) := by
  rw [scaleLine]
  split
  · rename_i hi
    have hc := H i hi
    rw [iff' (by omega)] at hc
    have e : rnd64 ((if (par + i) % 2 = 0 then qe else qo) * v[i].toInt64) = sw par g i := by
      rw [vget, hc]
      unfold sw
      by_cases hp : i % 2 = par % 2
      · rw [ift hp, ift (by omega), he]; rfl
      · rw [iff' hp, iff' (by omega), ho]; rfl
    dsimp only
    rw [e, fits_def]
    obtain ⟨r1, r2⟩ := scaleLine_cells qe qo he ho par n g (v.set i (sw par g i).toInt32 hi) (i + 1)
      (ok && fits (sw par g i)) (by
        intro k hk
        rw [vset]
        by_cases hki : i = k
        · subst hki; rw [ift rfl, ift (by omega)]
        · rw [iff' hki, H k hk]
          by_cases h1 : k < i
          · rw [ift h1, ift (by omega)]
          · rw [iff' h1, iff' (by omega)])
    refine ⟨r1, r2.trans ?_⟩
    rw [Bool.and_eq_true, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ k h1 h2 => ?_, fun h => ⟨h i (Nat.le_refl _) hi,
      fun k h1 h2 => h k (by omega) h2⟩⟩
    by_cases hki : k = i
    · rw [hki]; exact a
    · exact b k (by omega) h2
  · exact ⟨fun k hk => by rw [H k hk, ift (by omega)],
      ⟨fun h => ⟨h, fun k h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩⟩
termination_by n - i

/-- A lifting pass in closed form. `L` is the line before the pass. -/
private theorem liftLine_cells (cq : Int64) (c : UInt64) (hc : cq = c.toInt64) (n : Nat)
    (hn : 2 ≤ n) (L : Nat → Int32) (v : Vector Int32 n) (i : Nat) (ok : Bool)
    (H : ∀ k, k < n → rdl v k = if k % 2 = i % 2 ∧ k < i then (lw c n L k).toInt32 else L k) :
    (∀ k, k < n → rdl (liftLine cq n hn v i ok).1 k = la c n i L k) ∧
    ((liftLine cq n hn v i ok).2 = true ↔
      ok = true ∧ ∀ k, i ≤ k → k < n → k % 2 = i % 2 → fits (lw c n L k) = true) := by
  rw [liftLine]
  split
  · rename_i hi
    have hl := H (lnb i) (lnb_lt hn hi)
    have hr := H (rnb n i) (rnb_lt hn hi)
    have hx := H i hi
    rw [iff' (by unfold lnb; split <;> omega)] at hl
    rw [iff' (by unfold rnb; split <;> omega)] at hr
    rw [iff' (by omega)] at hx
    have e : v[i].toInt64 + rnd64 (cq * ((v[lnb i]'(lnb_lt hn hi)).toInt64 +
        (v[rnb n i]'(rnb_lt hn hi)).toInt64)) = lw c n L i := by
      rw [vget, vget, vget, hl, hr, hx, hc]; rfl
    dsimp only
    rw [e, fits_def]
    obtain ⟨r1, r2⟩ := liftLine_cells cq c hc n hn L (v.set i (lw c n L i).toInt32 hi) (i + 2)
      (ok && fits (lw c n L i)) (by
        intro k hk
        rw [vset]
        by_cases hki : i = k
        · subst hki; rw [ift rfl, ift (by omega)]
        · rw [iff' hki, H k hk]
          by_cases h1 : k % 2 = i % 2 ∧ k < i
          · rw [ift h1, ift (by omega)]
          · rw [iff' h1, iff' (by omega)])
    refine ⟨fun k hk => by rw [r1 k hk]; unfold la; rw [Nat.add_mod_right], r2.trans ?_⟩
    rw [Bool.and_eq_true, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ k h1 h2 h3 => ?_, fun h =>
      ⟨h i (Nat.le_refl _) hi rfl, fun k h1 h2 h3 => h k (by omega) h2 (by omega)⟩⟩
    by_cases hki : k = i
    · rw [hki]; exact a
    · exact b k (by omega) h2 (by omega)
  · refine ⟨fun k hk => ?_,
      ⟨fun h => ⟨h, fun k h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩⟩
    rw [H k hk]; unfold la
    by_cases hp : k % 2 = i % 2
    · rw [ift ⟨hp, by omega⟩, ift hp]
    · rw [iff' (fun h => hp h.1), iff' hp]
termination_by n - i

/-- `L0 … L3` are the line `g` after the scaling, δ, γ and β passes. -/
private structure Stages (n par : Nat) (g L0 L1 L2 L3 : Nat → Int32) : Prop where
  s0 : ∀ k, k < n → L0 k = (sw par g k).toInt32
  s1 : ∀ k, k < n → L1 k = la mDeltaW n par L0 k
  s2 : ∀ k, k < n → L2 k = la mGammaW n (par + 1) L1 k
  s3 : ∀ k, k < n → L3 k = la mBetaW n par L2 k

/-- The narrowings `sweep97` still has to check at position `i`: `A` scaling, `B` δ, `C` γ,
`D` β, `E` α. -/
private def Rest (n par i : Nat) (A B C D E : Nat → Prop) : Prop :=
  ∀ k, k < n → (i < k → A k) ∧
    (k % 2 = par % 2 → (i < k → B k) ∧ (i ≤ k + 1 → D k)) ∧
    (k % 2 ≠ par % 2 → (i ≤ k → C k) ∧ (i ≤ k + 2 → E k))

/-- The kernel in closed form for lines of length ≥ 2. -/
private theorem kernel97_stages (n par : Nat) (hn : 2 ≤ n) (v : Vector Int32 n) (g : Nat → Int32)
    (hg : ∀ k, k < n → rdl v k = g k) (ok : Bool) : ∃ L0 L1 L2 L3, Stages n par g L0 L1 L2 L3 ∧
    (∀ k, k < n → rdl (kernel97 n par v ok).1 k = la mAlphaW n (par + 1) L3 k) ∧
    ((kernel97 n par v ok).2 = true ↔ ok = true ∧ ∀ k, k < n → fits (sw par g k) = true ∧
      (k % 2 = par % 2 → fits (lw mDeltaW n L0 k) = true ∧ fits (lw mBetaW n L2 k) = true) ∧
      (k % 2 ≠ par % 2 → fits (lw mGammaW n L1 k) = true ∧ fits (lw mAlphaW n L3 k) = true)) := by
  simp only [kernel97, hn, ↓reduceDIte]
  have lam : ∀ (c : UInt64) (q : Nat) (L : Nat → Int32) (k : Nat), la c n (q % 2) L k = la c n q L k := by
    intro c q L k; unfold la; rw [Nat.mod_mod]
  obtain ⟨a0, b0⟩ := scaleLine_cells kQ64 invKQ64 rfl rfl par n g v 0 ok
    (fun k hk => by rw [hg k hk, iff' (by omega)])
  generalize scaleLine kQ64 invKQ64 par n v 0 ok = t0 at a0 b0 ⊢
  obtain ⟨a1, b1⟩ := liftLine_cells mDeltaQ64 mDeltaW rfl n hn (rdl t0.1) t0.1 (par % 2) t0.2
    (fun k hk => by rw [iff' (by omega)])
  generalize liftLine mDeltaQ64 n hn t0.1 (par % 2) t0.2 = t1 at a1 b1 ⊢
  obtain ⟨a2, b2⟩ := liftLine_cells mGammaQ64 mGammaW rfl n hn (rdl t1.1) t1.1 ((par + 1) % 2) t1.2
    (fun k hk => by rw [iff' (by omega)])
  generalize liftLine mGammaQ64 n hn t1.1 ((par + 1) % 2) t1.2 = t2 at a2 b2 ⊢
  obtain ⟨a3, b3⟩ := liftLine_cells mBetaQ64 mBetaW rfl n hn (rdl t2.1) t2.1 (par % 2) t2.2
    (fun k hk => by rw [iff' (by omega)])
  generalize liftLine mBetaQ64 n hn t2.1 (par % 2) t2.2 = t3 at a3 b3 ⊢
  obtain ⟨a4, b4⟩ := liftLine_cells mAlphaQ64 mAlphaW rfl n hn (rdl t3.1) t3.1 ((par + 1) % 2) t3.2
    (fun k hk => by rw [iff' (by omega)])
  refine ⟨rdl t0.1, rdl t1.1, rdl t2.1, rdl t3.1, ⟨a0, fun k hk => by rw [a1 k hk, lam],
    fun k hk => by rw [a2 k hk, lam], fun k hk => by rw [a3 k hk, lam]⟩,
    fun k hk => by rw [a4 k hk, lam], ?_⟩
  rw [b4, b3, b2, b1, b0]
  constructor
  · rintro ⟨⟨⟨⟨⟨h, f0⟩, f1⟩, f2⟩, f3⟩, f4⟩
    exact ⟨h, fun k hk => ⟨f0 k (Nat.zero_le _) hk,
      fun hp => ⟨f1 k (by omega) hk (by omega), f3 k (by omega) hk (by omega)⟩,
      fun hp => ⟨f2 k (by omega) hk (by omega), f4 k (by omega) hk (by omega)⟩⟩⟩
  · rintro ⟨h, f⟩
    exact ⟨⟨⟨⟨⟨h, fun k _ hk => (f k hk).1⟩, fun k _ hk hp => ((f k hk).2.1 (by omega)).1⟩,
      fun k _ hk hp => ((f k hk).2.2 (by omega)).1⟩, fun k _ hk hp => ((f k hk).2.1 (by omega)).2⟩,
      fun k _ hk hp => ((f k hk).2.2 (by omega)).2⟩

/-- The incoming flag is only conjoined. -/
private theorem kernel97_flag (n par : Nat) (v : Vector Int32 n) (ok : Bool) :
    (∀ k, k < n → rdl (kernel97 n par v ok).1 k = rdl (kernel97 n par v true).1 k) ∧
    ((kernel97 n par v ok).2 = true ↔ ok = true ∧ (kernel97 n par v true).2 = true) := by
  by_cases hn : 2 ≤ n
  · have pure : ∀ o : Bool, kernel97 n par v o =
        ((kernel97 n par v true).1, o && (kernel97 n par v true).2) := by
      have hl : ∀ (cq : Int64) (w : Vector Int32 n) (i : Nat) (o : Bool), liftLine cq n hn w i o =
          ((liftLine cq n hn w i true).1, o && (liftLine cq n hn w i true).2) := by
        intro cq w i
        induction h : n - i using Nat.strongRecOn generalizing w i with
        | _ m ih =>
          intro o
          rw [liftLine]
          conv => rhs; rw [liftLine]
          split
          · dsimp only
            rw [ih _ (by omega) _ _ rfl]
            conv => rhs; rw [ih _ (by omega) _ _ rfl]
            simp only [Bool.true_and, Bool.and_assoc]
          · simp only [Bool.and_true]
      have hs : ∀ (w : Vector Int32 n) (i : Nat) (o : Bool), scaleLine kQ64 invKQ64 par n w i o =
          ((scaleLine kQ64 invKQ64 par n w i true).1, o && (scaleLine kQ64 invKQ64 par n w i true).2) := by
        intro w i
        induction h : n - i using Nat.strongRecOn generalizing w i with
        | _ m ih =>
          intro o
          rw [scaleLine]
          conv => rhs; rw [scaleLine]
          split
          · dsimp only
            rw [ih _ (by omega) _ _ rfl]
            conv => rhs; rw [ih _ (by omega) _ _ rfl]
            simp only [Bool.true_and, Bool.and_assoc]
          · simp only [Bool.and_true]
      intro o
      simp only [kernel97, hn, ↓reduceDIte]
      rw [hs v 0 o]
      generalize scaleLine kQ64 invKQ64 par n v 0 true = t0
      dsimp only
      rw [hl mDeltaQ64 t0.1 _ (o && t0.2), hl mDeltaQ64 t0.1 _ t0.2]
      generalize liftLine mDeltaQ64 n hn t0.1 (par % 2) true = t1
      dsimp only
      rw [hl mGammaQ64 t1.1 _ (o && t0.2 && t1.2), hl mGammaQ64 t1.1 _ (t0.2 && t1.2)]
      generalize liftLine mGammaQ64 n hn t1.1 ((par + 1) % 2) true = t2
      dsimp only
      rw [hl mBetaQ64 t2.1 _ (o && t0.2 && t1.2 && t2.2), hl mBetaQ64 t2.1 _ (t0.2 && t1.2 && t2.2)]
      generalize liftLine mBetaQ64 n hn t2.1 (par % 2) true = t3
      dsimp only
      rw [hl mAlphaQ64 t3.1 _ (o && t0.2 && t1.2 && t2.2 && t3.2),
        hl mAlphaQ64 t3.1 _ (t0.2 && t1.2 && t2.2 && t3.2)]
      simp only [Bool.and_assoc]
    rw [pure ok, Bool.and_eq_true]
    exact ⟨fun _ _ => rfl, Iff.rfl⟩
  · simp only [kernel97, hn, ↓reduceDIte]
    split
    · split <;> exact ⟨fun _ _ => rfl, by simp only [and_true]⟩
    · exact ⟨fun _ _ => rfl, by simp only [and_true]⟩

/-! ### The sweep in closed form -/

private theorem or_zero {a b : UInt64} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_or]
  exact Nat.or_eq_zero_iff

private theorem spill_zero (z : Int64) : spill z = 0 ↔ fits z = true := by
  unfold spill fits
  rw [beq_iff_eq, UInt64.xor_eq_zero_iff]
  exact ⟨fun h => (show z = _ from congrArg UInt64.toInt64 h).symm, fun h => congrArg _ h.symm⟩

private theorem spill_cast (x : Int32) : spill x.toInt64 = 0 := by
  rw [spill_zero]; unfold fits; rw [Int32.toInt32_toInt64]; exact beq_self_eq_true _

private theorem lnb_pos {i : Nat} (h : 1 ≤ i) : lnb i = i - 1 := by
  unfold lnb; rw [iff' (by omega)]

private theorem rnb_in {n i : Nat} (h : i + 1 < n) : rnb n i = i + 1 := by
  unfold rnb; rw [ift h]

private theorem rnb_end {n i : Nat} (h : i + 1 = n) : rnb n i = i - 1 := by
  unfold rnb; rw [iff' (by omega)]

private theorem la_in {c : UInt64} {n q k : Nat} {L : Nat → Int32} (h : k % 2 = q % 2) :
    la c n q L k = (lw c n L k).toInt32 := ift h

private theorem la_out {c : UInt64} {n q k : Nat} {L : Nat → Int32} (h : k % 2 ≠ q % 2) :
    la c n q L k = L k := iff' h

/-- What is left to check at `i` is the six narrowings of one round and what is left at
`i + 2`. -/
private theorem Rest.step {n par i : Nat} {A B C D E : Nat → Prop} (h3 : 3 ≤ i) (hi : i + 1 < n)
    (hp : i % 2 ≠ par % 2) : Rest n par i A B C D E ↔
      (i + 2 < n → A (i + 2)) ∧ A (i + 1) ∧ B (i + 1) ∧ C i ∧ D (i - 1) ∧ E (i - 2) ∧
        Rest n par (i + 2) A B C D E := by
  constructor
  · intro H
    refine ⟨fun h => (H _ h).1 (by omega), (H _ hi).1 (by omega),
      ((H _ hi).2.1 (by omega)).1 (by omega), ((H i (by omega)).2.2 hp).1 (Nat.le_refl _),
      ((H (i - 1) (by omega)).2.1 (by omega)).2 (by omega),
      ((H (i - 2) (by omega)).2.2 (by omega)).2 (by omega), fun k hk => ?_⟩
    obtain ⟨a, b, c⟩ := H k hk
    exact ⟨fun h => a (by omega), fun q => ⟨fun h => (b q).1 (by omega), fun h => (b q).2 (by omega)⟩,
      fun q => ⟨fun h => (c q).1 (by omega), fun h => (c q).2 (by omega)⟩⟩
  · rintro ⟨a2, a1, b1, c0, d0, e0, H⟩ k hk
    obtain ⟨a, b, c⟩ := H k hk
    refine ⟨fun h => ?_, fun q => ⟨fun h => ?_, fun h => ?_⟩, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_cases e1 : k = i + 1
      · subst e1; exact a1
      · by_cases e2 : k = i + 2
        · subst e2; exact a2 hk
        · exact a (by omega)
    · by_cases e1 : k = i + 1
      · subst e1; exact b1
      · exact (b q).1 (by omega)
    · by_cases e1 : k = i - 1
      · subst e1; exact d0
      · exact (b q).2 (by omega)
    · by_cases e1 : k = i
      · subst e1; exact c0
      · exact (c q).1 (by omega)
    · by_cases e1 : k = i - 2
      · subst e1; exact e0
      · exact (c q).2 (by omega)

/-- The last narrowings when the line ends on the odd class. -/
private theorem Rest.last {n par i : Nat} {A B C D E : Nat → Prop} (h3 : 3 ≤ i) (hi : i + 1 = n)
    (hp : i % 2 ≠ par % 2) : Rest n par i A B C D E ↔
      C i ∧ D (i - 1) ∧ E (i - 2) ∧ E i := by
  constructor
  · intro H
    exact ⟨((H i (by omega)).2.2 hp).1 (Nat.le_refl _),
      ((H (i - 1) (by omega)).2.1 (by omega)).2 (by omega),
      ((H (i - 2) (by omega)).2.2 (by omega)).2 (by omega),
      ((H i (by omega)).2.2 hp).2 (by omega)⟩
  · rintro ⟨c0, d0, e0, e2⟩ k hk
    refine ⟨fun h => absurd h (by omega), fun q => ⟨fun h => absurd h (by omega), fun h => ?_⟩,
      fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [show k = i - 1 by omega]; exact d0
    · rw [show k = i by omega]; exact c0
    · by_cases e1 : k = i
      · rw [e1]; exact e2
      · rw [show k = i - 2 by omega]; exact e0

/-- The last narrowings when the line ends on the even class. -/
private theorem Rest.stop {n par i : Nat} {A B C D E : Nat → Prop} (h3 : 3 ≤ i) (hi : i = n)
    (hp : i % 2 ≠ par % 2) : Rest n par i A B C D E ↔ D (i - 1) ∧ E (i - 2) := by
  constructor
  · intro H
    exact ⟨((H (i - 1) (by omega)).2.1 (by omega)).2 (by omega),
      ((H (i - 2) (by omega)).2.2 (by omega)).2 (by omega)⟩
  · rintro ⟨d0, e0⟩ k hk
    refine ⟨fun h => absurd h (by omega), fun q => ⟨fun h => absurd h (by omega), fun h => ?_⟩,
      fun q => ⟨fun h => absurd h (by omega), fun h => ?_⟩⟩
    · rw [show k = i - 1 by omega]; exact d0
    · rw [show k = i - 2 by omega]; exact e0

/-- `Rest` for the narrowings of the line `g` with stages `L0 … L3`. -/
private abbrev RestV (n par i : Nat) (g L0 L1 L2 L3 : Nat → Int32) : Prop :=
  Rest n par i (fun k => fits (sw par g k) = true) (fun k => fits (lw mDeltaW n L0 k) = true)
    (fun k => fits (lw mGammaW n L1 k) = true) (fun k => fits (lw mBetaW n L2 k) = true)
    (fun k => fits (lw mAlphaW n L3 k) = true)

/-- The one-sweep kernel in closed form. -/
private theorem sweep97_cells {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (pos : 0 < st.toNat) (P : Cells N) (dst i : USize)
    (s d g b : Int32) (acc : UInt64) (h2 : 2 ≤ i.toNat) (hin : i.toNat ≤ n.toNat)
    (hd : ∀ m, i.toNat + m < n.toNat + 2 → dst.toNat + m * st.toNat < N) (par : Nat)
    (G L0 L1 L2 L3 : Nat → Int32) (hG : ∀ k, k < n.toNat → rdl v (vb.toNat + k) = G k)
    (S : Stages n.toNat par G L0 L1 L2 L3) (h3 : 3 ≤ i.toNat) (hp : i.toNat % 2 ≠ par % 2)
    (hs : i.toNat < n.toNat → s = L0 i.toNat) (hd1 : d = L1 (i.toNat - 1))
    (hg2 : g = L2 (i.toNat - 2)) (hb3 : b = L3 (i.toNat - 3)) :
    (∀ m, i.toNat + m < n.toNat + 2 →
      rdc (sweep97 hN hT v n vb st hv hst P dst i s d g b acc h2 hin hd).1
        (dst.toNat + m * st.toNat) = la mAlphaW n.toNat (par + 1) L3 (i.toNat - 2 + m)) ∧
    (∀ j, (∀ m, i.toNat + m < n.toNat + 2 → j ≠ dst.toNat + m * st.toNat) →
      rdc (sweep97 hN hT v n vb st hv hst P dst i s d g b acc h2 hin hd).1 j = rdc P j) ∧
    ((sweep97 hN hT v n vb st hv hst P dst i s d g b acc h2 hin hd).2 = true ↔
      acc = 0 ∧ RestV n.toNat par i.toNat G L0 L1 L2 L3) := by
  have d0 := hd 0 (by omega)
  have d1 := hd 1 (by omega)
  have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
  -- the α result at `i − 2`, once the β result at `i − 1` is known
  have ea : liftW mAlphaW b (L3 (i.toNat - 1)) g = lw mAlphaW n.toNat L3 (i.toNat - 2) := by
    unfold lw
    rw [lnb_pos (by omega), rnb_in (by omega), hb3, hg2, S.s3 (i.toNat - 2) (by omega),
      la_out (by omega), show i.toNat - 2 - 1 = i.toNat - 3 by omega,
      show i.toNat - 2 + 1 = i.toNat - 1 by omega]
  have o2 : la mAlphaW n.toNat (par + 1) L3 (i.toNat - 2) =
      (lw mAlphaW n.toNat L3 (i.toNat - 2)).toInt32 := la_in (by omega)
  have o1 : la mAlphaW n.toNat (par + 1) L3 (i.toNat - 1) = L3 (i.toNat - 1) := la_out (by omega)
  have l3 : L3 (i.toNat - 1) = (lw mBetaW n.toNat L2 (i.toNat - 1)).toInt32 := by
    rw [S.s3 _ (by omega), la_in (by omega)]
  have l2 : L2 (i.toNat - 1) = d := by rw [S.s2 _ (by omega), la_out (by omega), hd1]
  rw [sweep97]
  split
  · rename_i hi
    have hi' : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hi
    have i1 : (i + 1).toNat = i.toNat + 1 := uadd1 (by omega)
    have i2 : (i + 2).toNat = i.toNat + 2 := uadd2 (by omega)
    have d2 := hd 2 (by omega)
    have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
      rw [uadd (by omega), t1]
    have hs := hs hi'
    -- the β result at `i − 1`, once the γ result at `i` is known
    have eb : liftW mBetaW g (L2 i.toNat) d = lw mBetaW n.toNat L2 (i.toNat - 1) := by
      unfold lw
      rw [lnb_pos (by omega), rnb_in (by omega), hg2, l2,
        show i.toNat - 1 - 1 = i.toNat - 2 by omega, show i.toNat - 1 + 1 = i.toNat by omega]
    have l2i : L2 i.toNat = (lw mGammaW n.toNat L1 i.toNat).toInt32 := by
      rw [S.s2 _ hi', la_in (by omega)]
    have l1i : L1 i.toNat = s := by rw [S.s1 _ hi', la_out (by omega), hs]
    split
    · rename_i hj
      have hj' : i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      -- the next scaled odd-class input (mirrored at the end)
      obtain ⟨xs, hxs⟩ : ∃ xs, (if hk : i + 2 < n then
          scaleW invKW (v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega))
        else s.toInt64) = xs := ⟨_, rfl⟩
      have hx1 : xs.toInt32 = L0 (rnb n.toNat (i.toNat + 1)) := by
        rw [← hxs]
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          rw [line_get, uadd (by omega), i2, hG _ hk, rnb_in hk, S.s0 _ hk]
          unfold sw; rw [iff' (by omega)]
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          rw [Int32.toInt32_toInt64, rnb_end (by omega), hs]; rfl
      have hx2 : spill xs = 0 ↔
          (i.toNat + 2 < n.toNat → fits (sw par G (i.toNat + 2)) = true) := by
        rw [← hxs]
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          rw [spill_zero, line_get, uadd (by omega), i2, hG _ hk]
          unfold sw; rw [iff' (by omega)]
          exact ⟨fun h _ => h, fun h => h hk⟩
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          exact ⟨fun _ h => absurd h hk, fun _ => spill_cast s⟩
      have he : scaleW kW (v.uget (vb + (i + 1)) (by rw [uadd (by omega), i1]; omega)) =
          sw par G (i.toNat + 1) := by
        rw [line_get, uadd (by omega), i1, hG _ hj']
        unfold sw; rw [ift (by omega)]
      have hdd : liftW mDeltaW s (L0 (rnb n.toNat (i.toNat + 1))) (L0 (i.toNat + 1)) =
          lw mDeltaW n.toNat L0 (i.toNat + 1) := by
        unfold lw; rw [lnb_pos (by omega), hs]; rfl
      have l1j : L1 (i.toNat + 1) = (lw mDeltaW n.toNat L0 (i.toNat + 1)).toInt32 := by
        rw [S.s1 _ hj', la_in (by omega)]
      have hgg : liftW mGammaW d (L1 (i.toNat + 1)) s = lw mGammaW n.toNat L1 i.toNat := by
        unfold lw; rw [lnb_pos (by omega), rnb_in hj', hd1, l1i]
      dsimp only
      simp only [hxs, hx1, he, ← S.s0 _ hj', hdd, ← l1j, hgg, ← l2i, eb, ← l3, ea]
      obtain ⟨r1, r2, r3⟩ := sweep97_cells hN hT v n vb st hv hst pos
        ((P.uset dst (lw mAlphaW n.toNat L3 (i.toNat - 2)).toInt32 (by omega) hN).uset (dst + st)
          (L3 (i.toNat - 1)) (by omega) hN) (dst + st + st) (i + 2)
        (L0 (rnb n.toNat (i.toNat + 1))) (L1 (i.toNat + 1)) (L2 i.toNat) (L3 (i.toNat - 1))
        (acc ||| spill xs ||| spill (sw par G (i.toNat + 1)) |||
          spill (lw mDeltaW n.toNat L0 (i.toNat + 1)) ||| spill (lw mGammaW n.toNat L1 i.toNat) |||
          spill (lw mBetaW n.toNat L2 (i.toNat - 1)) ||| spill (lw mAlphaW n.toNat L3 (i.toNat - 2)))
        (by omega) (by omega)
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
        par G L0 L1 L2 L3 hG S (by omega) (by omega)
        (fun hk => by rw [i2] at hk ⊢; rw [rnb_in hk])
        (by rw [show (i + 2).toNat - 1 = i.toNat + 1 by omega])
        (by rw [show (i + 2).toNat - 2 = i.toNat by omega])
        (by rw [show (i + 2).toNat - 3 = i.toNat - 1 by omega])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · match m, hm with
        | 0, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, iff' (by omega), rdc_set, ift (by omega),
            show i.toNat - 2 + 0 = i.toNat - 2 from rfl, o2]
        | 1, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, ift (by omega),
            show i.toNat - 2 + 1 = i.toNat - 1 by omega, o1]
        | m + 2, hm =>
          refine (congrArg (rdc _) ?_).trans ((r1 m (by omega)).trans
            (congrArg (la mAlphaW n.toNat (par + 1) L3) ?_))
          · rw [t2, Nat.succ_mul, Nat.succ_mul]; omega
          · omega
      · have j0 := hj 0 (by omega)
        have j1 := hj 1 (by omega)
        rw [r2 j (fun m hm => by
          have := hj (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
      · rw [r3, i2]
        unfold RestV
        rw [Rest.step (i := i.toNat) h3 hj' hp]
        simp only [or_zero, hx2, spill_zero, and_assoc]
    · rename_i hj
      have hj' : i.toNat + 1 = n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; omega
      have hgg : liftW mGammaW d d s = lw mGammaW n.toNat L1 i.toNat := by
        unfold lw; rw [lnb_pos (by omega), rnb_end hj', hd1, l1i]
      have hzz : liftW mAlphaW (L3 (i.toNat - 1)) (L3 (i.toNat - 1)) (L2 i.toNat) =
          lw mAlphaW n.toNat L3 i.toNat := by
        unfold lw
        rw [lnb_pos (by omega), rnb_end hj', S.s3 i.toNat hi', la_out (by omega)]
      have o0 : la mAlphaW n.toNat (par + 1) L3 i.toNat = (lw mAlphaW n.toNat L3 i.toNat).toInt32 :=
        la_in (by omega)
      dsimp only
      simp only [hgg, ← l2i, eb, ← l3, ea, hzz]
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · match m, hm with
        | 0, _ =>
          rw [rdc_set, iff' (by omega), rdc_set, iff' (by omega), rdc_set, ift (by omega),
            show i.toNat - 2 + 0 = i.toNat - 2 from rfl, o2]
        | 1, _ =>
          rw [rdc_set, iff' (by omega), rdc_set, ift (by omega),
            show i.toNat - 2 + 1 = i.toNat - 1 by omega, o1]
        | 2, _ =>
          rw [rdc_set, ift (by omega), show i.toNat - 2 + 2 = i.toNat by omega, o0]
        | m + 3, hm => exact absurd hm (by omega)
      · have j0 := hj 0 (by omega)
        have j1 := hj 1 (by omega)
        have j2 := hj 2 (by omega)
        rw [rdc_set, iff' (by omega), rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
      · unfold RestV
        rw [Rest.last (i := i.toNat) h3 hj' hp, beq_iff_eq]
        simp only [or_zero, spill_zero, and_assoc]
  · rename_i hi
    have hi' : i.toNat = n.toNat := by rw [USize.lt_iff_toNat_lt] at hi; omega
    have eb : liftW mBetaW g g d = lw mBetaW n.toNat L2 (i.toNat - 1) := by
      unfold lw
      rw [lnb_pos (by omega), rnb_end (by omega), hg2, l2,
        show i.toNat - 1 - 1 = i.toNat - 2 by omega]
    dsimp only
    simp only [eb, ← l3, ea]
    refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
    · match m, hm with
      | 0, _ =>
        rw [rdc_set, iff' (by omega), rdc_set, ift (by omega),
          show i.toNat - 2 + 0 = i.toNat - 2 from rfl, o2]
      | 1, _ =>
        rw [rdc_set, ift (by omega), show i.toNat - 2 + 1 = i.toNat - 1 by omega, o1]
      | m + 2, hm => exact absurd hm (by omega)
    · have j0 := hj 0 (by omega)
      have j1 := hj 1 (by omega)
      rw [rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
    · unfold RestV
      rw [Rest.stop (i := i.toNat) h3 hi' hp, beq_iff_eq]
      simp only [or_zero, spill_zero, and_assoc]
termination_by n.toNat - i.toNat
decreasing_by omega

/-- The narrowings before position 3 (first position in the even class). -/
private theorem Rest.start0 {n par : Nat} {A B C D E : Nat → Prop} (hn : 3 < n)
    (hp : par % 2 = 0) : (∀ k, k < n → A k ∧ (k % 2 = par % 2 → B k ∧ D k) ∧
      (k % 2 ≠ par % 2 → C k ∧ E k)) ↔
      A 0 ∧ A 1 ∧ A 2 ∧ A 3 ∧ B 0 ∧ B 2 ∧ C 1 ∧ D 0 ∧ Rest n par 3 A B C D E := by
  constructor
  · intro H
    exact ⟨(H 0 (by omega)).1, (H 1 (by omega)).1, (H 2 (by omega)).1, (H 3 hn).1,
      ((H 0 (by omega)).2.1 (by omega)).1, ((H 2 (by omega)).2.1 (by omega)).1,
      ((H 1 (by omega)).2.2 (by omega)).1, ((H 0 (by omega)).2.1 (by omega)).2,
      fun k hk => ⟨fun _ => (H k hk).1,
        fun q => ⟨fun _ => ((H k hk).2.1 q).1, fun _ => ((H k hk).2.1 q).2⟩,
        fun q => ⟨fun _ => ((H k hk).2.2 q).1, fun _ => ((H k hk).2.2 q).2⟩⟩⟩
  · rintro ⟨a0, a1, a2, a3, b0, b2, c1, d0, H⟩ k hk
    obtain ⟨a, b, c⟩ := H k hk
    match k with
    | 0 => exact ⟨a0, fun _ => ⟨b0, d0⟩, fun q => absurd hp.symm q⟩
    | 1 => exact ⟨a1, fun q => absurd q (by omega), fun q => ⟨c1, (c q).2 (by omega)⟩⟩
    | 2 => exact ⟨a2, fun q => ⟨b2, (b q).2 (by omega)⟩, fun q => absurd q (by omega)⟩
    | 3 => exact ⟨a3, fun q => absurd q (by omega),
        fun q => ⟨(c q).1 (by omega), (c q).2 (by omega)⟩⟩
    | k + 4 => exact ⟨a (by omega), fun q => ⟨(b q).1 (by omega), (b q).2 (by omega)⟩,
        fun q => ⟨(c q).1 (by omega), (c q).2 (by omega)⟩⟩

/-- The narrowings before position 4 (first position in the odd class). -/
private theorem Rest.start1 {n par : Nat} {A B C D E : Nat → Prop} (hn : 3 < n)
    (hp : par % 2 = 1) : (∀ k, k < n → A k ∧ (k % 2 = par % 2 → B k ∧ D k) ∧
      (k % 2 ≠ par % 2 → C k ∧ E k)) ↔
      A 0 ∧ A 1 ∧ A 2 ∧ A 3 ∧ (4 < n → A 4) ∧ B 1 ∧ B 3 ∧ C 0 ∧ C 2 ∧ D 1 ∧ E 0 ∧
        Rest n par 4 A B C D E := by
  constructor
  · intro H
    exact ⟨(H 0 (by omega)).1, (H 1 (by omega)).1, (H 2 (by omega)).1, (H 3 hn).1,
      fun h => (H 4 h).1,
      ((H 1 (by omega)).2.1 (by omega)).1, ((H 3 (by omega)).2.1 (by omega)).1,
      ((H 0 (by omega)).2.2 (by omega)).1, ((H 2 (by omega)).2.2 (by omega)).1,
      ((H 1 (by omega)).2.1 (by omega)).2, ((H 0 (by omega)).2.2 (by omega)).2,
      fun k hk => ⟨fun _ => (H k hk).1,
        fun q => ⟨fun _ => ((H k hk).2.1 q).1, fun _ => ((H k hk).2.1 q).2⟩,
        fun q => ⟨fun _ => ((H k hk).2.2 q).1, fun _ => ((H k hk).2.2 q).2⟩⟩⟩
  · rintro ⟨a0, a1, a2, a3, a4, b1, b3, c0, c2, d1, e0, H⟩ k hk
    obtain ⟨a, b, c⟩ := H k hk
    match k with
    | 0 => exact ⟨a0, fun q => absurd q (by omega), fun _ => ⟨c0, e0⟩⟩
    | 1 => exact ⟨a1, fun _ => ⟨b1, d1⟩, fun q => absurd hp.symm q⟩
    | 2 => exact ⟨a2, fun q => absurd q (by omega), fun q => ⟨c2, (c q).2 (by omega)⟩⟩
    | 3 => exact ⟨a3, fun q => ⟨b3, (b q).2 (by omega)⟩, fun q => absurd q (by omega)⟩
    | 4 => exact ⟨a4 hk, fun q => absurd q (by omega),
        fun q => ⟨(c q).1 (by omega), (c q).2 (by omega)⟩⟩
    | k + 5 => exact ⟨a (by omega), fun q => ⟨(b q).1 (by omega), (b q).2 (by omega)⟩,
        fun q => ⟨(c q).1 (by omega), (c q).2 (by omega)⟩⟩

private theorem shortStore_cells {N k : Nat} (hN : N < 1073741824) (w : Vector Int32 k)
    (st : USize) (hst : st.toNat < 1073741824) (pos : 0 < st.toNat) (P : Cells N) (dst : USize)
    (m : Nat) (hd : ∀ j, m + j < k → dst.toNat + j * st.toNat < N) :
    (∀ j, m + j < k → rdc (shortStore hN w st hst P dst m hd) (dst.toNat + j * st.toNat) =
      rdl w (m + j)) ∧
    (∀ c, (∀ j, m + j < k → c ≠ dst.toNat + j * st.toNat) →
      rdc (shortStore hN w st hst P dst m hd) c = rdc P c) := by
  rw [shortStore]
  split
  · rename_i h
    have d0 := hd 0 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    obtain ⟨r1, r2⟩ := shortStore_cells hN w st hst pos (P.uset dst w[m] (by omega) hN) (dst + st)
      (m + 1) (fun j hj => by have := hd (j + 1) (by omega); rw [Nat.succ_mul] at this; omega)
    refine ⟨fun j hj => ?_, fun c hc => ?_⟩
    · cases j with
      | zero =>
        rw [r2 _ (fun m _ => by omega), rdc_set, ift (by omega), vget]; rfl
      | succ j =>
        refine (congrArg (rdc _) ?_).trans ((r1 j (by omega)).trans (congrArg (rdl w) ?_))
        · rw [t1, Nat.succ_mul]; omega
        · omega
    · rw [r2 c (fun j hj => by have := hc (j + 1) (by omega); rw [Nat.succ_mul] at this; omega),
        rdc_set, iff' (by have := hc 0 (by omega); omega)]
  · exact ⟨fun j hj => absurd hj (by omega), fun c _ => rfl⟩
termination_by k - m

private theorem init_zero (ok : Bool) : (if ok then 0 else 1 : UInt64) = 0 ↔ ok = true := by
  cases ok <;> decide

/-- The line kernel in closed form. -/
private theorem lineTo97_cells {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (pos : 0 < st.toNat) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) (hp : par.toNat < 2)
    (g : Nat → Int32) (hg : ∀ k, k < n.toNat → rdl v (vb.toNat + k) = g k) :
    (∀ m, m < n.toNat → rdc (lineTo97 hN hT v n par vb st hv hst P dst ok hd).1
      (dst.toNat + m * st.toNat) = outV n.toNat par.toNat g m) ∧
    (∀ j, (∀ m, m < n.toNat → j ≠ dst.toNat + m * st.toNat) →
      rdc (lineTo97 hN hT v n par vb st hv hst P dst ok hd).1 j = rdc P j) ∧
    ((lineTo97 hN hT v n par vb st hv hst P dst ok hd).2 = true ↔
      ok = true ∧ outOk n.toNat par.toNat g) := by
  unfold lineTo97
  split
  · rename_i hn
    have hn' : 3 < n.toNat := by rw [USize.lt_iff_toNat_lt, u3] at hn; exact hn
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have p1 : (vb + 1).toNat = vb.toNat + 1 := uadd1 (by omega)
    have p2 : (vb + 2).toNat = vb.toNat + 2 := uadd2 (by omega)
    have p3 : (vb + 3).toNat = vb.toNat + 3 := by rw [uadd (by rw [u3]; omega), u3]
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    have g0 : v.uget vb (by omega) = g 0 := by rw [line_get, ← hg 0 (by omega)]; rfl
    have g1 : v.uget (vb + 1) (by omega) = g 1 := by rw [line_get, p1, hg 1 (by omega)]
    have g2 : v.uget (vb + 2) (by omega) = g 2 := by rw [line_get, p2, hg 2 (by omega)]
    have g3 : v.uget (vb + 3) (by omega) = g 3 := by rw [line_get, p3, hg 3 hn']
    obtain ⟨L0, L1, L2, L3, S, val, flag⟩ := kernel97_stages n.toNat par.toNat (by omega)
      (lineOf n.toNat g) g (fun k hk => lineOf_get k hk) true
    have val : ∀ k, k < n.toNat → outV n.toNat par.toNat g k =
      la mAlphaW n.toNat (par.toNat + 1) L3 k := val
    have r0 : rnb n.toNat 0 = 1 := rnb_in (by omega)
    have r1 : rnb n.toNat 1 = 2 := rnb_in (by omega)
    have r2 : rnb n.toNat 2 = 3 := rnb_in (by omega)
    dsimp only
    by_cases hpar : par = 0
    · rw [ift hpar]
      have hp0 : par.toNat = 0 := by rw [hpar, u0]
      have e0 : scaleW kW (g 0) = sw par.toNat g 0 := by unfold sw; rw [ift (by omega)]
      have e1 : scaleW invKW (g 1) = sw par.toNat g 1 := by unfold sw; rw [iff' (by omega)]
      have e2 : scaleW kW (g 2) = sw par.toNat g 2 := by unfold sw; rw [ift (by omega)]
      have e3 : scaleW invKW (g 3) = sw par.toNat g 3 := by unfold sw; rw [iff' (by omega)]
      have f0 : liftW mDeltaW (L0 1) (L0 1) (L0 0) = lw mDeltaW n.toNat L0 0 := by
        unfold lw; rw [r0]; rfl
      have f2 : liftW mDeltaW (L0 1) (L0 3) (L0 2) = lw mDeltaW n.toNat L0 2 := by
        unfold lw; rw [r2]; rfl
      have m0 : L1 0 = (lw mDeltaW n.toNat L0 0).toInt32 := by
        rw [S.s1 _ (by omega), la_in (by omega)]
      have m1 : L1 1 = L0 1 := by rw [S.s1 _ (by omega), la_out (by omega)]
      have m2 : L1 2 = (lw mDeltaW n.toNat L0 2).toInt32 := by
        rw [S.s1 _ (by omega), la_in (by omega)]
      have f1 : liftW mGammaW (L1 0) (L1 2) (L0 1) = lw mGammaW n.toNat L1 1 := by
        unfold lw; rw [r1, m1]; rfl
      have k0 : L2 0 = L1 0 := by rw [S.s2 _ (by omega), la_out (by omega)]
      have k1 : L2 1 = (lw mGammaW n.toNat L1 1).toInt32 := by
        rw [S.s2 _ (by omega), la_in (by omega)]
      have q0 : liftW mBetaW (L2 1) (L2 1) (L1 0) = lw mBetaW n.toNat L2 0 := by
        unfold lw; rw [r0, k0]; rfl
      have j0 : L3 0 = (lw mBetaW n.toNat L2 0).toInt32 := by
        rw [S.s3 _ (by omega), la_in (by omega)]
      simp only [g0, g1, g2, g3, e0, e1, e2, e3, ← S.s0 0 (by omega), ← S.s0 1 (by omega),
        ← S.s0 2 (by omega), ← S.s0 3 hn', f0, f2, ← m0, ← m2, f1, ← k1, q0, ← j0]
      obtain ⟨c1, c2, c3⟩ := sweep97_cells hN hT v n vb st hv hst pos
        (P.uset dst (L3 0) (by omega) hN) (dst + st) 3 (L0 3) (L1 2) (L2 1) (L3 0)
        ((if ok then 0 else 1) ||| spill (sw par.toNat g 0) ||| spill (sw par.toNat g 1) |||
          spill (sw par.toNat g 2) ||| spill (sw par.toNat g 3) |||
          spill (lw mDeltaW n.toNat L0 0) ||| spill (lw mDeltaW n.toNat L0 2) |||
          spill (lw mGammaW n.toNat L1 1) ||| spill (lw mBetaW n.toNat L2 0))
        (by rw [u3]; omega) (by rw [u3]; omega)
        (fun m hm => by
          have := hd (m + 1) (by rw [u3] at hm; omega); rw [Nat.succ_mul] at this; omega)
        par.toNat g L0 L1 L2 L3 hg S (by rw [u3]; omega) (by rw [u3]; omega)
        (fun _ => by rw [u3]) (by rw [u3]) (by rw [u3]) (by rw [u3])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · rw [val m hm]
        cases m with
        | zero =>
          rw [c2 _ (fun m _ => by omega), rdc_set, ift (by omega), la_out (by omega)]
        | succ m =>
          refine (congrArg (rdc _) ?_).trans ((c1 m (by rw [u3]; omega)).trans
            (congrArg (la mAlphaW n.toNat (par.toNat + 1) L3) ?_))
          · rw [t1, Nat.succ_mul]; omega
          · rw [u3]; omega
      · have j0 := hj 0 (by omega)
        rw [c2 j (fun m hm => by
          rw [u3] at hm; have := hj (m + 1) (by omega); rw [Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega)]
      · rw [c3, u3]
        unfold outOk RestV
        rw [flag, Rest.start0 hn' (by omega)]
        simp only [or_zero, spill_zero, init_zero, and_assoc, true_and]
    · rw [iff' hpar]
      have hp1 : par.toNat = 1 := by
        have : par.toNat ≠ 0 := fun h => hpar (USize.toNat_inj.mp (by rw [h, u0]))
        omega
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        have := hd 2 (by omega)
        rw [uadd (by omega), t1]
      have e0 : scaleW invKW (g 0) = sw par.toNat g 0 := by unfold sw; rw [iff' (by omega)]
      have e1 : scaleW kW (g 1) = sw par.toNat g 1 := by unfold sw; rw [ift (by omega)]
      have e2 : scaleW invKW (g 2) = sw par.toNat g 2 := by unfold sw; rw [iff' (by omega)]
      have e3 : scaleW kW (g 3) = sw par.toNat g 3 := by unfold sw; rw [ift (by omega)]
      -- the fifth scaled input (mirrored when there are only four)
      obtain ⟨xs, hxs⟩ : ∃ xs, (if hk : 4 < n then
          scaleW invKW (v.uget (vb + 4) (by
            rw [USize.lt_iff_toNat_lt, u4] at hk; rw [uadd (by rw [u4]; omega), u4]; omega))
        else (L0 2).toInt64) = xs := ⟨_, rfl⟩
      have hx1 : xs.toInt32 = L0 (rnb n.toNat 3) := by
        rw [← hxs]
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u4] at hk
          rw [line_get, uadd (by rw [u4]; omega), u4, hg _ hk, rnb_in hk, S.s0 _ hk]
          unfold sw; rw [iff' (by omega)]
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u4] at hk
          rw [Int32.toInt32_toInt64, rnb_end (by omega)]
      have hx2 : spill xs = 0 ↔ (4 < n.toNat → fits (sw par.toNat g 4) = true) := by
        rw [← hxs]
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u4] at hk
          rw [spill_zero, line_get, uadd (by rw [u4]; omega), u4, hg _ hk]
          unfold sw; rw [iff' (by omega)]
          exact ⟨fun h _ => h, fun h => h hk⟩
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u4] at hk
          exact ⟨fun _ h => absurd h hk, fun _ => spill_cast _⟩
      have f1 : liftW mDeltaW (L0 0) (L0 2) (L0 1) = lw mDeltaW n.toNat L0 1 := by
        unfold lw; rw [r1]; rfl
      have f3 : liftW mDeltaW (L0 2) (L0 (rnb n.toNat 3)) (L0 3) = lw mDeltaW n.toNat L0 3 := rfl
      have m0 : L1 0 = L0 0 := by rw [S.s1 _ (by omega), la_out (by omega)]
      have m1 : L1 1 = (lw mDeltaW n.toNat L0 1).toInt32 := by
        rw [S.s1 _ (by omega), la_in (by omega)]
      have m2 : L1 2 = L0 2 := by rw [S.s1 _ (by omega), la_out (by omega)]
      have m3 : L1 3 = (lw mDeltaW n.toNat L0 3).toInt32 := by
        rw [S.s1 _ (by omega), la_in (by omega)]
      have f0 : liftW mGammaW (L1 1) (L1 1) (L0 0) = lw mGammaW n.toNat L1 0 := by
        unfold lw; rw [r0, m0]; rfl
      have f2 : liftW mGammaW (L1 1) (L1 3) (L0 2) = lw mGammaW n.toNat L1 2 := by
        unfold lw; rw [r2, m2]; rfl
      have k0 : L2 0 = (lw mGammaW n.toNat L1 0).toInt32 := by
        rw [S.s2 _ (by omega), la_in (by omega)]
      have k1 : L2 1 = L1 1 := by rw [S.s2 _ (by omega), la_out (by omega)]
      have k2 : L2 2 = (lw mGammaW n.toNat L1 2).toInt32 := by
        rw [S.s2 _ (by omega), la_in (by omega)]
      have q1 : liftW mBetaW (L2 0) (L2 2) (L1 1) = lw mBetaW n.toNat L2 1 := by
        unfold lw; rw [r1, k1]; rfl
      have j0 : L3 0 = L2 0 := by rw [S.s3 _ (by omega), la_out (by omega)]
      have j1 : L3 1 = (lw mBetaW n.toNat L2 1).toInt32 := by
        rw [S.s3 _ (by omega), la_in (by omega)]
      have q0 : liftW mAlphaW (L3 1) (L3 1) (L2 0) = lw mAlphaW n.toNat L3 0 := by
        unfold lw; rw [r0, j0]; rfl
      simp only [g0, g1, g2, g3, e0, e1, e2, e3, ← S.s0 0 (by omega), ← S.s0 1 (by omega),
        ← S.s0 2 (by omega), ← S.s0 3 hn', hxs, hx1, f1, f3, ← m1, ← m3, f0, f2, ← k0, ← k2, q1,
        ← j1, q0]
      obtain ⟨c1, c2, c3⟩ := sweep97_cells hN hT v n vb st hv hst pos
        ((P.uset dst (lw mAlphaW n.toNat L3 0).toInt32 (by omega) hN).uset (dst + st) (L3 1)
          (by omega) hN) (dst + st + st) 4 (L0 (rnb n.toNat 3)) (L1 3) (L2 2) (L3 1)
        ((if ok then 0 else 1) ||| spill (sw par.toNat g 0) ||| spill (sw par.toNat g 1) |||
          spill (sw par.toNat g 2) ||| spill (sw par.toNat g 3) ||| spill xs |||
          spill (lw mDeltaW n.toNat L0 1) ||| spill (lw mDeltaW n.toNat L0 3) |||
          spill (lw mGammaW n.toNat L1 0) ||| spill (lw mGammaW n.toNat L1 2) |||
          spill (lw mBetaW n.toNat L2 1) ||| spill (lw mAlphaW n.toNat L3 0))
        (by rw [u4]; omega) (by rw [u4]; omega)
        (fun m hm => by
          have := hd (m + 2) (by rw [u4] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
        par.toNat g L0 L1 L2 L3 hg S (by rw [u4]; omega) (by rw [u4]; omega)
        (fun hk => by rw [u4] at hk ⊢; rw [rnb_in hk]) (by rw [u4]) (by rw [u4]) (by rw [u4])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · rw [val m hm]
        match m, hm with
        | 0, _ =>
          rw [c2 _ (fun m _ => by omega), rdc_set, iff' (by omega), rdc_set, ift (by omega),
            la_in (by omega)]
        | 1, _ =>
          rw [c2 _ (fun m _ => by omega), rdc_set, ift (by omega), la_out (by omega)]
        | m + 2, hm =>
          refine (congrArg (rdc _) ?_).trans ((c1 m (by rw [u4]; omega)).trans
            (congrArg (la mAlphaW n.toNat (par.toNat + 1) L3) ?_))
          · rw [t2, Nat.succ_mul, Nat.succ_mul]; omega
          · rw [u4]; omega
      · have j0 := hj 0 (by omega)
        have j1 := hj 1 (by omega)
        rw [c2 j (fun m hm => by
          rw [u4] at hm
          have := hj (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
      · rw [c3, u4]
        unfold outOk RestV
        rw [flag, Rest.start1 hn' (by omega)]
        simp only [or_zero, spill_zero, hx2, init_zero, and_assoc, true_and]
  · unfold shortTo
    have e : (Vector.ofFn fun k : Fin n.toNat => v[vb.toNat + k.val]) = lineOf n.toNat g :=
      lineOf_eq _ fun k hk => by rw [← vget _ _ hk, Vector.getElem_ofFn, vget, hg k hk]
    dsimp only
    rw [e]
    obtain ⟨a1, a2⟩ := kernel97_flag n.toNat par.toNat (lineOf n.toNat g) ok
    obtain ⟨b1, b2⟩ := shortStore_cells hN
      (kernel97 n.toNat par.toNat (lineOf n.toNat g) ok).1 st hst pos P dst 0
      (fun j hj => hd j (by omega))
    refine ⟨fun m hm => ?_, fun j hj => b2 j (fun m hm => hj m (by omega)), a2⟩
    rw [b1 m (by omega), Nat.zero_add, a1 m hm]; rfl

/-! ### Closed form of a pass -/

/-- Row `yy` of a level, interleaved. -/
private def rowG (pw a0 a1 : Nat) (p : Nat → Int32) (yy k : Nat) : Int32 :=
  p (yy * pw + srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k)

/-- Column `xx` of a level, interleaved. -/
private def colG (pw a0 a1 : Nat) (p : Nat → Int32) (xx k : Nat) : Int32 :=
  p (srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k * pw + xx)

/-- `q`, `ok'` are the cells and flag after `HOR_SR` on rows `[y, H)` from `p`, `ok`. -/
private structure RowCF (pw a0 a1 y H : Nat) (p q : Nat → Int32) (ok ok' : Bool) : Prop where
  cell : ∀ yy xx, xx < pw → q (yy * pw + xx) =
    if y ≤ yy ∧ yy < H ∧ xx < a1 - a0 then outV (a1 - a0) (a0 % 2) (rowG pw a0 a1 p yy) xx
    else p (yy * pw + xx)
  flag : ok' = true ↔ ok = true ∧
    ∀ yy, y ≤ yy → yy < H → outOk (a1 - a0) (a0 % 2) (rowG pw a0 a1 p yy)

/-- `q`, `ok'` are the cells and flag after `VER_SR` on columns `[x, W)` from `p`, `ok`. -/
private structure ColCF (pw a0 a1 x W : Nat) (p q : Nat → Int32) (ok ok' : Bool) : Prop where
  cell : ∀ yy xx, xx < pw → q (yy * pw + xx) =
    if x ≤ xx ∧ xx < W ∧ yy < a1 - a0 then outV (a1 - a0) (a0 % 2) (colG pw a0 a1 p xx) yy
    else p (yy * pw + xx)
  flag : ok' = true ↔ ok = true ∧
    ∀ xx, x ≤ xx → xx < W → outOk (a1 - a0) (a0 % 2) (colG pw a0 a1 p xx)

private theorem RowCF.none {pw a0 a1 y H : Nat} (h : H ≤ y) (p : Nat → Int32) (ok : Bool) :
    RowCF pw a0 a1 y H p p ok ok :=
  ⟨fun yy xx _ => by rw [iff' (by omega)], ⟨fun h' => ⟨h', fun yy h1 h2 => absurd h2 (by omega)⟩,
    fun h' => h'.1⟩⟩

private theorem ColCF.none {pw a0 a1 x W : Nat} (h : W ≤ x) (p : Nat → Int32) (ok : Bool) :
    ColCF pw a0 a1 x W p p ok ok :=
  ⟨fun yy xx _ => by rw [iff' (by omega)], ⟨fun h' => ⟨h', fun yy h1 h2 => absurd h2 (by omega)⟩,
    fun h' => h'.1⟩⟩

private theorem RowCF.comp {pw a0 a1 y m H : Nat} {p r q : Nat → Int32} {ok o1 o2 : Bool}
    (hW : a1 - a0 ≤ pw) (h1 : y ≤ m) (h2 : m ≤ H) (A : RowCF pw a0 a1 y m p r ok o1)
    (B : RowCF pw a0 a1 m H r q o1 o2) : RowCF pw a0 a1 y H p q ok o2 := by
  have same : ∀ yy, m ≤ yy → ∀ k, k < a1 - a0 → rowG pw a0 a1 r yy k = rowG pw a0 a1 p yy k := by
    intro yy hy k hk
    unfold rowG
    rw [A.cell _ _ (Nat.lt_of_lt_of_le (srcIdx_lt hk) hW), iff' (by omega)]
  refine ⟨fun yy xx hx => ?_, ?_⟩
  · rw [B.cell yy xx hx]
    by_cases hb : m ≤ yy ∧ yy < H ∧ xx < a1 - a0
    · rw [ift hb, ift (by omega), outV_congr (same yy hb.1) xx hb.2.2]
    · rw [iff' hb, A.cell yy xx hx]
      by_cases ha : y ≤ yy ∧ yy < m ∧ xx < a1 - a0
      · rw [ift ha, ift (by omega)]
      · rw [iff' ha, iff' (by omega)]
  · rw [B.flag, A.flag, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ yy l1 l2 => ?_, fun u => ⟨fun yy l1 l2 => u yy l1 (by omega),
      fun yy l1 l2 => (outOk_congr (same yy l1)).mpr (u yy (by omega) l2)⟩⟩
    by_cases hy : yy < m
    · exact u yy l1 hy
    · exact (outOk_congr (same yy (by omega))).mp (w yy (by omega) l2)

private theorem ColCF.comp {pw a0 a1 x m W : Nat} {p r q : Nat → Int32} {ok o1 o2 : Bool}
    (hW : W ≤ pw) (h1 : x ≤ m) (h2 : m ≤ W) (A : ColCF pw a0 a1 x m p r ok o1)
    (B : ColCF pw a0 a1 m W r q o1 o2) : ColCF pw a0 a1 x W p q ok o2 := by
  have same : ∀ xx, m ≤ xx → xx < W → ∀ k, k < a1 - a0 →
      colG pw a0 a1 r xx k = colG pw a0 a1 p xx k := by
    intro xx hx hx' k hk
    unfold colG
    rw [A.cell _ _ (by omega), iff' (by omega)]
  refine ⟨fun yy xx hx => ?_, ?_⟩
  · rw [B.cell yy xx hx]
    by_cases hb : m ≤ xx ∧ xx < W ∧ yy < a1 - a0
    · rw [ift hb, ift (by omega), outV_congr (same xx hb.1 hb.2.1) yy hb.2.2]
    · rw [iff' hb, A.cell yy xx hx]
      by_cases ha : x ≤ xx ∧ xx < m ∧ yy < a1 - a0
      · rw [ift ha, ift (by omega)]
      · rw [iff' ha, iff' (by omega)]
  · rw [B.flag, A.flag, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ yy l1 l2 => ?_, fun u => ⟨fun yy l1 l2 => u yy l1 (by omega),
      fun yy l1 l2 => (outOk_congr (same yy l1 l2)).mpr (u yy (by omega) l2)⟩⟩
    by_cases hy : yy < m
    · exact u yy l1 hy
    · exact (outOk_congr (same yy (by omega) l2)).mp (w yy (by omega) l2)

/-- Two closed-form row passes from equal cells and flags agree. -/
private theorem RowCF.agree {pw a0 a1 y H : Nat} {p q q' : Nat → Int32} {ok o o' : Bool}
    (hpw : 0 < pw) (A : RowCF pw a0 a1 y H p q ok o) (B : RowCF pw a0 a1 y H p q' ok o') :
    q = q' ∧ o = o' := by
  refine ⟨funext fun j => ?_, Bool.eq_iff_iff.mpr (A.flag.trans B.flag.symm)⟩
  have := A.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw)
  rw [← B.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw), Nat.mul_comm, Nat.div_add_mod] at this
  exact this

/-- Two closed-form column passes from equal cells and flags agree. -/
private theorem ColCF.agree {pw a0 a1 x W : Nat} {p q q' : Nat → Int32} {ok o o' : Bool}
    (hpw : 0 < pw) (A : ColCF pw a0 a1 x W p q ok o) (B : ColCF pw a0 a1 x W p q' ok o') :
    q = q' ∧ o = o' := by
  refine ⟨funext fun j => ?_, Bool.eq_iff_iff.mpr (A.flag.trans B.flag.symm)⟩
  have := A.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw)
  rw [← B.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw), Nat.mul_comm, Nat.div_add_mod] at this
  exact this

private theorem RowCF.cast {pw pw' a0 a1 y H : Nat} {p p' q : Nat → Int32} {ok o : Bool}
    (A : RowCF pw a0 a1 y H p q ok o) (h1 : pw = pw') (h2 : p = p') :
    RowCF pw' a0 a1 y H p' q ok o := by subst h1 h2; exact A

private theorem ColCF.cast {pw pw' a0 a1 x x' W W' : Nat} {p p' q : Nat → Int32}
    {ok ok' o : Bool} (A : ColCF pw a0 a1 x W p q ok o) (h1 : pw = pw') (h2 : x = x')
    (h3 : W = W') (h4 : p = p') (h5 : ok = ok') : ColCF pw' a0 a1 x' W' p' q ok' o := by
  subst h1 h2 h3 h4 h5; exact A

/-! ### The reference passes in closed form -/

private theorem loadRowLine_cells {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 y : Nat)
    (hW : u1 - u0 ≤ pw) (hy : y < N / pw) (P : Buf N) (v : Vector Int32 (u1 - u0)) (i : Nat) :
    ∀ k, k < u1 - u0 → rdl (loadRowLine pw hN u0 u1 y hW hy P v i) k =
      if k < i then rdl v k else rdb P (y * pw + srcIdx u0 ((u1 + 1) / 2 - (u0 + 1) / 2) k) := by
  rw [loadRowLine]
  split
  · intro k hk
    rw [loadRowLine_cells pw hN u0 u1 y hW hy P _ (i + 1) k hk, vset]
    by_cases hki : i = k
    · subst hki; rw [ift (by omega), ift rfl, iff' (by omega), rdb_get]
    · rw [iff' hki]
      by_cases h : k < i
      · rw [ift h, ift (by omega)]
      · rw [iff' h, iff' (by omega)]
  · intro k hk; rw [ift (by omega)]
termination_by u1 - u0 - i

private theorem storeRowLine_cells {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat)
    (hW : W ≤ pw) (hy : y < N / pw) (v : Vector Int32 W) (P : Buf N) (i : Nat) :
    ∀ j, rdb (storeRowLine pw hN W y hW hy v P i) j =
      if y * pw + i ≤ j ∧ j < y * pw + W then rdl v (j - y * pw) else rdb P j := by
  rw [storeRowLine]
  split
  · intro j
    rw [storeRowLine_cells pw hN W y hW hy v _ (i + 1) j, rdb_set]
    by_cases hj : y * pw + i = j
    · subst hj
      rw [iff' (by omega), ift rfl, ift (by omega), vget, Nat.add_sub_cancel_left]
    · rw [iff' hj]
      by_cases h : y * pw + i ≤ j ∧ j < y * pw + W
      · rw [ift h, ift (by omega)]
      · rw [iff' h, iff' (by omega)]
  · intro j; rw [iff' (by omega)]
termination_by W - i

private theorem loadColLine_cells {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x : Nat)
    (hx : x < pw) (hH : v1 - v0 ≤ N / pw) (P : Buf N) (v : Vector Int32 (v1 - v0)) (i : Nat) :
    ∀ k, k < v1 - v0 → rdl (loadColLine pw hN v0 v1 x hx hH P v i) k =
      if k < i then rdl v k else rdb P (srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) k * pw + x) := by
  rw [loadColLine]
  split
  · intro k hk
    rw [loadColLine_cells pw hN v0 v1 x hx hH P _ (i + 1) k hk, vset]
    by_cases hki : i = k
    · subst hki; rw [ift (by omega), ift rfl, iff' (by omega), rdb_get]
    · rw [iff' hki]
      by_cases h : k < i
      · rw [ift h, ift (by omega)]
      · rw [iff' h, iff' (by omega)]
  · intro k hk; rw [ift (by omega)]
termination_by v1 - v0 - i

private theorem storeColLine_cells {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x : Nat)
    (hx : x < pw) (hH : H ≤ N / pw) (v : Vector Int32 H) (P : Buf N) (i : Nat) :
    ∀ ii xx, xx < pw → rdb (storeColLine pw hN H x hx hH v P i) (ii * pw + xx) =
      if i ≤ ii ∧ ii < H ∧ xx = x then rdl v ii else rdb P (ii * pw + xx) := by
  rw [storeColLine]
  split
  · intro ii xx hxx
    rw [storeColLine_cells pw hN H x hx hH v _ (i + 1) ii xx hxx, rdb_set]
    by_cases he : i * pw + x = ii * pw + xx
    · obtain ⟨h1, h2⟩ := idx_inj' hx hxx he
      subst h1; subst h2
      rw [iff' (by omega), ift rfl, ift (by omega), vget]
    · have hne : ¬ (ii = i ∧ xx = x) := fun ⟨a, b⟩ => he (by rw [a, b])
      rw [iff' he]
      by_cases h : i ≤ ii ∧ ii < H ∧ xx = x
      · rw [ift h, ift (by omega)]
      · rw [iff' h, iff' (by omega)]
  · intro ii xx _; rw [iff' (by omega)]
termination_by H - i

private theorem rowLines_cf {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (P : Buf N) (ok : Bool) (y : Nat) :
    RowCF pw u0 u1 y H (rdb P) (rdb (rowLines pw hN u0 u1 H hW hH P ok y).1) ok
      (rowLines pw hN u0 u1 H hW hH P ok y).2 := by
  rw [rowLines]
  split
  · rename_i hy
    have L : loadRowLine pw hN u0 u1 y hW (by omega) P (Vector.replicate (u1 - u0) 0) 0 =
        lineOf (u1 - u0) (rowG pw u0 u1 (rdb P) y) :=
      lineOf_eq _ fun k hk => by rw [loadRowLine_cells _ _ _ _ _ _ _ _ _ _ k hk, iff' (by omega)]; rfl
    dsimp only
    rw [L]
    obtain ⟨c1, c2⟩ := kernel97_flag (u1 - u0) (u0 % 2)
      (lineOf (u1 - u0) (rowG pw u0 u1 (rdb P) y)) ok
    refine RowCF.comp hW (Nat.le_succ y) hy ⟨fun yy xx hx => ?_, ?_⟩
      (rowLines_cf pw hN u0 u1 H hW hH _ _ (y + 1))
    · rw [storeRowLine_cells]
      by_cases hc : yy = y ∧ xx < u1 - u0
      · obtain ⟨rfl, hx'⟩ := hc
        rw [ift (by omega), ift (by omega), show yy * pw + xx - yy * pw = xx by omega, c1 xx hx']
        rfl
      · rw [iff' (show ¬ (y ≤ yy ∧ yy < y + 1 ∧ xx < u1 - u0) by omega), iff']
        intro h
        have := idx_inj' (y := yy) (x := xx) (y' := y) (x' := yy * pw + xx - y * pw) hx (by omega) (by omega)
        exact hc ⟨this.1, by omega⟩
    · rw [c2]
      exact and_congr_right fun _ => ⟨fun h yy l1 l2 => by rw [show yy = y by omega]; exact h,
        fun h => h y (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  · exact RowCF.none (by omega) _ _
termination_by H - y

private theorem colLines_cf {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (P : Buf N) (ok : Bool) (x : Nat) :
    ColCF pw v0 v1 x W (rdb P) (rdb (colLines pw hN W v0 v1 hW hH P ok x).1) ok
      (colLines pw hN W v0 v1 hW hH P ok x).2 := by
  rw [colLines]
  split
  · rename_i hx
    have L : loadColLine pw hN v0 v1 x (by omega) hH P (Vector.replicate (v1 - v0) 0) 0 =
        lineOf (v1 - v0) (colG pw v0 v1 (rdb P) x) :=
      lineOf_eq _ fun k hk => by rw [loadColLine_cells _ _ _ _ _ _ _ _ _ _ k hk, iff' (by omega)]; rfl
    dsimp only
    rw [L]
    obtain ⟨c1, c2⟩ := kernel97_flag (v1 - v0) (v0 % 2)
      (lineOf (v1 - v0) (colG pw v0 v1 (rdb P) x)) ok
    refine ColCF.comp hW (Nat.le_succ x) hx ⟨fun yy xx hxx => ?_, ?_⟩
      (colLines_cf pw hN W v0 v1 hW hH _ _ (x + 1))
    · rw [storeColLine_cells _ _ _ _ _ _ _ _ _ yy xx hxx]
      by_cases hc : xx = x ∧ yy < v1 - v0
      · obtain ⟨rfl, hy⟩ := hc
        rw [ift (by omega), ift (by omega), c1 yy hy]
        rfl
      · rw [iff' (by omega), iff' (by omega)]
    · rw [c2]
      exact and_congr_right fun _ => ⟨fun h xx l1 l2 => by rw [show xx = x by omega]; exact h,
        fun h => h x (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  · exact ColCF.none (by omega) _ _
termination_by W - x

/-! ### The word loops in closed form -/

private theorem loadRowWord_cells {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (P : Cells N) (base : USize)
    (hb : base.toNat + (a1 - a0) ≤ N) (v : Vector Int32 T) (k : Nat) (hk : k < a1 - a0) :
    rdl (loadRowWord hN hT n par sn A hn P base hb v) k =
      rdc P (base.toNat + srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k) :=
  dwt53% loadRowWord_cells hN hT n par sn A hn P base hb v k hk

private theorem loadColsWord_cells {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (P : Cells N) (x bw : USize)
    (hx : x.toNat + bw.toNat ≤ pw.toNat) (hbT : bw.toNat * (a1 - a0) ≤ T)
    (hn : a1 - a0 < 1073741824) (v : Vector Int32 T) (c k : Nat) (hc : c < bw.toNat)
    (hk : k < a1 - a0) :
    rdl (loadColsWord hN hT n par sn pw A hpw hH P x bw hx hbT hn v) (c * (a1 - a0) + k) =
      colG pw.toNat a0 a1 (rdc P) (x.toNat + c) k :=
  dwt53% loadColsWord_cells hN hT n par sn pw A hpw hH P x bw hx hbT hn v c k hc hk

private theorem rowsWord_cf {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N)
    (y H : Nat) (hy : base.toNat = y * pw.toNat) (hH : y + cnt.toNat = H) :
    RowCF pw.toNat a0 a1 y H (rdc P)
      (rdc (rowsWord hN hT n par sn pw A hn hW hpw P v ok base cnt hb).1) ok
      (rowsWord hN hT n par sn pw A hn hW hpw P v ok base cnt hb).2.2 := by
  rw [rowsWord]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have b0 := hb 0 hc
    have b1 : (base + pw).toNat = base.toNat + pw.toNat := uadd (by omega)
    have L := loadRowWord_cells hN hT n par sn A hn P base (by omega) v
    have ap := A.parity
    obtain ⟨c1, c2, c3⟩ := lineTo97_cells hN hT (loadRowWord hN hT n par sn A hn P base (by omega) v)
      n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) (by rw [u1]; omega) P base ok
      (fun m hm => by rw [A.len] at hm; rw [u1]; omega) (by omega)
      (rowG pw.toNat a0 a1 (rdc P) y)
      (fun k hk => by rw [A.len] at hk; rw [u0, Nat.zero_add, L k hk, hy]; rfl)
    dsimp only
    refine RowCF.comp hW (Nat.le_succ y) (by omega) ⟨fun yy xx hx => ?_, ?_⟩
      (rowsWord_cf hN hT n par sn pw A hn hW hpw _ _ _ (base + pw) (cnt - 1) _ (y + 1) H
        (by rw [b1, hy, Nat.succ_mul]) (by omega))
    · by_cases hc : yy = y ∧ xx < a1 - a0
      · obtain ⟨rfl, hx'⟩ := hc
        rw [ift (by omega), ← A.len, ← ap]
        refine (congrArg (rdc _) ?_).trans (c1 xx (by rw [A.len]; exact hx'))
        rw [hy, u1]; omega
      · rw [iff' (by omega), c2]
        intro m hm h
        rw [A.len] at hm
        rw [hy, u1, Nat.mul_one] at h
        have := idx_inj' hx (by omega) h
        exact hc ⟨this.1, by omega⟩
    · rw [c3, A.len, ap]
      exact and_congr_right fun _ => ⟨fun h yy l1 l2 => by rw [show yy = y by omega]; exact h,
        fun h => h y (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact RowCF.none (by omega) _ _
termination_by cnt.toNat
decreasing_by omega

private theorem colLinesTo_cf {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par sn pw : USize) (A : Axis a0 a1 n par sn)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool) (vb dst cnt : USize)
    (hv : vb.toNat + cnt.toNat * n.toNat ≤ T)
    (hd : ∀ m, m < n.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) (E : Nat)
    (hE : dst.toNat + cnt.toNat = E) (hEw : E ≤ pw.toNat)
    (hl : ∀ c k, c < cnt.toNat → k < a1 - a0 →
      rdl v (vb.toNat + c * (a1 - a0) + k) = colG pw.toNat a0 a1 (rdc P) (dst.toNat + c) k) :
    ColCF pw.toNat a0 a1 dst.toNat E (rdc P)
      (rdc (colLinesTo hN hT v n par pw hpw P ok vb dst cnt hv hd).1) ok
      (colLinesTo hN hT v n par pw hpw P ok vb dst cnt hv hd).2 := by
  have al := A.len
  have ap := A.parity
  rw [colLinesTo]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have hv' : vb.toNat + (cnt.toNat - 1) * n.toNat + n.toNat ≤ T := by
      have : cnt.toNat * n.toNat = (cnt.toNat - 1) * n.toNat + n.toNat := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    obtain ⟨c1, c2, c3⟩ := lineTo97_cells hN hT v n par vb pw (by omega) hpw (by omega) P dst ok
      (fun m hm => by have := hd m hm; omega) (by omega)
      (colG pw.toNat a0 a1 (rdc P) dst.toNat)
      (fun k hk => by
        have := hl 0 k hc (by omega)
        rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at this; exact this)
    -- the first column
    have first : ColCF pw.toNat a0 a1 dst.toNat (dst.toNat + 1) (rdc P)
        (rdc (lineTo97 hN hT v n par vb pw (by omega) hpw P dst ok
          (fun m hm => by have := hd m hm; omega)).1) ok
        (lineTo97 hN hT v n par vb pw (by omega) hpw P dst ok
          (fun m hm => by have := hd m hm; omega)).2 := by
      refine ⟨fun yy xx hx => ?_, ?_⟩
      · by_cases hq : xx = dst.toNat ∧ yy < a1 - a0
        · obtain ⟨rfl, hy⟩ := hq
          rw [ift (by omega), ← al, ← ap]
          exact (congrArg (rdc _) (Nat.add_comm _ _)).trans (c1 yy (by omega))
        · rw [iff' (by omega), c2]
          intro m hm e
          have := idx_inj' (y := yy) (y' := m) hx (show dst.toNat < pw.toNat by omega) (by omega)
          exact hq ⟨this.2, by omega⟩
      · rw [c3, al, ap]
        exact and_congr_right fun _ => ⟨fun h xx l1 l2 => by rw [show xx = dst.toNat by omega]; exact h,
          fun h => h _ (Nat.le_refl _) (Nat.lt_succ_self _)⟩
    dsimp only
    split
    · rename_i h1
      have h1' : 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      have v1 : (vb + n).toNat = vb.toNat + n.toNat := uadd (by omega)
      split
      · rename_i hH
        have hH' : 0 < n.toNat := by rw [USize.lt_iff_toNat_lt, u0] at hH; exact hH
        have e1 : (dst + 1).toNat = dst.toNat + 1 := uadd1 (by have := hd 0 hH'; omega)
        have rest := colLinesTo_cf hN hT v n par sn pw A hpw
          (lineTo97 hN hT v n par vb pw (by omega) hpw P dst ok
            (fun m hm => by have := hd m hm; omega)).1
          (lineTo97 hN hT v n par vb pw (by omega) hpw P dst ok
            (fun m hm => by have := hd m hm; omega)).2 (vb + n) (dst + 1) (cnt - 1)
          (by rw [v1, hc1]; omega) (fun m hm => by have := hd m hm; omega) E (by omega) hEw
          (fun c k hcc hk => by
            have := hl (c + 1) k (by omega) hk
            rw [Nat.succ_mul] at this
            refine (congrArg (rdl v) (by omega)).trans (this.trans ?_)
            unfold colG
            rw [first.cell _ _ (by omega), iff' (by omega)]
            exact congrArg (rdc P) (by omega))
        exact ColCF.comp hEw (Nat.le_succ _) (by omega) first (rest.cast rfl e1 rfl rfl rfl)
      · rename_i hH
        have hH' : n.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at hH; omega
        refine ⟨fun yy xx hx => ?_, ?_⟩
        · rw [first.cell yy xx hx, iff' (by omega), iff' (by omega)]
        · rw [first.flag]
          exact and_congr_right fun _ => ⟨fun _ _ _ _ => outOk_small (by omega),
            fun _ _ _ _ => outOk_small (by omega)⟩
    · rename_i h1
      have h1' : ¬ 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      rw [show E = dst.toNat + 1 by omega]
      exact first
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact ColCF.none (by omega) _ _
termination_by cnt.toNat
decreasing_by omega

private theorem colsWord_cf {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw W : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T)
    (P : Cells N) (v : Vector Int32 T) (ok : Bool) (x : USize) :
    ColCF pw.toNat a0 a1 x.toNat W.toNat (rdc P)
      (rdc (colsWord hN hT n par sn pw W A hpw hH hW hbT P v ok x).1) ok
      (colsWord hN hT n par sn pw W A hpw hH hW hbT P v ok x).2.2 := by
  rw [colsWord]
  split
  · rename_i hx
    have hx' := USize.lt_iff_toNat_lt.mp hx
    have hb : (batchWord W x).toNat = min batch (W.toNat - x.toNat) := batchWord_eq (by omega) hx
    have hle : x.toNat + (batchWord W x).toNat ≤ W.toNat := by
      have := Nat.min_le_right batch (W.toNat - x.toNat); omega
    have hbw : (batchWord W x).toNat * (a1 - a0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by rw [hb]; exact Nat.min_le_left _ _)) hbT
    have e1 : (x + batchWord W x).toNat = x.toNat + (batchWord W x).toNat := uadd (by omega)
    have pos : 0 < (batchWord W x).toNat := by rw [hb]; simp only [batch]; omega
    have hn : a1 - a0 < 1073741824 := by simp only [batch] at hbT; omega
    dsimp only
    have one := colLinesTo_cf hN hT
      (loadColsWord hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
      n par sn pw A hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
      (fun m hm => by
        rw [A.len] at hm
        have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
        rw [Nat.succ_mul] at this; omega) (x.toNat + (batchWord W x).toNat) rfl (by omega)
      (fun c k hc hk => by
        rw [u0, Nat.zero_add]
        exact loadColsWord_cells hN hT n par sn pw A hpw hH P x _ (by omega) hbw hn v c k hc hk)
    have rest := colsWord_cf hN hT n par sn pw W A hpw hH hW hbT
      (colLinesTo hN hT
        (loadColsWord hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
        n par pw hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
        (fun m hm => by
          rw [A.len] at hm
          have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
          rw [Nat.succ_mul] at this; omega)).1
      (loadColsWord hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
      (colLinesTo hN hT
        (loadColsWord hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
        n par pw hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
        (fun m hm => by
          rw [A.len] at hm
          have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
          rw [Nat.succ_mul] at this; omega)).2 (x + batchWord W x)
    exact ColCF.comp hW (Nat.le_add_right _ _) hle one (rest.cast rfl e1 rfl rfl rfl)
  · rename_i hx
    have hx' : ¬ x.toNat < W.toNat := fun h => hx (USize.lt_iff_toNat_lt.mpr h)
    exact ColCF.none (by omega) _ _
termination_by W.toNat - x.toNat
decreasing_by omega

/-! ### Levels and the entry point -/

/-- One level agrees with the reference passes at every cell and on the flag. -/
private theorem levelWord_agree {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (r : Rect) (pw : Nat) (hdiv : N = pw * (N / pw)) (hW : r.x1 - r.x0 ≤ pw)
    (hH : (r.y1 - r.y0) * pw ≤ N) (hH' : r.y1 - r.y0 ≤ N / pw) (hpw : pw < 1073741824)
    (pos : 0 < pw) (hT1 : batch * (r.y1 - r.y0) ≤ T) (hT2 : r.x1 - r.x0 ≤ T)
    (P : Cells N) (v : Vector Int32 T) (Q : Buf N) (ok : Bool)
    (h : rdc P = rdb Q) (s : Buf N × Bool)
    (hs : s = rowLines pw hdiv r.x0 r.x1 (r.y1 - r.y0) hW hH' Q ok 0) :
    rdc (levelWord hN hT r pw hW hH hpw hT1 hT2 P v ok).1 =
      rdb (colLines pw hdiv (r.x1 - r.x0) r.y0 r.y1 hW hH' s.1 s.2 0).1 ∧
    (levelWord hN hT r pw hW hH hpw hT1 hT2 P v ok).2.2 =
      (colLines pw hdiv (r.x1 - r.x0) r.y0 r.y1 hW hH' s.1 s.2 0).2 := by
  subst hs
  have hy : r.y1 - r.y0 < 1073741824 := by simp only [batch] at hT1; omega
  have epw : (USize.ofNat pw).toNat = pw := ofNat_small (by omega)
  have ew : (USize.ofNat (r.x1 - r.x0)).toNat = r.x1 - r.x0 := ofNat_small (by omega)
  have eh : (USize.ofNat (r.y1 - r.y0)).toNat = r.y1 - r.y0 := ofNat_small (by omega)
  obtain ⟨g1, g2⟩ := ((rowsWord_cf hN hT _ _ _ (USize.ofNat pw)
    (axis_of r.x0 r.x1 (by omega)) hT2 (by omega) (by omega) P v ok 0
    (USize.ofNat (r.y1 - r.y0)) (fun y hy => by
      have := Nat.mul_le_mul_right pw (show y + 1 ≤ r.y1 - r.y0 by omega)
      rw [Nat.succ_mul] at this; rw [u0, epw]; omega) 0 (r.y1 - r.y0)
    (by rw [u0, Nat.zero_mul]) (by omega)).cast epw h).agree pos
    (rowLines_cf pw hdiv r.x0 r.x1 (r.y1 - r.y0) hW hH' Q ok 0)
  unfold levelWord
  exact ((colsWord_cf hN hT _ _ _ (USize.ofNat pw) (USize.ofNat (r.x1 - r.x0))
    (axis_of r.y0 r.y1 hy) (by omega) (by rw [epw]; exact hH) (by omega) hT1 _ _ _ 0).cast
    epw u0 ew g1 g2).agree pos (colLines_cf pw hdiv (r.x1 - r.x0) r.y0 r.y1 hW hH' _ _ 0)

/-- The level loops agree at every cell and on the flag. -/
private theorem levelsWord_agree {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (tc : Rect) (pw : Nat) (hdiv : N = pw * (N / pw)) (hpw : tc.x1 - tc.x0 ≤ pw)
    (hph : (tc.y1 - tc.y0) * pw ≤ N) (hph' : tc.y1 - tc.y0 ≤ N / pw) (hpos : pw < 1073741824)
    (pos : 0 < pw) (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) (k : Nat) :
    ∀ (P : Cells N) (v : Vector Int32 T) (Q : Buf N) (ok : Bool), rdc P = rdb Q →
      rdc (levelsWord hN hT tc pw hpw hph hpos hT1 hT2 k P v ok).1 =
        rdb (levelLines tc pw hdiv hpw hph' k Q ok).1 ∧
      (levelsWord hN hT tc pw hpw hph hpos hT1 hT2 k P v ok).2 =
        (levelLines tc pw hdiv hpw hph' k Q ok).2 := by
  induction k with
  | zero => intro P v Q ok h; exact ⟨h, rfl⟩
  | succ k ih =>
    intro P v Q ok h
    have hr := halfN_le tc k
    obtain ⟨l1, l2⟩ := levelWord_agree hN hT (halfN tc k) pw hdiv (Nat.le_trans hr.1 hpw)
      (Nat.le_trans (Nat.mul_le_mul_right _ hr.2) hph) (Nat.le_trans hr.2 hph') hpos pos
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT1) (Nat.le_trans hr.1 hT2) P v Q ok h _ rfl
    simp only [levelsWord, levelLines]
    rw [l2]
    exact ih _ _ _ _ l1

/-- Arrays holding the same cells are equal. -/
private theorem data_ext {N : Nat} (d : Cells N) (b : Buf N) (h : rdc d = rdb b) :
    d.1 = b.1.data := dwt53% data_ext d b h

private theorem storeRowLine_dims {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat)
    (hW : W ≤ pw) (hy : y < N / pw) (v : Vector Int32 W) (P : Buf N) (i : Nat) :
    (storeRowLine pw hN W y hW hy v P i).1.width = P.1.width ∧
    (storeRowLine pw hN W y hW hy v P i).1.height = P.1.height := by
  rw [storeRowLine]
  split
  · exact storeRowLine_dims pw hN W y hW hy v _ (i + 1)
  · exact ⟨rfl, rfl⟩
termination_by W - i

private theorem storeColLine_dims {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x : Nat)
    (hx : x < pw) (hH : H ≤ N / pw) (v : Vector Int32 H) (P : Buf N) (i : Nat) :
    (storeColLine pw hN H x hx hH v P i).1.width = P.1.width ∧
    (storeColLine pw hN H x hx hH v P i).1.height = P.1.height := by
  rw [storeColLine]
  split
  · exact storeColLine_dims pw hN H x hx hH v _ (i + 1)
  · exact ⟨rfl, rfl⟩
termination_by H - i

private theorem rowLines_dims {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (P : Buf N) (ok : Bool) (y : Nat) :
    (rowLines pw hN u0 u1 H hW hH P ok y).1.1.width = P.1.width ∧
    (rowLines pw hN u0 u1 H hW hH P ok y).1.1.height = P.1.height := by
  rw [rowLines]
  split
  · dsimp only
    exact ⟨(rowLines_dims pw hN u0 u1 H hW hH _ _ (y + 1)).1.trans (storeRowLine_dims ..).1,
      (rowLines_dims pw hN u0 u1 H hW hH _ _ (y + 1)).2.trans (storeRowLine_dims ..).2⟩
  · exact ⟨rfl, rfl⟩
termination_by H - y

private theorem colLines_dims {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (P : Buf N) (ok : Bool) (x : Nat) :
    (colLines pw hN W v0 v1 hW hH P ok x).1.1.width = P.1.width ∧
    (colLines pw hN W v0 v1 hW hH P ok x).1.1.height = P.1.height := by
  rw [colLines]
  split
  · dsimp only
    exact ⟨(colLines_dims pw hN W v0 v1 hW hH _ _ (x + 1)).1.trans (storeColLine_dims ..).1,
      (colLines_dims pw hN W v0 v1 hW hH _ _ (x + 1)).2.trans (storeColLine_dims ..).2⟩
  · exact ⟨rfl, rfl⟩
termination_by W - x

private theorem levelLines_dims {N : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw) (k : Nat) :
    ∀ (P : Buf N) (ok : Bool), (levelLines tc pw hN hpw hph k P ok).1.1.width = P.1.width ∧
      (levelLines tc pw hN hpw hph k P ok).1.1.height = P.1.height := by
  induction k with
  | zero => intro P ok; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P ok
    simp only [levelLines]
    exact ⟨(ih _ _).1.trans ((colLines_dims ..).1.trans (rowLines_dims ..).1),
      (ih _ _).2.trans ((colLines_dims ..).2.trans (rowLines_dims ..).2)⟩

end WordProof

/-- **The compiled 9/7 transform is the reference transform**: same planes byte for byte, and
the same refusals (`none` exactly when some scaling or lifting result leaves `Int32`). -/
@[csimp] theorem idwt97Fast_eq_word : @idwt97Fast = @idwt97Word := by
  funext p tc nl
  unfold idwt97Word
  by_cases hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0
  · by_cases hz : p.width = 0 ∨ p.height = 0
    · have ref : idwt97Fast p tc nl = some p := by
        unfold idwt97Fast
        rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hz)]
      rw [ref, dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hz)]
    · by_cases hg : p.width * p.height < 1073741824 ∧ max p.width (batch * p.height) < 1073741824
      · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_right_of_eq_false (eq_false hz)]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hg)]
        unfold idwt97Fast
        rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_right_of_eq_false (eq_false hz)]
        dsimp only
        have hpos : 0 < p.width := by omega
        have hdiv : p.width * p.height / p.width = p.height := Nat.mul_div_cancel_left _ hpos
        have A := levelsWord_agree hg.1 hg.2 tc p.width (by rw [hdiv]) (by omega)
          (by rw [← hw.2, Nat.mul_comm]; exact Nat.le_refl _) (by rw [hdiv]; omega)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg.2) hpos
          (by rw [← hw.2]; exact Nat.le_max_right _ _)
          (by rw [← hw.1]; exact Nat.le_max_left _ _) nl ⟨p.data, p.size_eq⟩
          (Vector.replicate _ 0) ⟨p, rfl⟩ true rfl
        have D := levelLines_dims tc p.width (by rw [hdiv]) (by omega) (by rw [hdiv]; omega) nl
          ⟨p, rfl⟩ true
        rw [A.2]
        have E := data_ext _ _ A.1
        refine ite_congr rfl (fun _ => congrArg some ?_) (fun _ => rfl)
        exact Plane.ext_data D.1 D.2 E.symm
      · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_right_of_eq_false (eq_false hz)]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hg)]
  · have ref : idwt97Fast p tc nl = none := by
      unfold idwt97Fast
      rw [dite_eq_right_of_eq_false (eq_false hw)]
    rw [ref, dite_eq_right_of_eq_false (eq_false hw)]

/-- Round to nearest (ties up). -/
def roundRat (x : Rat) : Int := (x + 1 / 2).floor

/-- Slow path: the exact `Rat` specification `Spec.DWT97.srMulti` on the cells (read as
exact rationals, in units of `2^−F`), rounded to the nearest integer and saturated to
`Int32`. -/
def idwt97Spec (p : Plane) (tc : Rect) (nl : Nat) : Plane :=
  let g := srMulti (specRect tc) nl (castDec (toDec p tc nl))
  let g' := Spec.DWT97.memo (specRect tc) g
  ofGrid ⟨fun u v => roundRat (g'.get u v)⟩ tc.x0 tc.y0 p.width p.height

/-- The fixed-point model `qsrMulti` on the cells (what the fast path computes; tests
check `idwt97Fast = idwt97Model`). -/
def idwt97Model (p : Plane) (tc : Rect) (nl : Nat) : Plane :=
  ofGrid (qsrMulti (specRect tc) nl (toDec p tc nl)) tc.x0 tc.y0 p.width p.height

/-- `IDWT` (F.3.1) with the 9/7 irreversible filter on one tile-component: `p` holds the
sub-bands of `nl` levels in the Mallat layout (as `JPEG2000.DWT53.idwt53`), each cell a
fixed-point value with `F` fractional bits (`fracBits`); the result holds the reconstructed
samples with the same `F`. Fast `Int32` lifting with 30-bit constants (error bound `En nl 0`
units of `2^−F`, theorem C8 `qsrMulti_err_exact`), falling back to the exact `Rat`
specification when an intermediate value would overflow. Errors when the plane's size
differs from `tc`'s. -/
def idwt97 (p : Plane) (tc : Rect) (nl : Nat) : Except Error Plane :=
  if p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    match idwt97Fast p tc nl with
    | some q => .ok q
    | none => .ok (idwt97Spec p tc nl)
  else .error (.malformed loc
    s!"DWT plane {p.width}×{p.height} differs from tile-component {tc.x1 - tc.x0}×{tc.y1 - tc.y0}")

end JPEG2000.DWT97

namespace JPEG2000.DWT97

open JPEG2000.Bytes
open JPEG2000.DWT53 (Buf lnb rnb narrow_exact sym_left sym_right)
open JPEG2000.Spec.DWT53 (pse pse_mem pse_id)
open JPEG2000.Spec.DWT97 (K delta gamma beta alpha abs_le_iff)

section KernelProof

/-- `>>> 30` on `Int64` is floor division by `2^30`. -/
private theorem shr30 (x : Int64) : (x >>> 30).toInt = x.toInt / 1073741824 := by
  show (Int64.shiftRight x 30).toInt = _
  simp only [Int64.shiftRight, BitVec.sshiftRight']
  rw [← Int64.toInt_toBitVec]
  show (BitVec.sshiftRight _ _).toInt = _
  rw [BitVec.toInt_sshiftRight, Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

/-- `>>> 1` on `Int32` is floor division by 2. -/
private theorem shr1_32 (x : Int32) : (x >>> 1).toInt = x.toInt / 2 := by
  show (Int32.shiftRight x 1).toInt = _
  simp only [Int32.shiftRight, BitVec.sshiftRight']
  rw [← Int32.toInt_toBitVec]
  show (BitVec.sshiftRight _ _).toInt = _
  rw [BitVec.toInt_sshiftRight, Int32.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

/-- `bmod 2^64` is the identity on `[−2^63, 2^63)`. -/
private theorem bm64 (z : Int) (h1 : -9223372036854775808 ≤ z) (h2 : z < 9223372036854775808) :
    z.bmod (2^64) = z := by
  apply Int.bmod_eq_of_le <;> omega

/-- `|c| ≤ A`, `0 ≤ s ≤ B` ⇒ `|c·s| ≤ A·B`. -/
private theorem mul_bound_nn (c s A B : Int) (hA : 0 ≤ A) (hc1 : -A ≤ c) (hc2 : c ≤ A)
    (hs : 0 ≤ s) (hs2 : s ≤ B) : -(A * B) ≤ c * s ∧ c * s ≤ A * B := by
  have h1 := Int.mul_le_mul_of_nonneg_right hc2 hs
  have h2 := Int.mul_le_mul_of_nonneg_left hs2 hA
  have h3 := Int.mul_le_mul_of_nonneg_right hc1 hs
  rw [Int.neg_mul] at h3
  omega

/-- `|c| ≤ A`, `|s| ≤ B` ⇒ `|c·s| ≤ A·B`. -/
private theorem mul_bound (c s A B : Int) (hA : 0 ≤ A) (hc1 : -A ≤ c) (hc2 : c ≤ A)
    (hs1 : -B ≤ s) (hs2 : s ≤ B) : -(A * B) ≤ c * s ∧ c * s ≤ A * B := by
  by_cases hs : 0 ≤ s
  · exact mul_bound_nn c s A B hA hc1 hc2 hs hs2
  · have h := mul_bound_nn c (-s) A B hA hc1 hc2 (by omega) (by omega)
    rw [Int.mul_neg] at h
    omega

/-- The `Int64` lifting step on `Int32` operands is exact (no `Int64` overflow) for every
constant `|cq| < 2^31`. -/
theorem liftStep_exact (cq : Int64) (hc1 : -2147483647 ≤ cq.toInt) (hc2 : cq.toInt ≤ 2147483647)
    (a b c : Int32) :
    (c.toInt64 + rnd64 (cq * (a.toInt64 + b.toInt64))).toInt
      = c.toInt + rnd (cq.toInt * (a.toInt + b.toInt)) := by
  have ha1 := a.toInt_lt; have ha2 := a.le_toInt
  have hb1 := b.toInt_lt; have hb2 := b.le_toInt
  have hc1' := c.toInt_lt; have hc2' := c.le_toInt
  unfold rnd64 rnd
  rw [Int64.toInt_add, shr30, Int64.toInt_add, Int64.toInt_mul, Int64.toInt_add,
    Int32.toInt_toInt64, Int32.toInt_toInt64, Int32.toInt_toInt64]
  have h5 : (536870912 : Int64).toInt = 536870912 := rfl
  rw [h5, bm64 (a.toInt + b.toInt) (by omega) (by omega)]
  have hm := mul_bound cq.toInt (a.toInt + b.toInt) 2147483647 4294967296 (by omega) hc1 hc2
    (by omega) (by omega)
  generalize cq.toInt * (a.toInt + b.toInt) = z at hm ⊢
  rw [bm64 z (by omega) (by omega), bm64 (z + 536870912) (by omega) (by omega)]
  rw [bm64 _ (by omega) (by omega)]

/-- The `Int64` scaling step on an `Int32` operand is exact for `|q| < 2^31`. -/
theorem scaleStep_exact (q : Int64) (hq1 : -2147483647 ≤ q.toInt) (hq2 : q.toInt ≤ 2147483647)
    (c : Int32) : (rnd64 (q * c.toInt64)).toInt = rnd (q.toInt * c.toInt) := by
  have hc1 := c.toInt_lt; have hc2 := c.le_toInt
  unfold rnd64 rnd
  rw [shr30, Int64.toInt_add, Int64.toInt_mul, Int32.toInt_toInt64]
  have h5 : (536870912 : Int64).toInt = 536870912 := rfl
  rw [h5]
  have hm := mul_bound q.toInt c.toInt 2147483647 2147483648 (by omega) hq1 hq2
    (by omega) (by omega)
  generalize q.toInt * c.toInt = z at hm ⊢
  rw [bm64 z (by omega) (by omega), bm64 (z + 536870912) (by omega) (by omega)]

/-- The value one fixed-point lifting pass writes at position `k` from the values `g`. -/
def passVal97 (cq : Int) (n : Nat) (g : Nat → Int) (k : Nat) : Int :=
  g k + rnd (cq * (g (lnb k) + g (rnb n k)))

/-- The lifting pass's flag only goes from `true` to `false`. -/
private theorem liftPass97_ok {N : Nat} (cq : Int64) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (ok : Bool) (h : (liftPass97 cq off n hN hn b i ok).2 = true) :
    ok = true := by
  rw [liftPass97] at h
  split at h
  · have := liftPass97_ok cq off n hN hn _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1
  · exact h
termination_by n - i

/-- The scaling pass's flag only goes from `true` to `false`. -/
private theorem scalePass97_ok {N : Nat} (qe qo : Int64) (par off n : Nat) (hN : off + n ≤ N)
    (b : Buf N) (i : Nat) (ok : Bool) (h : (scalePass97 qe qo par off n hN b i ok).2 = true) :
    ok = true := by
  rw [scalePass97] at h
  split at h
  · have := scalePass97_ok qe qo par off n hN _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1
  · exact h
termination_by n - i

/-- One lifting pass, when its flag stays `true`, writes `passVal97` (computed from the
values before the pass) at every position of its class and leaves the others. -/
theorem liftPass97_spec {N : Nat} (cq : Int64) (hc1 : -2147483647 ≤ cq.toInt)
    (hc2 : cq.toInt ≤ 2147483647) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (g : Nat → Int) (b : Buf N) (i : Nat) (ok : Bool)
    (H : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt =
      if k % 2 = i % 2 ∧ k < i then passVal97 cq.toInt n g k else g k)
    (hok : (liftPass97 cq off n hN hn b i ok).2 = true) :
    ∀ k (hk : k < n), ((liftPass97 cq off n hN hn b i ok).1.get (off + k) (by omega)).toInt =
      if k % 2 = i % 2 then passVal97 cq.toInt n g k else g k := by
  rw [liftPass97] at hok ⊢
  split
  · rename_i hi
    simp only [hi, ↓reduceDIte] at hok
    have hok0 := liftPass97_ok cq off n hN hn _ _ _ hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok0
    have hrec := liftPass97_spec cq hc1 hc2 off n hN hn g _ (i + 2) _ ?_ hok
    · intro k hk
      rw [hrec k hk]
      simp only [Nat.add_mod_right]
    · intro k hk
      rw [JPEG2000.DWT53.Buf.get_set]
      by_cases hki : off + i = off + k
      · have hk' : k = i := by omega
        subst hk'
        simp only [↓reduceIte, Nat.add_mod_right, Nat.lt_add_right_iff_pos, and_self,
          show 0 < 2 by omega]
        rw [narrow_exact _ hok0.2]
        have hl := H (lnb k) (by unfold lnb; split <;> omega)
        have hr := H (rnb n k) (by unfold rnb; split <;> omega)
        have hc := H k hk
        have hpl : ¬ (lnb k % 2 = k % 2 ∧ lnb k < k) := by unfold lnb; split <;> omega
        have hpr : ¬ (rnb n k % 2 = k % 2 ∧ rnb n k < k) := by unfold rnb; split <;> omega
        simp only [hpl, hpr, Nat.lt_irrefl, and_false, ↓reduceIte] at hl hr hc
        simp only [passVal97]
        rw [liftStep_exact cq hc1 hc2, hl, hr, hc]
      · simp only [hki, ↓reduceIte]
        rw [H k hk]
        have hne : k ≠ i := by omega
        by_cases hp : k % 2 = i % 2
        · have : k < i ↔ k < i + 2 := by omega
          simp only [hp, Nat.add_mod_right, true_and, this]
        · simp only [hp, Nat.add_mod_right, false_and]
  · rename_i hi
    intro k hk
    rw [H k hk]
    by_cases hp : k % 2 = i % 2
    · simp only [hp, true_and, show k < i by omega, ↓reduceIte]
    · simp only [hp, false_and, ↓reduceIte]
termination_by n - i

/-- The value the scaling pass writes at position `k`. -/
def scaleVal97 (qe qo : Int) (par : Nat) (g : Nat → Int) (k : Nat) : Int :=
  rnd ((if (par + k) % 2 = 0 then qe else qo) * g k)

/-- The scaling pass, when its flag stays `true`, writes `scaleVal97` at every position. -/
theorem scalePass97_spec {N : Nat} (qe qo : Int64) (he1 : -2147483647 ≤ qe.toInt)
    (he2 : qe.toInt ≤ 2147483647) (ho1 : -2147483647 ≤ qo.toInt) (ho2 : qo.toInt ≤ 2147483647)
    (par off n : Nat) (hN : off + n ≤ N) (g : Nat → Int) (b : Buf N) (i : Nat) (ok : Bool)
    (H : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt =
      if k < i then scaleVal97 qe.toInt qo.toInt par g k else g k)
    (hok : (scalePass97 qe qo par off n hN b i ok).2 = true) :
    ∀ k (hk : k < n), ((scalePass97 qe qo par off n hN b i ok).1.get (off + k) (by omega)).toInt =
      scaleVal97 qe.toInt qo.toInt par g k := by
  rw [scalePass97] at hok ⊢
  split
  · rename_i hi
    simp only [hi, ↓reduceDIte] at hok
    have hok0 := scalePass97_ok qe qo par off n hN _ _ _ hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok0
    apply scalePass97_spec qe qo he1 he2 ho1 ho2 par off n hN g _ (i + 1) _ ?_ hok
    intro k hk
    rw [JPEG2000.DWT53.Buf.get_set]
    by_cases hki : off + i = off + k
    · have hk' : k = i := by omega
      subst hk'
      simp only [↓reduceIte, Nat.lt_add_one]
      rw [narrow_exact _ hok0.2]
      have hc := H k hk
      simp only [Nat.lt_irrefl, ↓reduceIte] at hc
      simp only [scaleVal97]
      split
      · rw [scaleStep_exact qe he1 he2, hc]
      · rw [scaleStep_exact qo ho1 ho2, hc]
    · simp only [hki, ↓reduceIte]
      rw [H k hk]
      have : k < i ↔ k < i + 1 := by omega
      simp only [this]
  · rename_i hi
    intro k hk
    rw [H k hk]
    simp only [show k < i by omega, ↓reduceIte]
termination_by n - i

/-! ### From passes to the fixed-point model -/

open JPEG2000.Spec.DWT53 (Sym)

/-- A fixed-point step preserves the symmetries of an integer signal. -/
private theorem QStep.apply_sym {i0 L : Int} {f : Int → Int} (s : QStep) (h : Sym i0 L f) :
    Sym i0 L (s.apply f) := by
  obtain ⟨hm, hper⟩ := h
  cases s with
  | lifting p c cq =>
    constructor
    · intro j
      simp only [QStep.apply]
      have e1 : 2 * i0 - j - 1 = 2 * i0 - (j + 1) := by omega
      have e2 : 2 * i0 - j + 1 = 2 * i0 - (j - 1) := by omega
      have hpar : (2 * i0 - j) % 2 = p ↔ j % 2 = p := by omega
      rw [e1, e2, hm, hm, hm]
      by_cases hj : j % 2 = p
      · simp only [hj, hpar.mpr hj, ↓reduceIte, Int.add_comm (f (j + 1))]
      · have : ¬ (2 * i0 - j) % 2 = p := fun h => hj (hpar.mp h)
        simp only [hj, this, ↓reduceIte]
    · intro j
      simp only [QStep.apply]
      have e1 : j + 2 * L - 1 = (j - 1) + 2 * L := by omega
      have e2 : j + 2 * L + 1 = (j + 1) + 2 * L := by omega
      have hpar : (j + 2 * L) % 2 = p ↔ j % 2 = p := by omega
      rw [e1, e2, hper, hper, hper]
      by_cases hj : j % 2 = p
      · simp only [hj, hpar.mpr hj, ↓reduceIte]
      · have : ¬ (j + 2 * L) % 2 = p := fun h => hj (hpar.mp h)
        simp only [hj, this, ↓reduceIte]
  | scaling ce co qe qo =>
    constructor
    · intro j
      simp only [QStep.apply]
      have hpar : (2 * i0 - j) % 2 = 0 ↔ j % 2 = 0 := by omega
      rw [hm]
      by_cases hj : j % 2 = 0
      · simp only [hj, hpar.mpr hj, ↓reduceIte]
      · have : ¬ (2 * i0 - j) % 2 = 0 := fun h => hj (hpar.mp h)
        simp only [hj, this, ↓reduceIte]
    · intro j
      simp only [QStep.apply]
      have hpar : (j + 2 * L) % 2 = 0 ↔ j % 2 = 0 := by omega
      rw [hper]
      by_cases hj : j % 2 = 0
      · simp only [hj, hpar.mpr hj, ↓reduceIte]
      · have : ¬ (j + 2 * L) % 2 = 0 := fun h => hj (hpar.mp h)
        simp only [hj, this, ↓reduceIte]

/-- A lifting pass computes the fixed-point lifting step of the model on its range. -/
private theorem liftPass97_model {N : Nat} (cq : Int64) (hc1 : -2147483647 ≤ cq.toInt)
    (hc2 : cq.toInt ≤ 2147483647) (p : Int) (c : Rat) (off n : Nat) (hN : off + n ≤ N)
    (hn : 2 ≤ n) (b : Buf N) (ok : Bool) (i0 : Int) (st : Nat) (hst : st < 2)
    (hpst : (i0 + st) % 2 = p) (f : Int → Int) (hf : Sym i0 ((n : Int) - 1) f)
    (hb : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = f (i0 + k))
    (hok : (liftPass97 cq off n hN hn b st ok).2 = true) :
    ∀ k (hk : k < n), ((liftPass97 cq off n hN hn b st ok).1.get (off + k) (by omega)).toInt =
      (QStep.lifting p c cq.toInt).apply f (i0 + k) := by
  intro k hk
  rw [liftPass97_spec cq hc1 hc2 off n hN hn (fun m => f (i0 + m)) b st ok (by
    intro m hm
    rw [hb m hm]
    have : ¬ (m % 2 = st % 2 ∧ m < st) := by omega
    simp only [this, ↓reduceIte]) hok k hk]
  simp only [QStep.apply]
  by_cases hk2 : k % 2 = st % 2
  · have : (i0 + (k : Int)) % 2 = p := by omega
    simp only [hk2, this, ↓reduceIte, passVal97]
    rw [sym_left hf k hk, sym_right hf hn k hk]
  · have : ¬ (i0 + (k : Int)) % 2 = p := by omega
    simp only [hk2, this, ↓reduceIte]

/-- The scaling pass computes the fixed-point scaling step of the model on its range. -/
private theorem scalePass97_model {N : Nat} (qe qo : Int64) (he1 : -2147483647 ≤ qe.toInt)
    (he2 : qe.toInt ≤ 2147483647) (ho1 : -2147483647 ≤ qo.toInt) (ho2 : qo.toInt ≤ 2147483647)
    (ce co : Rat) (par off n : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool) (i0 : Int)
    (hpar : i0 % 2 = (par % 2 : Nat)) (f : Int → Int)
    (hb : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = f (i0 + k))
    (hok : (scalePass97 qe qo par off n hN b 0 ok).2 = true) :
    ∀ k (hk : k < n), ((scalePass97 qe qo par off n hN b 0 ok).1.get (off + k) (by omega)).toInt =
      (QStep.scaling ce co qe.toInt qo.toInt).apply f (i0 + k) := by
  intro k hk
  rw [scalePass97_spec qe qo he1 he2 ho1 ho2 par off n hN (fun m => f (i0 + m)) b 0 ok (by
    intro m hm
    rw [hb m hm]
    simp only [Nat.not_lt_zero, ↓reduceIte]) hok k hk]
  simp only [QStep.apply, scaleVal97]
  by_cases h : (par + k) % 2 = 0
  · have : (i0 + (k : Int)) % 2 = 0 := by omega
    simp only [h, this, ↓reduceIte]
  · have : ¬ (i0 + (k : Int)) % 2 = 0 := by omega
    simp only [h, this, ↓reduceIte]

/-- A symmetric signal whose values on the range are `Int32` cells is bounded by `2^31`
everywhere. -/
private theorem cells_bound {N : Nat} (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n) (b : Buf N)
    (i0 : Int) (f : Int → Int) (hf : Sym i0 ((n : Int) - 1) f)
    (hb : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = f (i0 + k)) :
    ∀ j, ((f j : Int) : Rat).abs ≤ M32 := by
  intro j
  have hl : i0 + 2 ≤ i0 + (n : Int) := by omega
  have hf' : Sym i0 (i0 + (n : Int) - i0 - 1) f := by
    rw [show i0 + (n : Int) - i0 - 1 = (n : Int) - 1 by omega]; exact hf
  rw [← JPEG2000.Spec.DWT53.sym_pse hl hf' j]
  have hm := pse_mem hl j
  have e : pse i0 (i0 + n) j = i0 + ((pse i0 (i0 + n) j - i0).toNat : Nat) := by omega
  rw [e, ← hb _ (by omega)]
  generalize b.get _ _ = v
  have h1 := v.toInt_lt; have h2 := v.le_toInt
  have h1' := Rat.intCast_lt_intCast.mpr h1
  have h2' := Rat.intCast_le_intCast.mpr h2
  simp only [M32]
  apply abs_le_iff.mpr
  constructor <;> grind

/-- **Reference kernel = model.** If `lift1d97Ref` keeps its flag, every cell holds exactly the
fixed-point model `qsr1d` of the input cells (every length, offset and start parity), and
no intermediate value of the model exceeds `2^31` (`Ok1d`). -/
theorem lift1d97Ref_eq {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool)
    (i0 : Int) (hpar : i0 % 2 = (par % 2 : Nat)) (y : Int → Int)
    (hy : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = y (i0 + k))
    (hok : (lift1d97Ref off n par hN b ok).2 = true) :
    (∀ k (hk : k < n), ((lift1d97Ref off n par hN b ok).1.get (off + k) (by omega)).toInt =
      qsr1d i0 (i0 + n) y (i0 + k)) ∧ Ok1d i0 (i0 + n) y := by
  by_cases hn : 2 ≤ n
  · simp only [lift1d97Ref, hn, ↓reduceDIte] at hok ⊢
    have hl : i0 + 2 ≤ i0 + (n : Int) := by omega
    let f0 := qext i0 (i0 + n) y
    have hS0 : Sym i0 ((n : Int) - 1) f0 := by
      have := JPEG2000.Spec.DWT53.ext_sym hl y
      rw [show i0 + (n : Int) - i0 - 1 = (n : Int) - 1 by omega] at this
      exact this
    have hb0 : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = f0 (i0 + k) := by
      intro k hk
      rw [hy k hk]; simp only [f0, qext]; rw [pse_id (by omega) (by omega)]
    let qS := QStep.scaling K (1 / K) kQ invKQ
    let qD := QStep.lifting 0 (-delta) mDeltaQ
    let qG := QStep.lifting 1 (-gamma) mGammaQ
    let qB := QStep.lifting 0 (-beta) mBetaQ
    let qA := QStep.lifting 1 (-alpha) mAlphaQ
    let f1 := qS.apply f0
    let f2 := qD.apply f1
    let f3 := qG.apply f2
    let f4 := qB.apply f3
    have hS1 : Sym i0 ((n : Int) - 1) f1 := QStep.apply_sym _ hS0
    have hS2 : Sym i0 ((n : Int) - 1) f2 := QStep.apply_sym _ hS1
    have hS3 : Sym i0 ((n : Int) - 1) f3 := QStep.apply_sym _ hS2
    have hS4 : Sym i0 ((n : Int) - 1) f4 := QStep.apply_sym _ hS3
    -- the passes and their flags
    let s0 := scalePass97 kQ64 invKQ64 par off n hN b 0 ok
    let s1 := liftPass97 mDeltaQ64 off n hN hn s0.1 (par % 2) s0.2
    let s2 := liftPass97 mGammaQ64 off n hN hn s1.1 ((par + 1) % 2) s1.2
    let s3 := liftPass97 mBetaQ64 off n hN hn s2.1 (par % 2) s2.2
    have ok3 : s3.2 = true := liftPass97_ok _ _ _ _ _ _ _ _ hok
    have ok2 : s2.2 = true := liftPass97_ok _ _ _ _ _ _ _ _ ok3
    have ok1 : s1.2 = true := liftPass97_ok _ _ _ _ _ _ _ _ ok2
    have ok0 : s0.2 = true := liftPass97_ok _ _ _ _ _ _ _ _ ok1
    have hb1 : ∀ k (hk : k < n), (s0.1.get (off + k) (by omega)).toInt = f1 (i0 + k) :=
      scalePass97_model kQ64 invKQ64 (by decide) (by decide) (by decide) (by decide) K (1 / K)
        par off n hN b ok i0 hpar f0 hb0 ok0
    have hb2 : ∀ k (hk : k < n), (s1.1.get (off + k) (by omega)).toInt = f2 (i0 + k) :=
      liftPass97_model mDeltaQ64 (by decide) (by decide) 0 (-delta) off n hN hn s0.1 s0.2 i0
        (par % 2) (by omega) (by omega) f1 hS1 hb1 ok1
    have hb3 : ∀ k (hk : k < n), (s2.1.get (off + k) (by omega)).toInt = f3 (i0 + k) :=
      liftPass97_model mGammaQ64 (by decide) (by decide) 1 (-gamma) off n hN hn s1.1 s1.2 i0
        ((par + 1) % 2) (by omega) (by omega) f2 hS2 hb2 ok2
    have hb4 : ∀ k (hk : k < n), (s3.1.get (off + k) (by omega)).toInt = f4 (i0 + k) :=
      liftPass97_model mBetaQ64 (by decide) (by decide) 0 (-beta) off n hN hn s2.1 s2.2 i0
        (par % 2) (by omega) (by omega) f3 hS3 hb3 ok3
    have hb5 := liftPass97_model mAlphaQ64 (by decide) (by decide) 1 (-alpha) off n hN hn s3.1
      s3.2 i0 ((par + 1) % 2) (by omega) (by omega) f4 hS4 hb4 hok
    constructor
    · intro k hk
      rw [hb5 k hk]
      simp only [qsr1d, show ¬ i0 + (n : Int) ≤ i0 by omega,
        show ¬ i0 + (n : Int) = i0 + 1 by omega, ↓reduceIte]
      rfl
    · intro _
      exact ⟨cells_bound off n hN hn b i0 f0 hS0 hb0,
        cells_bound off n hN hn s0.1 i0 f1 hS1 hb1,
        cells_bound off n hN hn s1.1 i0 f2 hS2 hb2,
        cells_bound off n hN hn s2.1 i0 f3 hS3 hb3,
        cells_bound off n hN hn s3.1 i0 f4 hS4 hb4, trivial⟩
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    intro k hk
    have hn' : n = 1 := by omega
    subst hn'
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [qsr1d,
      show i0 + ((1 : Nat) : Int) = i0 + 1 by omega, ↓reduceIte]
    simp only [lift1d97Ref, show ¬ 2 ≤ 1 by omega, ↓reduceDIte]
    have hy0 := hy 0 (by omega)
    simp only [Nat.add_zero] at hy0
    simp only [Nat.add_zero]
    by_cases hp : par % 2 = 1
    · have : ¬ i0 % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, this, JPEG2000.DWT53.Buf.get_set]
      rw [shr1_32, hy0]
      simp only [show ¬ i0 + 1 ≤ i0 by omega, ↓reduceIte]
    · have : i0 % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, this]
      rw [hy0]
      simp only [show ¬ i0 + 1 ≤ i0 by omega, ↓reduceIte]

/-! ### The unboxed-line kernel equals the reference kernel -/

/-- A pass of `liftPass97` leaves the cells outside its range unchanged. -/
theorem liftPass97_get_frame {N : Nat} (cq : Int64) (off n : Nat) (hN : off + n ≤ N)
    (hn : 2 ≤ n) (b : Buf N) (i : Nat) (ok : Bool) (j : Nat) (hj : j < N)
    (hout : j < off ∨ off + n ≤ j) :
    (liftPass97 cq off n hN hn b i ok).1.get j hj = b.get j hj := by
  rw [liftPass97]
  split
  · rw [liftPass97_get_frame cq off n hN hn _ (i + 2) _ j hj hout, JPEG2000.DWT53.Buf.get_set]
    simp only [show ¬ off + i = j by omega, ↓reduceIte]
  · rfl
termination_by n - i

/-- A pass of `scalePass97` leaves the cells outside its range unchanged. -/
theorem scalePass97_get_frame {N : Nat} (qe qo : Int64) (par off n : Nat) (hN : off + n ≤ N)
    (b : Buf N) (i : Nat) (ok : Bool) (j : Nat) (hj : j < N) (hout : j < off ∨ off + n ≤ j) :
    (scalePass97 qe qo par off n hN b i ok).1.get j hj = b.get j hj := by
  rw [scalePass97]
  split
  · rw [scalePass97_get_frame qe qo par off n hN _ (i + 1) _ j hj hout, JPEG2000.DWT53.Buf.get_set]
    simp only [show ¬ off + i = j by omega, ↓reduceIte]
  · rfl
termination_by n - i

/-- `liftLine` simulates `liftPass97` on a line holding the buffer's range: same flag and the
same cells. -/
theorem liftLine_sim {N : Nat} (cq : Int64) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (v : Vector Int32 n) (hv : ∀ k (hk : k < n), v[k] = b.get (off + k) (by omega))
    (i : Nat) (ok : Bool) :
    (liftLine cq n hn v i ok).2 = (liftPass97 cq off n hN hn b i ok).2 ∧
    ∀ k (hk : k < n), (liftLine cq n hn v i ok).1[k] =
      (liftPass97 cq off n hN hn b i ok).1.get (off + k) (by omega) := by
  rw [liftLine, liftPass97]
  split
  · rename_i hi
    have hl : lnb i < n := by unfold lnb; split <;> omega
    have hr : rnb n i < n := by unfold rnb; split <;> omega
    simp only [hv i hi, hv (lnb i) hl, hv (rnb n i) hr]
    apply liftLine_sim
    intro k hk
    rw [Vector.getElem_set, JPEG2000.DWT53.Buf.get_set]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]
    · simp only [h, show ¬ off + i = off + k by omega, ↓reduceIte, hv k hk]
  · exact ⟨rfl, hv⟩
termination_by n - i

/-- `scaleLine` simulates `scalePass97` on a line holding the buffer's range. -/
theorem scaleLine_sim {N : Nat} (qe qo : Int64) (par off n : Nat) (hN : off + n ≤ N)
    (b : Buf N) (v : Vector Int32 n) (hv : ∀ k (hk : k < n), v[k] = b.get (off + k) (by omega))
    (i : Nat) (ok : Bool) :
    (scaleLine qe qo par n v i ok).2 = (scalePass97 qe qo par off n hN b i ok).2 ∧
    ∀ k (hk : k < n), (scaleLine qe qo par n v i ok).1[k] =
      (scalePass97 qe qo par off n hN b i ok).1.get (off + k) (by omega) := by
  rw [scaleLine, scalePass97]
  split
  · rename_i hi
    simp only [hv i hi]
    apply scaleLine_sim
    intro k hk
    rw [Vector.getElem_set, JPEG2000.DWT53.Buf.get_set]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]
    · simp only [h, show ¬ off + i = off + k by omega, ↓reduceIte, hv k hk]
  · exact ⟨rfl, hv⟩
termination_by n - i

/-- What `loadLine` leaves in each position of the line. -/
theorem loadLine_get {N : Nat} (off n : Nat) (hN : off + n ≤ N) (b : Buf N) (v : Vector Int32 n)
    (i : Nat) : ∀ k (hk : k < n), (loadLine off n hN b v i)[k] =
      if k < i then v[k] else b.get (off + k) (by omega) := by
  rw [loadLine]
  split
  · rename_i hi
    intro k hk
    rw [loadLine_get off n hN b _ (i + 1) k hk, Vector.getElem_set]
    by_cases h1 : k < i
    · simp only [show k < i + 1 by omega, show i ≠ k by omega, h1, ↓reduceIte]
    · by_cases h2 : k = i
      · subst h2; simp only [Nat.lt_add_one, ↓reduceIte, h1]
      · simp only [show ¬ k < i + 1 by omega, h1, ↓reduceIte]
  · intro k hk
    simp only [show k < i by omega, ↓reduceIte]
termination_by n - i

/-- What `storeLine` leaves in each cell of the buffer. -/
theorem storeLine_get {N : Nat} (off n : Nat) (hN : off + n ≤ N) (v : Vector Int32 n) (b : Buf N)
    (i : Nat) : ∀ j (hj : j < N), (storeLine off n hN v b i).get j hj =
      if h : off + i ≤ j ∧ j < off + n then v[j - off] else b.get j hj := by
  rw [storeLine]
  split
  · rename_i hi
    intro j hj
    rw [storeLine_get off n hN v _ (i + 1) j hj, JPEG2000.DWT53.Buf.get_set]
    by_cases h1 : j = off + i
    · subst h1
      rw [dite_eq_right_of_eq_false (eq_false (show ¬ (off + (i + 1) ≤ off + i ∧ off + i < off + n) by omega)),
        dite_eq_left_of_eq_true (eq_true (show off + i ≤ off + i ∧ off + i < off + n by omega))]
      simp only [↓reduceIte, Nat.add_sub_cancel_left]
    · simp only [show off + i ≠ j by omega, ↓reduceIte]
      by_cases h2 : off + i ≤ j ∧ j < off + n
      · rw [dite_eq_left_of_eq_true (eq_true h2),
          dite_eq_left_of_eq_true (eq_true (show off + (i + 1) ≤ j ∧ j < off + n by omega))]
      · rw [dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_right_of_eq_false (eq_false (show ¬ (off + (i + 1) ≤ j ∧ j < off + n) by omega))]
  · intro j hj
    simp only [show ¬ (off + i ≤ j ∧ j < off + n) by omega, ↓reduceDIte]
termination_by n - i

/-- **The production kernel is the reference kernel.** `lift1d97` and `lift1d97Ref` return
the same flag and the same value in every cell of the buffer. -/
theorem lift1d97_agree {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool) :
    (lift1d97 off n par hN b ok).2 = (lift1d97Ref off n par hN b ok).2 ∧
    ∀ j (hj : j < N), (lift1d97 off n par hN b ok).1.get j hj =
      (lift1d97Ref off n par hN b ok).1.get j hj := by
  by_cases hn : 2 ≤ n
  · simp only [lift1d97, kernel97, lift1d97Ref, hn, ↓reduceDIte]
    generalize hv : loadLine off n hN b (Vector.replicate n 0) 0 = v
    have h0 : ∀ k (hk : k < n), v[k] = b.get (off + k) (by omega) := by
      intro k hk; rw [← hv, loadLine_get]; simp
    obtain ⟨f0, c0⟩ := scaleLine_sim kQ64 invKQ64 par off n hN b v h0 0 ok
    generalize scaleLine kQ64 invKQ64 par n v 0 ok = t0 at f0 c0 ⊢
    generalize hu0 : scalePass97 kQ64 invKQ64 par off n hN b 0 ok = u0 at f0 c0 ⊢
    rw [f0]
    obtain ⟨f1, c1⟩ := liftLine_sim mDeltaQ64 off n hN hn u0.1 t0.1 c0 (par % 2) u0.2
    generalize liftLine mDeltaQ64 n hn t0.1 (par % 2) u0.2 = t1 at f1 c1 ⊢
    generalize hu1 : liftPass97 mDeltaQ64 off n hN hn u0.1 (par % 2) u0.2 = u1 at f1 c1 ⊢
    rw [f1]
    obtain ⟨f2, c2⟩ := liftLine_sim mGammaQ64 off n hN hn u1.1 t1.1 c1 ((par + 1) % 2) u1.2
    generalize liftLine mGammaQ64 n hn t1.1 ((par + 1) % 2) u1.2 = t2 at f2 c2 ⊢
    generalize hu2 : liftPass97 mGammaQ64 off n hN hn u1.1 ((par + 1) % 2) u1.2 = u2 at f2 c2 ⊢
    rw [f2]
    obtain ⟨f3, c3⟩ := liftLine_sim mBetaQ64 off n hN hn u2.1 t2.1 c2 (par % 2) u2.2
    generalize liftLine mBetaQ64 n hn t2.1 (par % 2) u2.2 = t3 at f3 c3 ⊢
    generalize hu3 : liftPass97 mBetaQ64 off n hN hn u2.1 (par % 2) u2.2 = u3 at f3 c3 ⊢
    rw [f3]
    obtain ⟨f4, c4⟩ := liftLine_sim mAlphaQ64 off n hN hn u3.1 t3.1 c3 ((par + 1) % 2) u3.2
    generalize liftLine mAlphaQ64 n hn t3.1 ((par + 1) % 2) u3.2 = t4 at f4 c4 ⊢
    generalize hu4 : liftPass97 mAlphaQ64 off n hN hn u3.1 ((par + 1) % 2) u3.2 = u4 at f4 c4 ⊢
    refine ⟨f4, fun j hj => ?_⟩
    rw [storeLine_get]
    split
    · rename_i h
      rw [c4 (j - off) (by omega)]
      simp only [show off + (j - off) = j by omega]
    · have hout : j < off ∨ off + n ≤ j := by omega
      rw [← hu4, liftPass97_get_frame _ _ _ _ _ _ _ _ _ _ hout, ← hu3,
        liftPass97_get_frame _ _ _ _ _ _ _ _ _ _ hout, ← hu2,
        liftPass97_get_frame _ _ _ _ _ _ _ _ _ _ hout, ← hu1,
        liftPass97_get_frame _ _ _ _ _ _ _ _ _ _ hout, ← hu0,
        scalePass97_get_frame _ _ _ _ _ _ _ _ _ _ _ hout]
  · have h0 : ∀ k (hk : k < n), (loadLine off n hN b (Vector.replicate n 0) 0)[k] =
        b.get (off + k) (by omega) := by
      intro k hk; rw [loadLine_get]; simp
    by_cases h1 : n = 1
    · subst h1
      simp only [lift1d97, kernel97, lift1d97Ref, hn, ↓reduceDIte]
      refine ⟨by split <;> rfl, fun j hj => ?_⟩
      rw [storeLine_get]
      by_cases hp : par % 2 = 1
      · simp only [hp, ↓reduceIte, JPEG2000.DWT53.Buf.get_set]
        by_cases hj' : off = j
        · subst hj'
          simp only [↓reduceIte, Nat.le_refl, Nat.lt_add_one, and_self, ↓reduceDIte, Nat.sub_self,
            Vector.getElem_set, h0 0 (by omega), Nat.add_zero]
        · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          simp only [hj', ↓reduceIte]
      · simp only [hp, ↓reduceIte]
        split
        · rename_i h; rw [h0 (j - off) (by omega)]; simp only [show off + (j - off) = j by omega]
        · rfl
    · have h0' : n = 0 := by omega
      subst h0'
      simp only [lift1d97, kernel97, lift1d97Ref, hn, h1, ↓reduceDIte]
      refine ⟨trivial, fun j hj => ?_⟩
      rw [storeLine_get, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- **Fast = model, 1-D kernel.** If `lift1d97` keeps its flag, every cell holds exactly the
fixed-point model `qsr1d` of the input cells (every length, offset and start parity), and
no intermediate value of the model exceeds `2^31` (`Ok1d`), so C8 (`qsr1d_err`) applies. -/
theorem lift1d97_eq {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool)
    (i0 : Int) (hpar : i0 % 2 = (par % 2 : Nat)) (y : Int → Int)
    (hy : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = y (i0 + k))
    (hok : (lift1d97 off n par hN b ok).2 = true) :
    (∀ k (hk : k < n), ((lift1d97 off n par hN b ok).1.get (off + k) (by omega)).toInt =
      qsr1d i0 (i0 + n) y (i0 + k)) ∧ Ok1d i0 (i0 + n) y := by
  obtain ⟨hf, hc⟩ := lift1d97_agree off n par hN b ok
  rw [hf] at hok
  obtain ⟨h1, h2⟩ := lift1d97Ref_eq off n par hN b ok i0 hpar y hy hok
  exact ⟨fun k hk => by rw [hc]; exact h1 k hk, h2⟩

end KernelProof

end JPEG2000.DWT97
