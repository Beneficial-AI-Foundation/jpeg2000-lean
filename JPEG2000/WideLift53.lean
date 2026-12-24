import JPEG2000.WideLift
import JPEG2000.WideReversible

/-!
# Word-sized lifting for the wide inverse 5/3 (Plan.md §§3, 5.1, 5.4, 6; T.800 F.3, F-5, F-6)

`WideReversible.synthesize` keeps every sample as an `Int`, which allocates once a value leaves the
32-bit range, and calls a closure per read. This file runs the same transform on the 64-bit cells
of `WideLift` (task 9.19): its storage, range checks, interleaving and sweeps, with the two 5/3
lifting steps as cell kernels.

A cell holds the sample `x` as `x + 2^62`, so the wrapped sum of two neighbour cells holds their
sum with bias `2^63`, and a logical shift of it is the floor division of F-5 and F-6. One pass
multiplies the largest magnitude by at most 2.5, far below the factor 32 that `WideLift` allows
between two checks. `synth53_spec` states that a result equals the reference sample by sample.
-/

namespace JPEG2000.WideLift53

open Header (Rect)
open DWT53 (halfRect srcIdx passVal lnb rnb)
open WideLift
open WideReversible (lift raster)

/-- F-5 on a low-pass cell `c`: subtract `⌊(l + r + 2) / 4⌋`; `s` is the sum of the neighbour cells. -/
@[inline] def undoUpdate (c s : UInt64) : UInt64 := c + 2305843009213693952 - (s + 2) / 4

/-- F-6 on a high-pass cell `c`: add `⌊(l + r) / 2⌋`. -/
@[inline] def undoPredict (c s : UInt64) : UInt64 := c + s / 2 - 4611686018427387904

private theorem undoUpdate_computes : Computes undoUpdate (fun x v => x - (v + 2) / 4)
    72057594037927936 144115188075855872 := by
  intro c s x v h hs m m'
  unfold Holds HoldsSum Mag at *
  refine ⟨?_, by constructor <;> dsimp only <;> omega⟩
  unfold undoUpdate
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

private theorem undoPredict_computes : Computes undoPredict (fun x v => x + v / 2)
    144115188075855872 2305843009213693952 := by
  intro c s x v h hs m m'
  unfold Holds HoldsSum Mag at *
  refine ⟨?_, by constructor <;> dsimp only <;> omega⟩
  unfold undoPredict
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

/-- The horizontal pass over `h` rows of length `w`. -/
@[noinline] def filterH (x0 w h : Nat) (a : Array Nat) : Array Nat :=
  let e := x0 % 2
  sweepH undoPredict (1 - e) w h 0 (sweepH undoUpdate e w h 0 a)

/-- The vertical pass over `w` columns of length `h`. -/
@[noinline] def filterV (y0 w h : Nat) (a : Array Nat) : Array Nat :=
  let e := y0 % 2
  let c := (h + 1) / 2
  sweepV undoPredict w h c (1 - e) (sweepV undoUpdate w h c e a)

private theorem lift_one : Singleton lift := by
  intro i0 n x k h
  unfold lift
  rw [ite_eq_left h]

/-- The two sweeps of an axis are the reference line. -/
private theorem two {idx : Nat → Nat → Nat} {cnt n i0 : Nat} {a a1 a2 : Array Nat}
    {L : Nat → Nat → Int} (hn : 2 ≤ n)
    (s1 : Swept idx cnt n undoUpdate (i0 % 2) a a1)
    (s2 : Swept idx cnt n undoPredict (1 - i0 % 2) a1 a2)
    (h : Lines idx cnt n 72057594037927936 a L) :
    Lines idx cnt n 2305843009213693952 a2 fun u => lift i0 n (L u) := by
  have r := sweep_lines hn s2 undoPredict_computes (by decide) (by decide)
    (sweep_lines hn s1 undoUpdate_computes (by decide) (by decide) h)
  intro u k hu hk
  have q := r u k hu hk
  dsimp only at q ⊢
  have even (j : Nat) : (if j % 2 = i0 % 2 then L u j - (L u (lnb j) + L u (rnb n j) + 2) / 4
      else L u j) = if (i0 + j) % 2 = 0 then passVal true n (L u) j else L u j := by
    by_cases c : j % 2 = i0 % 2
    · rw [ite_eq_left c, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  simp only [even] at q
  unfold lift
  rw [ite_eq_right (by omega)]
  dsimp only
  by_cases c : (i0 + k) % 2 = 0
  · rw [ite_eq_right (show ¬ k % 2 = 1 - i0 % 2 by omega), ite_eq_left c] at q
    rw [ite_eq_left c, ite_eq_left c]
    exact q
  · rw [ite_eq_left (show k % 2 = 1 - i0 % 2 by omega), ite_eq_right c] at q
    rw [ite_eq_right c]
    unfold passVal at q ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, c] at q ⊢
    exact q

private theorem lift_passH : PassH filterH lift := by
  intro x0 w h a L hw hs H
  unfold filterH
  dsimp only
  have s1 := sweepH_swept undoUpdate (x0 % 2) w h a hw (by omega) hs
  have s2 := sweepH_swept undoPredict (1 - x0 % 2) w h _ hw (by omega) (s1.size.trans hs)
  exact ⟨s2.size.trans (s1.size.trans hs), two hw s1 s2 H⟩

private theorem lift_passV : PassV filterV lift := by
  intro y0 w h a L hh hs H
  unfold filterV
  dsimp only
  have s1 := sweepV_swept undoUpdate (y0 % 2) w h a hh (by omega) hs
  have s2 := sweepV_swept undoPredict (1 - y0 % 2) w h _ hh (by omega) (s1.size.trans hs)
  exact ⟨s2.size.trans (s1.size.trans hs), two hh s1 s2 H⟩

/-- Horizontal 5/3 synthesis; `none` when a sample leaves the checked range. -/
@[noinline] def axisH (x0 w h : Nat) (a : Array Nat) : Option (Array Nat) :=
  axisWith filterH x0 w w h a

/-- Vertical 5/3 synthesis; `none` when a sample leaves the checked range. -/
@[noinline] def axisV (y0 w h : Nat) (a : Array Nat) : Option (Array Nat) :=
  axisWith filterV y0 h w h a

/-! ## The reference, cell by cell -/

private theorem raster_getD (w h : Nat) (f : Nat → Nat → Int) (y x : Nat) (hy : y < h) (hx : x < w) :
    (raster w h f).getD (y * w + x) 0 = f x y := by
  have m := Nat.mul_le_mul_right w (show y + 1 ≤ h by omega)
  rw [Nat.succ_mul] at m
  unfold raster
  rw [← Array.getElem_eq_getD (h := by simp only [Array.size_ofFn, Nat.mul_comm w h]; omega),
    Array.getElem_ofFn]
  dsimp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem passVal_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) (upd : Bool)
    (k : Nat) (hn : 2 ≤ n) (hk : k < n) : passVal upd n f k = passVal upd n g k := by
  have l : lnb k < n := by unfold lnb; split <;> omega
  have r : rnb n k < n := by unfold rnb; split <;> omega
  unfold passVal
  rw [h k hk, h _ l, h _ r]

private theorem lift_congr {a n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) (k : Nat)
    (hk : k < n) : lift a n f k = lift a n g k := by
  unfold lift
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn, ite_eq_left hn, h k hk]
  · have e (j : Nat) (hj : j < n) : (if (a + j) % 2 = 0 then passVal true n f j else f j) =
        if (a + j) % 2 = 0 then passVal true n g j else g j := by
      rw [passVal_congr h true j (by omega) hj, h j hj]
    rw [ite_eq_right hn, ite_eq_right hn]
    dsimp only
    rw [e k hk, passVal_congr e false k (by omega) hk]

/-- `synthValWith lift` is the reference synthesis. -/
theorem synthesize_val (p : Array Int) (stride : Nat) (n : Nat) :
    ∀ (r : Rect) (y x : Nat), y < r.height → x < r.width →
      (WideReversible.synthesize p stride r n).getD (y * r.width + x) 0 =
        synthValWith lift (fun i => p.getD i 0) stride r n y x := by
  induction n with
  | zero => intro r y x hy hx; exact raster_getD _ _ _ y x hy hx
  | succ n ih =>
    intro r y x hy hx
    unfold WideReversible.synthesize synthValWith
    dsimp only
    rw [raster_getD _ _ _ y x hy hx]
    refine lift_congr (fun k hk => ?_) y hy
    rw [raster_getD _ _ _ k x hk hx]
    refine lift_congr (fun j hj => ?_) x hx
    by_cases c : (r.x0 + j) % 2 = 0 ∧ (r.y0 + k) % 2 = 0
    · rw [ite_eq_left c, ite_eq_left c]
      exact ih _ _ _ (low_lt rfl hk c.2) (low_lt rfl hj c.1)
    · rw [ite_eq_right c, ite_eq_right c]

/-- The reference has one sample per coordinate. -/
theorem synthesize_size (p : Array Int) (stride : Nat) (r : Rect) (n : Nat) :
    (WideReversible.synthesize p stride r n).size = r.width * r.height := by
  cases n <;> simp [WideReversible.synthesize, raster]

/-- `WideReversible.synthesize` in cells: `none` when a coefficient or an intermediate sample is
outside `[-2^56, 2^56]`. -/
def synth53 (p : Array Int) (stride : Nat) (r : Rect) (n : Nat) : Option (Array Nat) :=
  match pack (-72057594037927936) 72057594037927936 p with
  | none => none
  | some q => synthWith axisH axisV q stride r n

/-- The cells of a successful `synth53` read back as the reference samples. -/
theorem synth53_spec {p : Array Int} {stride : Nat} {r : Rect} {n : Nat} {a : Array Nat}
    (h : synth53 p stride r n = some a) : a.size = r.width * r.height ∧ ∀ i, i < r.width * r.height →
      decode (a.getD i 0) = (WideReversible.synthesize p stride r n).getD i 0 := by
  unfold synth53 at h
  split at h
  · exact absurd h (by simp)
  rename_i q hq
  have R := synthWith_spec (axH := axisH) (axV := axisV) (line := lift)
    (fun H e => axisWith_rows lift_one lift_passH H e)
    (fun H e => axisWith_cols lift_one lift_passV H e) q (fun i => p.getD i 0) stride
    (pack_spec (by decide) (by decide) hq) n r a h
  refine ⟨R.size.trans (Nat.mul_comm ..), fun i hi => ?_⟩
  have hw : 0 < r.width := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at hi; omega
  have hy : i / r.width < r.height := Nat.div_lt_of_lt_mul hi
  have hx := Nat.mod_lt i hw
  have c := R.cell _ _ hy hx
  rw [← synthesize_val p stride n r _ _ hy hx, Nat.div_add_mod' i r.width] at c
  exact decode_eq c.1 c.2

end JPEG2000.WideLift53
