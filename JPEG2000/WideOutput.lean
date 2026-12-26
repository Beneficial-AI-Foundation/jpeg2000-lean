import JPEG2000.WidePlane
import JPEG2000.WideWord

/-!
# Wide native tile output (Plan.md §§4, 5.4, 7; T.800 B-12, B-14 and G.1)

Reconstruct directly into the checked component plane on its own (possibly
reduced) grid. The source accessor reads post-MCT integers with a component-wide
binary scale. Zero fractional bits covers the reversible path. Exact arithmetic
allows out-of-range coefficients to be shifted and clamped before narrowing. Compiled code does
this in 64-bit words where the scale permits (`prepareFast`).
-/

namespace JPEG2000.WideOutput

open Bytes Spec.MCT

/-- A prepared component reconstruction kernel whose samples fit its native plane. -/
structure Kernel (r : NativeSampleRange) where
  /-- Convert one centred, possibly fractional sample to its final integer value. -/
  sample : Int → {v : Int // r.lo ≤ v ∧ v ≤ r.hi}

/-- Prepare a component's G.1 shift, clamp and final rounding. The offset, scale
and half unit are shared by all samples. -/
def prepare (r : NativeSampleRange) (F : Nat) : Kernel r :=
  let off := dcOffset r.signed r.depth
  let finish := fun (x : Int) =>
    Subtype.mk (clamp r.lo r.hi (x + off)) (clamp_mem _ _ _ (by
      rw [r.lo_eq, r.hi_eq]; exact sampleMin_le_max _ _ r.valid.1))
  if F = 0 then ⟨finish⟩ else
    let scale := (2 : Int) ^ F
    let half := scale / 2
    ⟨fun z => finish ((z + half) / scale)⟩

/-! ### Fixed-width samples (task 9.17)

`prepare` divides by `2^F` in arbitrary precision for every sample. When `F + depth ≤ 60`, a
sample outside `[-2^60, 2^60]` saturates by its sign, and the others are shifted and clamped
in 64-bit words. -/

/-- One sample of `prepare` for `F + depth ≤ 60` (`sampleWord_eq`). -/
@[inline] def sampleWord (r : NativeSampleRange) (F : Nat) (z : Int) : Int :=
  if decide (-1152921504606846976 ≤ z) && decide (z ≤ 1152921504606846976) then
    let f := F.toUInt64
    let half := ((1 : UInt64) <<< f) / 2
    let off := if r.signed then 0 else (1 : UInt64) <<< (r.depth - 1).toUInt64
    let v := (((WideWord.toWord z + 1152921504606846976 + half) >>> f) + off
      - (1152921504606846976 >>> f)).toInt64
    if v < r.lo.toInt64 then r.lo else if r.hi.toInt64 < v then r.hi else v.toInt
  else if 0 ≤ z then r.hi else r.lo

private theorem word_shiftRight (a : UInt64) (k : Nat) (hk : k < 64) :
    (a >>> k.toUInt64).toNat = a.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  congr 2
  show k % 2 ^ 64 % 64 = k
  omega

private theorem word_one_shift (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft]
  have e : k.toUInt64.toNat % 64 = k := by
    show k % 2 ^ 64 % 64 = k
    omega
  rw [e, Nat.shiftLeft_eq]
  show 1 * 2 ^ k % 2 ^ 64 = 2 ^ k
  rw [Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

/-- The arithmetic of `sampleWord` with `P = 2^F`, `Q = 2^(60-F)` and the range as variables. -/
private theorem sample_cases {lo hi z x off : Int} {P Q D : Nat} (hP : 0 < P)
    (hPQ : P * Q = 1152921504606846976) (hD : D ≤ Q) (hhi : hi < D) (hoff : 0 ≤ off)
    (hlo : -(D : Int) + off < lo) (hle : lo ≤ hi) (hx : x = (z + ((P / 2 : Nat) : Int)) / P) :
    (1152921504606846976 < z → clamp lo hi (x + off) = hi) ∧
    (z < -1152921504606846976 → clamp lo hi (x + off) = lo) := by
  have hP' : (0 : Int) < P := by omega
  have e : (P : Int) * Q = 1152921504606846976 := by rw [← Int.natCast_mul, hPQ]; rfl
  subst hx
  constructor <;> intro hz <;> unfold clamp
  · have : (Q : Int) ≤ (z + ((P / 2 : Nat) : Int)) / P :=
      (Int.le_ediv_iff_mul_le hP').mpr (by rw [Int.mul_comm]; omega)
    repeat' split
    all_goals omega
  · have : (z + ((P / 2 : Nat) : Int)) / P < -(Q : Int) + 1 :=
      (Int.ediv_lt_iff_lt_mul hP').mpr (by
        rw [Int.add_mul, Int.neg_mul, Int.mul_comm (Q : Int) P, e]; omega)
    repeat' split
    all_goals omega

/-- The shifted word of `sampleWord` is the rounded quotient plus the offset. -/
private theorem word_sample {z : Int} {F o : Nat} {off : UInt64} (hF : F < 60)
    (hPQ : 2 ^ F * 2 ^ (60 - F) = 1152921504606846976)
    (hz : -1152921504606846976 ≤ z ∧ z ≤ 1152921504606846976) (ho : o ≤ 1152921504606846976)
    (wo : off.toNat = o) :
    WideWord.ofWord ((WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2) >>>
      F.toUInt64 + off - 1152921504606846976 >>> F.toUInt64) =
      (z + ((2 ^ F / 2 : Nat) : Int)) / ((2 ^ F : Nat) : Int) + (o : Int) := by
  have hP : 0 < 2 ^ F := Nat.two_pow_pos F
  have hP60 : 2 ^ F ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
  have hQ : 2 ^ (60 - F) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by omega)
  have tz := WideWord.toWord_toNat z
  have hh : ((1 : UInt64) <<< F.toUInt64 / 2).toNat = 2 ^ F / 2 := by
    rw [UInt64.toNat_div, word_one_shift F (by omega)]; rfl
  have w0 : ((WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2).toNat : Int) =
      z + ((2 ^ F / 2 : Nat) : Int) + 1152921504606846976 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hh]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hP60 ⊢
    omega
  have le : ((WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2) >>>
      F.toUInt64).toNat ≤
      (WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2).toNat := by
    rw [word_shiftRight _ F (by omega)]; exact Nat.div_le_self _ _
  have w1 := congrArg (Nat.cast (R := Int)) (word_shiftRight (WideWord.toWord z + 1152921504606846976 +
    (1 : UInt64) <<< F.toUInt64 / 2) F (by omega))
  have w2 : ((1152921504606846976 : UInt64) >>> F.toUInt64).toNat = 2 ^ (60 - F) := by
    rw [word_shiftRight _ F (by omega)]
    show 1152921504606846976 / 2 ^ F = _
    rw [← hPQ, Nat.mul_div_cancel_left _ hP]
  have e : ((2 ^ F : Nat) : Int) * ((2 ^ (60 - F) : Nat) : Int) = 1152921504606846976 := by
    rw [← Int.natCast_mul, hPQ]; rfl
  rw [Int.natCast_ediv, w0, ← e, Int.add_mul_ediv_left _ _ (by omega)] at w1
  generalize (WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2) >>>
    F.toUInt64 = A at w1 le ⊢
  generalize (1152921504606846976 : UInt64) >>> F.toUInt64 = B at w2 ⊢
  generalize (z + ((2 ^ F / 2 : Nat) : Int)) / ((2 ^ F : Nat) : Int) = X at w1 ⊢
  generalize 2 ^ (60 - F) = Q at *
  refine WideWord.ofWord_eq ?_ ?_ ?_
  · rw [UInt64.toNat_sub, UInt64.toNat_add, w2, wo]; omega
  · omega
  · omega

private theorem sampleWord_eq (r : NativeSampleRange) (F : Nat) (h : F + r.depth ≤ 60) (z : Int) :
    sampleWord r F z =
      clamp r.lo r.hi ((z + ((2 ^ F / 2 : Nat) : Int)) / ((2 ^ F : Nat) : Int) +
        dcOffset r.signed r.depth) := by
  obtain ⟨d1, d2⟩ := r.valid
  have hP : 0 < 2 ^ F := Nat.two_pow_pos F
  have hPQ : 2 ^ F * 2 ^ (60 - F) = 1152921504606846976 := by
    rw [← Nat.pow_add, show F + (60 - F) = 60 by omega]
  have hD : 2 ^ r.depth ≤ 2 ^ (60 - F) := Nat.pow_le_pow_right (by decide) (by omega)
  have hE : 2 ^ r.depth = 2 * 2 ^ (r.depth - 1) := by
    rw [← Nat.pow_succ', show (r.depth - 1).succ = r.depth by omega]
  have hB : 2 ^ (r.depth - 1) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by omega)
  have hB' : 0 < 2 ^ (r.depth - 1) := Nat.two_pow_pos _
  have facts : ∃ o : Nat, dcOffset r.signed r.depth = o ∧ o ≤ 2 ^ 37 ∧
      (if r.signed then (0 : UInt64) else (1 : UInt64) <<< (r.depth - 1).toUInt64).toNat = o ∧
      r.hi < (2 ^ r.depth : Nat) ∧ -((2 ^ r.depth : Nat) : Int) + o < r.lo ∧ r.lo ≤ r.hi ∧
      -(2 ^ 38 : Nat) ≤ r.lo := by
    rw [r.lo_eq, r.hi_eq, hE]
    unfold dcOffset sampleMin sampleMax
    have p1 : (2 : Int) ^ (r.depth - 1) = ((2 ^ (r.depth - 1) : Nat) : Int) := by simp
    have p2 : (2 : Int) ^ r.depth = ((2 * 2 ^ (r.depth - 1) : Nat) : Int) := by rw [← hE]; simp
    rw [p1, p2]
    have ws := word_one_shift (r.depth - 1) (by omega)
    generalize 2 ^ (r.depth - 1) = B at *
    cases r.signed
    · exact ⟨B, rfl, hB, ws, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
    · exact ⟨0, rfl, by decide, rfl, by simp only [↓reduceIte]; omega⟩
  obtain ⟨o, eo, ho, wo, hhi, hlo, hle, hlo'⟩ := facts
  have cs := sample_cases (z := z) (x := _) (off := o) hP hPQ hD hhi (by omega) hlo hle rfl
  rw [eo]
  unfold sampleWord
  by_cases hz : -1152921504606846976 ≤ z ∧ z ≤ 1152921504606846976
  · have hz' : (decide (-1152921504606846976 ≤ z) && decide (z ≤ 1152921504606846976)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hz
    rw [hz']
    simp only [↓reduceIte]
    have hv := word_sample (F := F) (o := o) (by omega) hPQ hz (by omega) wo
    generalize ((WideWord.toWord z + 1152921504606846976 + (1 : UInt64) <<< F.toUInt64 / 2) >>>
      F.toUInt64 + (if r.signed then (0 : UInt64) else (1 : UInt64) <<< (r.depth - 1).toUInt64) -
      (1152921504606846976 : UInt64) >>> F.toUInt64) = v at hv ⊢
    generalize (z + ((2 ^ F / 2 : Nat) : Int)) / ((2 ^ F : Nat) : Int) + (o : Int) = x at hv ⊢
    have h1 : r.lo.toInt64.toInt = r.lo := Int64.toInt_ofInt_of_le (by omega) (by omega)
    have h2 : r.hi.toInt64.toInt = r.hi := Int64.toInt_ofInt_of_le (by omega) (by omega)
    have hv' : v.toInt64.toInt = x := hv
    unfold clamp
    simp only [Int64.lt_iff_toInt_lt, h1, h2, hv']
  · have hz' : (decide (-1152921504606846976 ≤ z) && decide (z ≤ 1152921504606846976)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
    rw [hz']
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases s : 0 ≤ z
    · rw [ite_eq_left s, cs.1 (by omega)]
    · rw [ite_eq_right s, cs.2 (by omega)]

/-- `prepare` in 64-bit words (equal by `prepare_eq_fast`). -/
def prepareFast (r : NativeSampleRange) (F : Nat) : Kernel r :=
  if h : F + r.depth ≤ 60 then
    ⟨fun z => ⟨sampleWord r F z, by
      rw [sampleWord_eq r F h]
      exact clamp_mem _ _ _ (by rw [r.lo_eq, r.hi_eq]; exact sampleMin_le_max _ _ r.valid.1)⟩⟩
  else prepare r F

/-- The compiled decoder runs `prepareFast`; it equals the reference on every input. -/
@[csimp] theorem prepare_eq_fast : @prepare = @prepareFast := by
  funext r F
  unfold prepareFast
  split
  · rename_i h
    unfold prepare
    dsimp only
    split
    · rename_i h0
      subst h0
      congr 1
      funext z
      apply Subtype.ext
      dsimp only
      rw [sampleWord_eq r 0 h]
      simp
    · congr 1
      funext z
      apply Subtype.ext
      dsimp only
      rw [sampleWord_eq r F h]
      simp
  · rfl

/-- Row-major destination of a tile's linear source index. -/
@[inline] def destIndex (dw w ox oy i : Nat) : Nat :=
  dw * (oy + i / w) + (ox + i % w)

/-- Translating any source cell in a contained rectangle gives a valid destination index. -/
theorem destIndex_lt {dw dh w h ox oy i : Nat}
    (hx : ox + w ≤ dw) (hy : oy + h ≤ dh) (hi : i < w * h) :
    destIndex dw w ox oy i < dw * dh := by
  have hw : 0 < w := by cases w <;> simp_all
  have hcol := Nat.mod_lt i hw
  have hrow := Nat.div_lt_of_lt_mul hi
  have hr : oy + i / w + 1 ≤ dh := by omega
  have := Nat.mul_le_mul_left dw hr
  rw [Nat.mul_succ] at this
  unfold destIndex
  omega

/-- Write the first `n` tile samples into the destination in reverse raster order.
Only the accumulator owns the destination buffer during this tail-recursive loop. -/
def blitCells {w h : Nat} (ox oy : Nat) (r : NativeSampleRange)
    (kernel : Kernel r) (read : Fin (w * h) → Int)
    (n : Nat) (hn : n ≤ w * h) (dst : WidePlane)
    (hx : ox + w ≤ dst.width) (hy : oy + h ≤ dst.height) (hr : dst.range = r) : WidePlane :=
  match n with
  | 0 => dst
  | k + 1 =>
    let hi : k < w * h := hn
    let v := kernel.sample (read ⟨k, hi⟩)
    let dst := dst.set (destIndex dst.width w ox oy k) v.val (destIndex_lt hx hy hi)
      (hr ▸ v.property)
    blitCells ox oy r kernel read k (Nat.le_of_lt hi) dst hx hy hr

/-- Reconstruct and place a tile-component into a native plane at a relative
component-grid offset. Check destination budgets and containment before reading
any source sample. No intermediate DC-shifted tile is allocated. -/
def blit (L : Limits) (loc : Location) (dst : WidePlane) (w h ox oy F : Nat)
    (read : Fin (w * h) → Int) : Except Error WidePlane := do
  let cells := dst.width * dst.height
  L.check loc .workSamples cells
  L.check loc .decodedBytes (cells * Header.bytesPerSample dst.range.depth)
  if fit : ox + w ≤ dst.width ∧ oy + h ≤ dst.height then
    let kernel := prepare dst.range F
    return blitCells ox oy dst.range kernel read (w * h) (Nat.le_refl _)
      dst fit.1 fit.2 rfl
  else
    throw (.malformed loc "wide tile-component outside the component plane")

end JPEG2000.WideOutput
