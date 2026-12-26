import Spec.Quant

/-!
# Spec: the ROI rule of T.800 H.1, literally, and the bounds it gives

Plan.md §4 (C8, C9), §5.1; T.800 (06/2019) H.1 (Equations H-1, H-2), E.1 (Equation E-1). Task 9.18.

`Spec.Quant.roiUnshift` works on magnitudes and last decoded planes. T.800 states the rule on the
sequence `MSB_1, …, MSB_Nb` of decoded magnitude bits. This file transcribes that rule and proves
the two equal (`roiUnshift_eq_H1`). Consequences:

* a conforming background coefficient, one below `2^Mb`, is unchanged
  (`Spec.Quant.roiUnshift_background`);
* after the unshift every magnitude is below `2^Mb`, for every shift (`roiUnshift_mag_lt`);
* the reversible reconstruction is below `2^Mb` (`dequantRev_lt`).
-/

namespace JPEG2000.Spec.RoiMaxShift

open JPEG2000.Spec.Quant
open JPEG2000.Spec.Tier1 (Coeff)

/-! ## H.1 as written -/

/-- `MSB_i` (`i = 1, 2, …`) of a magnitude coded in `planes` bit-planes. -/
def msbOf (planes mag i : Nat) : Bool := mag.testBit (planes - i)

/-- T.800 H.1, steps 2 to 4: from `Mb`, `s`, `Nb` and the bits `MSB_i`, the new `Nb` and bits. -/
def stepsH1 (Mb s Nb : Nat) (msb : Nat → Bool) : Nat × (Nat → Bool) :=
  if Nb < Mb then (Nb, msb)
  else if (List.range Mb).any (fun i => msb (i + 1)) then (Mb, msb)
  else (Nb - s, fun i => if i + s ≤ Nb then msb (i + s) else false)

/-- Equation E-1 without the sign: the sum of `MSB_i · 2^(Mb − i)` over `i = 1, …, Nb`. -/
def indexE1 (Mb : Nat) (msb : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => indexE1 Mb msb n + if msb (n + 1) then 2 ^ (Mb - (n + 1)) else 0

private theorem indexE1_eq (Mb x : Nat) (msb : Nat → Bool) (hx : x < 2 ^ Mb) :
    ∀ n, n ≤ Mb → (∀ i, 1 ≤ i → i ≤ n → msb i = x.testBit (Mb - i)) →
      indexE1 Mb msb n = x / 2 ^ (Mb - n) * 2 ^ (Mb - n)
  | 0, _, _ => by simp [indexE1, Nat.div_eq_of_lt hx]
  | n + 1, hn, h => by
    rw [indexE1, indexE1_eq Mb x msb hx n (by omega) (fun i h1 h2 => h i h1 (by omega)),
      h (n + 1) (by omega) (Nat.le_refl _), show Mb - n = Mb - (n + 1) + 1 by omega, Nat.testBit]
    generalize Mb - (n + 1) = k
    have e : x / 2 ^ (k + 1) = x / 2 ^ k / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [e, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.one_and_eq_mod_two]
    generalize x / 2 ^ k = q
    have split := Nat.div_add_mod q 2
    have key : q / 2 * (2 ^ k * 2) = 2 * (q / 2) * 2 ^ k := by
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm (q / 2) 2]
    rw [key]
    rcases Nat.mod_two_eq_zero_or_one q with r | r
    · simp only [r, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1; omega
    · simp only [r, show ((1 : Nat) != 0) = true by decide, ↓reduceIte]
      rw [← Nat.succ_mul]
      congr 1; omega

private theorem indexE1_exact (Mb x n : Nat) (msb : Nat → Bool) (hx : x < 2 ^ Mb) (hn : n ≤ Mb)
    (h : ∀ i, 1 ≤ i → i ≤ n → msb i = x.testBit (Mb - i)) (hd : 2 ^ (Mb - n) ∣ x) :
    indexE1 Mb msb n = x := by
  rw [indexE1_eq Mb x msb hx n hn h, Nat.div_mul_cancel hd]

private theorem zero_of_dvd {m k l : Nat} (h : m < 2 ^ k) (hd : 2 ^ l ∣ m) (hl : k ≤ l) : m = 0 :=
  Nat.eq_zero_of_dvd_of_lt hd (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl))

/-- **`roiUnshift` is H.1.** Take a coefficient of a block with `Mb + s` bit-planes whose bits below
the last decoded plane are zero (`Tier1Equiv.Base`), so `Nb = Mb + s − lsbPlane`. The index E-1
computes from the bits H.1 leaves is the magnitude of `roiUnshift`. If it is not zero, the new
`Nb` corresponds to the last plane of `roiUnshift` (a zero index reconstructs to zero anyway). -/
theorem roiUnshift_eq_H1 (Mb s : Nat) (c : Coeff) (hm : c.mag < 2 ^ (Mb + s))
    (hl : c.lsbPlane ≤ Mb + s) (hd : 2 ^ c.lsbPlane ∣ c.mag) :
    let h1 := stepsH1 Mb s (Mb + s - c.lsbPlane) (msbOf (Mb + s) c.mag)
    let u := roiUnshift Mb s c
    indexE1 Mb h1.2 h1.1 = u.mag ∧ (u.mag ≠ 0 → Mb - h1.1 = u.lsbPlane) := by
  have hshift : c.mag / 2 ^ s < 2 ^ Mb := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]; exact hm
  have hbits : ∀ i, 1 ≤ i → i ≤ Mb →
      msbOf (Mb + s) c.mag i = (c.mag / 2 ^ s).testBit (Mb - i) := by
    intro i _ hi
    rw [msbOf, Nat.testBit_div_two_pow]; congr 1; omega
  dsimp only
  unfold stepsH1 roiUnshift
  by_cases h2 : Mb + s - c.lsbPlane < Mb
  · -- step 2: the last decoded plane is above plane `s`
    simp only [h2, ↓reduceIte]
    have hs : s < c.lsbPlane := by omega
    have hd' : 2 ^ (c.lsbPlane - s) ∣ c.mag / 2 ^ s := by
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      rw [hk, show c.lsbPlane = c.lsbPlane - s + s by omega, Nat.pow_add, Nat.add_sub_cancel,
        Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
    have e := indexE1_exact Mb _ (Mb + s - c.lsbPlane) _ hshift (by omega)
      (fun i h1 h3 => hbits i h1 (by omega))
      (by rw [show Mb - (Mb + s - c.lsbPlane) = c.lsbPlane - s by omega]; exact hd')
    rw [e]
    split
    · exact ⟨rfl, fun _ => by dsimp only; omega⟩
    · rename_i hlt
      have : c.mag = 0 := zero_of_dvd (Nat.lt_of_not_le hlt) hd (by omega)
      simp [this]
  · simp only [h2, ↓reduceIte]
    by_cases h3 : 2 ^ s ≤ c.mag
    · -- step 3: one of the first `Mb` bits is set
      have any : (List.range Mb).any (fun i => msbOf (Mb + s) c.mag (i + 1)) = true := by
        have hne : c.mag / 2 ^ s ≠ 0 := Nat.ne_of_gt (Nat.div_pos h3 (Nat.two_pow_pos s))
        obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
        have hjM : j < Mb := by
          apply Classical.byContradiction
          intro hge
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hshift
            (Nat.pow_le_pow_right (by decide) (by omega)))] at hj
          cases hj
        rw [List.any_eq_true]
        refine ⟨Mb - 1 - j, List.mem_range.mpr (by omega), ?_⟩
        rw [hbits _ (by omega) (by omega), show Mb - (Mb - 1 - j + 1) = j by omega]
        exact hj
      simp only [any, h3, ↓reduceIte]
      exact ⟨indexE1_exact Mb _ Mb _ hshift (Nat.le_refl _) hbits (by simp),
        fun _ => by omega⟩
    · -- step 4: background
      have hz : c.mag / 2 ^ s = 0 := Nat.div_eq_of_lt (by omega)
      have none : (List.range Mb).any (fun i => msbOf (Mb + s) c.mag (i + 1)) = false := by
        rw [List.any_eq_false]
        intro i hi
        have := List.mem_range.mp hi
        rw [hbits _ (by omega) (by omega), hz, Nat.zero_testBit]
        decide
      simp only [none, h3, Bool.false_eq_true, ↓reduceIte]
      have hlow : c.mag % 2 ^ Mb < 2 ^ Mb := Nat.mod_lt _ (Nat.two_pow_pos _)
      by_cases hb : c.lsbPlane ≤ Mb
      · refine ⟨indexE1_exact Mb _ _ _ hlow (by omega) (fun i h1 h4 => ?_) ?_, fun _ => by omega⟩
        · rw [ite_eq_left (by omega : i + s ≤ Mb + s - c.lsbPlane), msbOf, Nat.testBit_mod_two_pow,
            show Mb + s - (i + s) = Mb - i by omega, decide_eq_true (by omega : Mb - i < Mb),
            Bool.true_and]
        · rw [show Mb - (Mb + s - c.lsbPlane - s) = c.lsbPlane by omega]
          exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hb)).mpr hd
      · have : c.mag % 2 ^ Mb = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)
        rw [this, show Mb + s - c.lsbPlane - s = 0 by omega]
        exact ⟨rfl, fun h => absurd rfl h⟩

/-! ## Bounds -/

/-- After the unshift a magnitude has at most `Mb` bits, whatever the shift. -/
theorem roiUnshift_mag_lt (Mb s : Nat) (c : Coeff) (hm : c.mag < 2 ^ (Mb + s)) :
    (roiUnshift Mb s c).mag < 2 ^ Mb := by
  unfold roiUnshift
  split
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]; exact hm
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The unshift leaves zero bits below the last plane of a nonzero magnitude. -/
theorem roiUnshift_dvd (Mb s : Nat) (c : Coeff) (hd : 2 ^ c.lsbPlane ∣ c.mag) :
    2 ^ (roiUnshift Mb s c).lsbPlane ∣ (roiUnshift Mb s c).mag := by
  unfold roiUnshift
  split
  · by_cases h : s ≤ c.lsbPlane
    · obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      dsimp only
      rw [hk]
      conv => lhs; rw [show c.lsbPlane = c.lsbPlane - s + s by omega, Nat.pow_add,
        Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
    · dsimp only
      rw [show c.lsbPlane - s = 0 by omega]; exact Nat.one_dvd _
  · dsimp only
    by_cases h : c.lsbPlane ≤ Mb
    · exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 h)).mpr hd
    · rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)]
      exact Nat.dvd_zero _

/-- The doubled midpoint `2·m + 2^l` of a nonzero magnitude `m < 2^Mb` with zero bits below plane
`l` is below `2^(Mb + 1)`. -/
theorem midpoint_lt {Mb m l : Nat} (hm : m < 2 ^ Mb) (hd : 2 ^ l ∣ m) (h0 : m ≠ 0) :
    2 * m + 2 ^ l < 2 ^ (Mb + 1) := by
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
  have hl : l ≤ Mb := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : Mb ≤ l)
    omega
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨j, hj⟩ := Nat.pow_dvd_pow 2 hl
  have hk : k < j := by rw [hj] at hm; exact Nat.lt_of_mul_lt_mul_left hm
  have step : 2 ^ l * (k + 1) ≤ 2 ^ Mb := by rw [hj]; exact Nat.mul_le_mul_left _ hk
  have pos := Nat.two_pow_pos l
  rw [Nat.pow_succ]
  rw [Nat.mul_add, Nat.mul_one] at step
  omega

/-- The reversible reconstruction of a Tier-1 coefficient stays below `2^Mb` in magnitude, for
every shift `s`: the ROI can no longer enlarge a coefficient. -/
theorem dequantRev_lt (Mb s : Nat) (c : Coeff) (hm : c.mag < 2 ^ (Mb + s))
    (hd : 2 ^ c.lsbPlane ∣ c.mag) : (dequantRev Mb s c).natAbs < 2 ^ Mb := by
  have h1 := roiUnshift_mag_lt Mb s c hm
  have h2 := roiUnshift_dvd Mb s c hd
  unfold dequantRev reconstructRev
  generalize roiUnshift Mb s c = u at h1 h2
  split
  · exact Nat.two_pow_pos _
  · rename_i h0
    have := midpoint_lt h1 h2 h0
    rw [Nat.pow_succ] at this
    dsimp only
    split <;> omega

end JPEG2000.Spec.RoiMaxShift
