import Spec.DWTPlane.Loops

/-!
# The 9/7 line loops equal the reference loops

Plan.md §4 (C8, C9), §5.2 "DWT", §6 item 5; T.800 Annex F.3 (`HOR_SR`, `VER_SR`, `1D_SR`).
Task 8.2b2.

`JPEG2000.DWT97.idwt97Fast` runs `levelLines`: each row and each column of a level is loaded
straight from the Mallat plane into an unboxed line, lifted by `kernel97` and stored back.
The proofs of `Spec.DWTPlane` are stated for the reference loops `DWT97.levels` (packed
scratch buffer, kernel `lift1d97`). This file proves that both loops return the same flag
and agree at every cell (`levelLines_sim`), whatever the reference scratch holds, and that
the line loops keep the plane's width (`levelLines_width`). Compiled code runs the equal
`DWT97.idwt97Word` (`DWT97.idwt97Fast_eq_word`, task 8.2i).
-/

namespace JPEG2000.Spec.DWTPlane

open JPEG2000 JPEG2000.Bytes
open JPEG2000.DWT53 (Buf loadRow storeRow loadCols storeCols srcIdx batch halfN halfN_le idx_lt)
open JPEG2000.DWT97 (kernel97 loadLine storeLine loadLine_get storeLine_get)

/-- Two buffers agree at every cell `yy·pw + xx` with `xx < pw`. -/
def Same {N : Nat} (pw : Nat) (A B : Buf N) : Prop :=
  ∀ yy xx, xx < pw → rd A (yy * pw + xx) = rd B (yy * pw + xx)

/-- Equal readings are equal cells. -/
theorem get_eq_of_rd {N M : Nat} (A : Buf N) (B : Buf M) (i j : Nat) (hi : i < N) (hj : j < M)
    (h : rd A i = rd B j) : A.get i hi = B.get j hj := by
  rw [rd_get A i hi, rd_get B j hj] at h; exact Int32.toInt_inj.mp h

/-! ## Loads and stores of lines -/

/-- What `loadRowLine` leaves in each position of the line. -/
theorem loadRowLine_get {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 y : Nat)
    (hW : u1 - u0 ≤ pw) (hy : y < N / pw) (P : Buf N) (v : Vector Int32 (u1 - u0)) (i : Nat) :
    ∀ k (hk : k < u1 - u0), (DWT97.loadRowLine pw hN u0 u1 y hW hy P v i)[k] =
      if k < i then v[k] else
        P.get (y * pw + srcIdx u0 ((u1 + 1) / 2 - (u0 + 1) / 2) k)
          (by rw [hN]; exact idx_lt (Nat.lt_of_lt_of_le (DWT53.srcIdx_lt hk) hW) hy) := by
  rw [DWT97.loadRowLine]
  split
  · rename_i hi
    intro k hk
    rw [loadRowLine_get pw hN u0 u1 y hW hy P _ (i + 1) k hk, Vector.getElem_set]
    by_cases h1 : k < i
    · simp only [show k < i + 1 by omega, show i ≠ k by omega, h1, ↓reduceIte]
    · by_cases h2 : k = i
      · subst h2; simp only [Nat.lt_add_one, ↓reduceIte, h1]
      · simp only [show ¬ k < i + 1 by omega, h1, ↓reduceIte]
  · intro k hk
    simp only [show k < i by omega, ↓reduceIte]
termination_by u1 - u0 - i

/-- What `storeRowLine` leaves in each cell of the plane. -/
theorem storeRowLine_rd {N W : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (y : Nat)
    (hW : W ≤ pw) (hy : y < N / pw) (v : Vector Int32 W) (P : Buf N) (i : Nat) :
    ∀ yy xx, xx < pw → rd (DWT97.storeRowLine pw hN W y hW hy v P i) (yy * pw + xx) =
      if h : yy = y ∧ i ≤ xx ∧ xx < W then (v[xx]'h.2.2).toInt else rd P (yy * pw + xx) := by
  rw [DWT97.storeRowLine]
  split
  · rename_i hi
    intro yy xx hxx
    rw [storeRowLine_rd pw hN y hW hy v _ (i + 1) yy xx hxx, rd_set]
    by_cases he : yy = y ∧ xx = i
    · obtain ⟨rfl, rfl⟩ := he
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [↓reduceIte]
    · have hne : y * pw + i ≠ yy * pw + xx := fun h =>
        he (by have := idx_inj (show i < pw by omega) hxx h; exact ⟨this.1.symm, this.2.symm⟩)
      simp only [hne, ↓reduceIte]
      by_cases hc : yy = y ∧ i ≤ xx ∧ xx < W
      · rw [dite_eq_left_of_eq_true (eq_true (show yy = y ∧ i + 1 ≤ xx ∧ xx < W by omega)),
          dite_eq_left_of_eq_true (eq_true hc)]
      · rw [dite_eq_right_of_eq_false (eq_false (show ¬ (yy = y ∧ i + 1 ≤ xx ∧ xx < W) by omega)),
          dite_eq_right_of_eq_false (eq_false hc)]
  · intro yy xx hxx
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
termination_by W - i

/-- What `loadColLine` leaves in each position of the line. -/
theorem loadColLine_get {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x : Nat)
    (hx : x < pw) (hH : v1 - v0 ≤ N / pw) (P : Buf N) (v : Vector Int32 (v1 - v0)) (i : Nat) :
    ∀ k (hk : k < v1 - v0), (DWT97.loadColLine pw hN v0 v1 x hx hH P v i)[k] =
      if k < i then v[k] else
        P.get (srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) k * pw + x)
          (by rw [hN]; exact idx_lt hx (Nat.lt_of_lt_of_le (DWT53.srcIdx_lt hk) hH)) := by
  rw [DWT97.loadColLine]
  split
  · rename_i hi
    intro k hk
    rw [loadColLine_get pw hN v0 v1 x hx hH P _ (i + 1) k hk, Vector.getElem_set]
    by_cases h1 : k < i
    · simp only [show k < i + 1 by omega, show i ≠ k by omega, h1, ↓reduceIte]
    · by_cases h2 : k = i
      · subst h2; simp only [Nat.lt_add_one, ↓reduceIte, h1]
      · simp only [show ¬ k < i + 1 by omega, h1, ↓reduceIte]
  · intro k hk
    simp only [show k < i by omega, ↓reduceIte]
termination_by v1 - v0 - i

/-- What `storeColLine` leaves in each cell of the plane. -/
theorem storeColLine_rd {N H : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (x : Nat)
    (hx : x < pw) (hH : H ≤ N / pw) (v : Vector Int32 H) (P : Buf N) (i : Nat) :
    ∀ yy xx, xx < pw → rd (DWT97.storeColLine pw hN H x hx hH v P i) (yy * pw + xx) =
      if h : xx = x ∧ i ≤ yy ∧ yy < H then (v[yy]'h.2.2).toInt else rd P (yy * pw + xx) := by
  rw [DWT97.storeColLine]
  split
  · rename_i hi
    intro yy xx hxx
    rw [storeColLine_rd pw hN x hx hH v _ (i + 1) yy xx hxx, rd_set]
    by_cases he : yy = i ∧ xx = x
    · obtain ⟨rfl, rfl⟩ := he
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [↓reduceIte]
    · have hne : i * pw + x ≠ yy * pw + xx := fun h =>
        he (by have := idx_inj hx hxx h; exact ⟨this.1.symm, this.2.symm⟩)
      simp only [hne, ↓reduceIte]
      by_cases hc : xx = x ∧ i ≤ yy ∧ yy < H
      · rw [dite_eq_left_of_eq_true (eq_true (show xx = x ∧ i + 1 ≤ yy ∧ yy < H by omega)),
          dite_eq_left_of_eq_true (eq_true hc)]
      · rw [dite_eq_right_of_eq_false (eq_false (show ¬ (xx = x ∧ i + 1 ≤ yy ∧ yy < H) by omega)),
          dite_eq_right_of_eq_false (eq_false hc)]
  · intro yy xx hxx
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
termination_by H - i

/-! ## Rows -/

/-- **Rows**: the line row pass and the reference row pass return the same flag and agree at
every cell, from planes that agree at every cell. -/
theorem rowLines_sim {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (hT : u1 - u0 ≤ T) (P P' : Buf N) (tmp : Buf T)
    (ok : Bool) (y : Nat) (hP : Same pw P P') :
    (DWT97.rowLines pw hN u0 u1 H hW hH P ok y).2 =
      (DWT97.rowPass pw hN u0 u1 H hW hH hT P' tmp ok y).2.2 ∧
    Same pw (DWT97.rowLines pw hN u0 u1 H hW hH P ok y).1
      (DWT97.rowPass pw hN u0 u1 H hW hH hT P' tmp ok y).1 := by
  rw [DWT97.rowLines, DWT97.rowPass]
  split
  · rename_i hy
    simp only [DWT97.lift1d97]
    have hv : loadLine 0 (u1 - u0) (by omega) (loadRow pw hN u0 u1 y hW (by omega) P' hT tmp 0)
        (Vector.replicate _ 0) 0 =
        DWT97.loadRowLine pw hN u0 u1 y hW (by omega) P (Vector.replicate _ 0) 0 := by
      apply Vector.ext
      intro k hk
      rw [loadLine_get, loadRowLine_get]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      have hs := DWT53.srcIdx_lt (a0 := u0) (a1 := u1) hk
      apply get_eq_of_rd
      rw [Nat.zero_add, loadRow_spec pw hN u0 u1 y hW (by omega) P' hT tmp 0 k hk, if_f (by omega)]
      exact (hP y _ (by omega)).symm
    rw [hv]
    generalize kernel97 (u1 - u0) (u0 % 2)
      (DWT97.loadRowLine pw hN u0 u1 y hW (by omega) P (Vector.replicate _ 0) 0) ok = r
    obtain ⟨w, ok2⟩ := r
    dsimp only
    apply rowLines_sim
    intro yy xx hxx
    rw [storeRowLine_rd pw hN y hW (by omega) w P 0 yy xx hxx, storeRow_spec]
    by_cases hc : yy = y ∧ xx < u1 - u0
    · obtain ⟨rfl, hx⟩ := hc
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, Nat.zero_le _, hx⟩), if_t (by omega),
        show yy * pw + xx - yy * pw = xx by omega, rd_get _ _ (by omega), storeLine_get,
        dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [Nat.sub_zero]
    · rw [dite_eq_right_of_eq_false (eq_false (by omega)), Nat.add_zero,
        if_f (fun h => hc ((row_hit hxx hW).mp h))]
      exact hP yy xx hxx
  · exact ⟨rfl, hP⟩
termination_by H - y

/-! ## Columns -/

/-- A segment `[c·H, c·H + H)` of a column batch lies past every earlier column. -/
private theorem seg_lt {cc c H ii : Nat} (h : cc < c) (hi : ii < H) : cc * H + ii < c * H := by
  have : (cc + 1) * H ≤ c * H := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this; omega

/-- One reference column batch against the line pass over the same columns: after `c`
columns, the line pass has stored in the plane what the reference pass holds in its scratch,
the remaining scratch columns hold the unprocessed plane columns, and every other cell is
untouched. Both then continue identically. -/
private theorem colBatch {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (x bw : Nat)
    (hxb : x + bw ≤ W) (hbw : bw * (v1 - v0) ≤ T) (P' : Buf N)
    (ih : ∀ (Pf Q : Buf N) (tmp' : Buf T) (ok : Bool), Same pw Pf Q →
      (DWT97.colLines pw hN W v0 v1 hW hH Pf ok (x + bw)).2 =
        (DWT97.colPass pw hN W v0 v1 hW hH hT Q tmp' ok (x + bw)).2.2 ∧
      Same pw (DWT97.colLines pw hN W v0 v1 hW hH Pf ok (x + bw)).1
        (DWT97.colPass pw hN W v0 v1 hW hH hT Q tmp' ok (x + bw)).1)
    (c : Nat) (hc : c ≤ bw) (tmpB : Buf T) (Pf : Buf N) (ok : Bool) (t2 : Buf T) (ok2 : Bool)
    (hL : DWT97.liftCols (v1 - v0) (v0 % 2) bw hbw tmpB ok c = (t2, ok2))
    (h1 : ∀ yy xx, xx < pw → ¬ (x ≤ xx ∧ xx < x + c ∧ yy < v1 - v0) →
      rd Pf (yy * pw + xx) = rd P' (yy * pw + xx))
    (h2 : ∀ cc ii, cc < c → ii < v1 - v0 →
      rd Pf (ii * pw + (x + cc)) = rd tmpB (cc * (v1 - v0) + ii))
    (h3 : ∀ cc ii, c ≤ cc → cc < bw → ii < v1 - v0 → rd tmpB (cc * (v1 - v0) + ii) =
      rd P' (srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) ii * pw + (x + cc))) :
    (DWT97.colLines pw hN W v0 v1 hW hH Pf ok (x + c)).2 =
      (DWT97.colPass pw hN W v0 v1 hW hH hT
        (storeCols pw hN (v1 - v0) x bw (by omega) hH hbw t2 P' 0 0) t2 ok2 (x + bw)).2.2 ∧
    Same pw (DWT97.colLines pw hN W v0 v1 hW hH Pf ok (x + c)).1
      (DWT97.colPass pw hN W v0 v1 hW hH hT
        (storeCols pw hN (v1 - v0) x bw (by omega) hH hbw t2 P' 0 0) t2 ok2 (x + bw)).1 := by
  rw [DWT97.liftCols] at hL
  split at hL
  · rename_i hcb
    simp only [DWT97.lift1d97] at hL
    rw [DWT97.colLines, dite_eq_left_of_eq_true (eq_true (show x + c < W by omega))]
    have hv : loadLine (c * (v1 - v0)) (v1 - v0) (by have := seg_lt (ii := 0) hcb (Nat.zero_lt_succ 0); have := Nat.mul_le_mul_right (v1 - v0) (show c + 1 ≤ bw by omega); rw [Nat.succ_mul] at this; omega) tmpB (Vector.replicate _ 0) 0 =
        DWT97.loadColLine pw hN v0 v1 (x + c) (by omega) hH Pf (Vector.replicate _ 0) 0 := by
      apply Vector.ext
      intro k hk
      rw [loadLine_get, loadColLine_get]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      have hs := DWT53.srcIdx_lt (a0 := v0) (a1 := v1) hk
      apply get_eq_of_rd
      rw [h3 c k (Nat.le_refl _) hcb hk, h1 _ _ (by omega) (by omega)]
    rw [hv] at hL
    dsimp only at hL ⊢
    generalize kernel97 (v1 - v0) (v0 % 2)
      (DWT97.loadColLine pw hN v0 v1 (x + c) (by omega) hH Pf (Vector.replicate _ 0) 0) ok = r at hL ⊢
    obtain ⟨w, okw⟩ := r
    dsimp only at hL ⊢
    have e : x + c + 1 = x + (c + 1) := by omega
    have hseg : c * (v1 - v0) + (v1 - v0) ≤ T := by
      have := Nat.mul_le_mul_right (v1 - v0) (show c + 1 ≤ bw by omega)
      rw [Nat.succ_mul] at this; omega
    rw [e]
    refine colBatch pw hN W v0 v1 hW hH hT x bw hxb hbw P' ih (c + 1) (by omega) _ _ okw t2 ok2 hL
      ?_ ?_ ?_
    · intro yy xx hxx hn
      rw [storeColLine_rd pw hN (x + c) (by omega) hH w Pf 0 yy xx hxx,
        dite_eq_right_of_eq_false (eq_false (by omega))]
      exact h1 yy xx hxx (by omega)
    · intro cc ii hcc hii
      have hlt := seg_lt (show cc < bw by omega) hii
      rw [storeColLine_rd pw hN (x + c) (by omega) hH w Pf 0 ii (x + cc) (by omega),
        rd_get _ (cc * (v1 - v0) + ii) (by omega), storeLine_get]
      by_cases he : cc = c
      · subst he
        rw [dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega))]
        simp only [Nat.add_sub_cancel_left]
      · have := seg_lt (show cc < c by omega) hii
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega)), ← rd_get]
        exact h2 cc ii (by omega) hii
    · intro cc ii hcc hcb' hii
      have := Nat.mul_le_mul_right (v1 - v0) hcc
      rw [Nat.succ_mul] at this
      rw [rd_get _ _ (by have := Nat.mul_le_mul_right (v1 - v0) (show cc + 1 ≤ bw by omega); rw [Nat.succ_mul] at this; omega),
        storeLine_get, dite_eq_right_of_eq_false (eq_false (by omega)), ← rd_get]
      exact h3 cc ii (by omega) hcb' hii
  · cases hL
    have hcb : c = bw := by omega
    subst hcb
    apply ih
    intro yy xx hxx
    rw [storeCols_spec _ _ _ _ _ _ _ _ _ _ _ _ yy xx hxx]
    by_cases hin : x ≤ xx ∧ xx < x + c ∧ yy < v1 - v0
    · rw [if_t ⟨hin.2.2, hin.1, hin.2.1, by omega⟩]
      have := h2 (xx - x) yy (by omega) hin.2.2
      rw [show x + (xx - x) = xx by omega] at this
      exact this
    · rw [if_f (by omega)]
      exact h1 yy xx hxx hin
termination_by bw - c

/-- **Columns**: the line column pass and the reference column-batch pass return the same flag
and agree at every cell, from planes that agree at every cell. -/
theorem colLines_sim {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (P P' : Buf N)
    (tmp : Buf T) (ok : Bool) (x : Nat) (hP : Same pw P P') :
    (DWT97.colLines pw hN W v0 v1 hW hH P ok x).2 =
      (DWT97.colPass pw hN W v0 v1 hW hH hT P' tmp ok x).2.2 ∧
    Same pw (DWT97.colLines pw hN W v0 v1 hW hH P ok x).1
      (DWT97.colPass pw hN W v0 v1 hW hH hT P' tmp ok x).1 := by
  rw [DWT97.colPass]
  split
  · rename_i hx
    have hbw0 : 0 < min batch (W - x) := by simp only [batch]; omega
    have hbw : min batch (W - x) * (v1 - v0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hT
    have hxb : x + min batch (W - x) ≤ W := by omega
    have hl := loadCols_spec pw hN v0 v1 x (min batch (W - x)) (by omega) hH hbw P' tmp 0 0
    rcases hres : DWT97.liftCols (v1 - v0) (v0 % 2) (min batch (W - x)) hbw
      (loadCols pw hN v0 v1 x (min batch (W - x)) (by omega) hH hbw P' tmp 0 0) ok 0 with ⟨t2, ok2⟩
    dsimp only
    rw [hres]
    have := colBatch pw hN W v0 v1 hW hH hT x (min batch (W - x)) hxb hbw P'
      (fun Pf Q tmp' ok' h => colLines_sim pw hN W v0 v1 hW hH hT Pf Q tmp' ok' _ h)
      0 (Nat.zero_le _) _ P ok t2 ok2 hres
      (fun yy xx hxx _ => hP yy xx hxx) (fun cc _ h => absurd h (by omega))
      (fun cc ii _ h2 h3 => by rw [hl cc ii h2 h3, if_f (by omega)])
    rw [Nat.add_zero] at this
    exact this
  · rename_i hx
    rw [DWT97.colLines, dite_eq_right_of_eq_false (eq_false hx)]
    exact ⟨rfl, hP⟩
termination_by W - x
decreasing_by all_goals (simp only [batch]; omega)

/-! ## Levels -/

/-- **The level loops**: the production line loops (`DWT97.levelLines`) and the reference
loops (`DWT97.levels`, any scratch) return the same flag and agree at every cell, from planes
that agree at every cell. -/
theorem levelLines_sim {N T : Nat} (tc : Header.Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw)
    (hT : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) (k : Nat) :
    ∀ (P P' : Buf N) (tmp : Buf T) (ok : Bool), Same pw P P' →
    (DWT97.levelLines tc pw hN hpw hph k P ok).2 = (DWT97.levels tc pw hN hpw hph hT hT2 k P' tmp ok).2 ∧
    Same pw (DWT97.levelLines tc pw hN hpw hph k P ok).1
      (DWT97.levels tc pw hN hpw hph hT hT2 k P' tmp ok).1 := by
  induction k with
  | zero => intro P P' tmp ok h; exact ⟨rfl, h⟩
  | succ k ih =>
    intro P P' tmp ok hP
    have hr := halfN_le tc k
    simp only [DWT97.levels, DWT97.levelLines]
    have rs := rowLines_sim pw hN (halfN tc k).x0 (halfN tc k).x1
      ((halfN tc k).y1 - (halfN tc k).y0) (by omega) (by omega) (by omega) P P' tmp ok 0 hP
    rcases h1 : DWT97.rowPass pw hN (halfN tc k).x0 (halfN tc k).x1
      ((halfN tc k).y1 - (halfN tc k).y0) (by omega) (by omega) (by omega) P' tmp ok 0 with
      ⟨P1', tmp1, ok1'⟩
    rcases h1f : DWT97.rowLines pw hN (halfN tc k).x0 (halfN tc k).x1
      ((halfN tc k).y1 - (halfN tc k).y0) (by omega) (by omega) P ok 0 with ⟨P1, ok1⟩
    rw [h1, h1f] at rs
    obtain ⟨rf, rS⟩ := rs
    dsimp only at rf rS
    subst rf
    have cs := colLines_sim pw hN ((halfN tc k).x1 - (halfN tc k).x0) (halfN tc k).y0
      (halfN tc k).y1 (by omega) (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT)
      P1 P1' tmp1 ok1 0 rS
    rcases h2 : DWT97.colPass pw hN ((halfN tc k).x1 - (halfN tc k).x0) (halfN tc k).y0
      (halfN tc k).y1 (by omega) (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT)
      P1' tmp1 ok1 0 with ⟨P2', tmp2, ok2'⟩
    rcases h2f : DWT97.colLines pw hN ((halfN tc k).x1 - (halfN tc k).x0) (halfN tc k).y0
      (halfN tc k).y1 (by omega) (by omega) P1 ok1 0 with ⟨P2, ok2⟩
    rw [h2, h2f] at cs
    obtain ⟨cf, cS⟩ := cs
    dsimp only at cf cS
    subst cf
    exact ih P2 P2' tmp2 ok2 cS

/-! ## Widths -/

/-- `storeRowLine` keeps the width. -/
theorem storeRowLine_width {N W : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (y : Nat)
    (hW : W ≤ pw) (hy : y < N / pw) (v : Vector Int32 W) (P : Buf N) (i : Nat) :
    (DWT97.storeRowLine pw hN W y hW hy v P i).1.width = P.1.width := by
  rw [DWT97.storeRowLine]
  split
  · rw [storeRowLine_width]; rfl
  · rfl
termination_by W - i

/-- `storeColLine` keeps the width. -/
theorem storeColLine_width {N H : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (x : Nat)
    (hx : x < pw) (hH : H ≤ N / pw) (v : Vector Int32 H) (P : Buf N) (i : Nat) :
    (DWT97.storeColLine pw hN H x hx hH v P i).1.width = P.1.width := by
  rw [DWT97.storeColLine]
  split
  · rw [storeColLine_width]; rfl
  · rfl
termination_by H - i

/-- The line row pass keeps the width. -/
theorem rowLines_width {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (P : Buf N) (ok : Bool) (y : Nat) :
    (DWT97.rowLines pw hN u0 u1 H hW hH P ok y).1.1.width = P.1.width := by
  rw [DWT97.rowLines]
  split
  · dsimp only
    generalize kernel97 _ _ _ ok = r
    obtain ⟨w, o⟩ := r
    dsimp only
    rw [rowLines_width, storeRowLine_width]
  · rfl
termination_by H - y

/-- The line column pass keeps the width. -/
theorem colLines_width {N : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (P : Buf N) (ok : Bool) (x : Nat) :
    (DWT97.colLines pw hN W v0 v1 hW hH P ok x).1.1.width = P.1.width := by
  rw [DWT97.colLines]
  split
  · dsimp only
    generalize kernel97 _ _ _ ok = r
    obtain ⟨w, o⟩ := r
    dsimp only
    rw [colLines_width, storeColLine_width]
  · rfl
termination_by W - x

/-- The line level loop keeps the width. -/
theorem levelLines_width {N : Nat} (tc : Header.Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw) (k : Nat) :
    ∀ (P : Buf N) (ok : Bool), (DWT97.levelLines tc pw hN hpw hph k P ok).1.1.width = P.1.width := by
  induction k with
  | zero => intro P ok; rfl
  | succ k ih =>
    intro P ok
    simp only [DWT97.levelLines]
    rw [ih, colLines_width, rowLines_width]

end JPEG2000.Spec.DWTPlane
