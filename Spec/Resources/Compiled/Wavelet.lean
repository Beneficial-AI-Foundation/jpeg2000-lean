import Spec.Resources.WaveletCost.Compact

/-!
# Work and storage of the compiled inverse wavelet transforms
(Plan.md §3 rule 3, §4 S3, §5.2, §6; T.800 F.3)

`WaveletCost.compactRun` meters the reference transforms `idwt53Fast` and `idwt97Fast`. Compiled
code runs `idwt53Word` and `idwt97Word`, two instances of the shared loops of
`JPEG2000.DWTLines`. The meters here repeat those loops with a tally, for any metered line
kernel, and are proved to return what the loops return.

* `Metered K a b e`: a kernel meter that returns the result of `K`, stores each of its `n` cells
  once, takes at most `a · n + b` steps and holds at most `e` line entries of its own.
  `metered53` has `(5, 2, 0)`; `metered97` has `(9, 62, 3)`, where 62 and 3 pay for the copy and
  the five passes of `kernel97` on a line of fewer than four positions.
* `rows_work`, `cols_work`, `level_work`, `levels_work`: every cell of a level is loaded and
  stored exactly once per direction; steps and tests are bounded.
* `word_work`, `word_visits`, `word_bytes`: the two transforms, with the choice between the word
  loops and, on planes of `2^30` cells or more, the reference transform.

The unit is that of `WaveletCost.compactRun`: a loop test, one line entry or one plane byte. An
overflow check of a computed value counts as a step; address arithmetic and register moves do
not. Lean cannot state that updates of the plane and the line buffer happen in place.
-/

namespace JPEG2000.Spec.Resources.Compiled.Wavelet

open JPEG2000 JPEG2000.Bytes JPEG2000.DWTLines
open JPEG2000.Header (Rect)
open JPEG2000.DWT53 (idx_lt batch halfN halfN_le halfRect)

/-- What a metered loop did. -/
structure Tally where
  /-- Plane cells read into the line buffer. -/
  loads : Nat
  /-- Plane cells written by the line kernel. -/
  stores : Nat
  /-- Kernel steps: line entries read, values computed and tests made on a loaded line. -/
  steps : Nat
  /-- Tests of the loops around the kernel, and the arithmetic on level rectangles. -/
  turns : Nat
  /-- Largest number of 8-byte line entries held at one time beside the shared line buffer. -/
  extra : Nat

/-- One loop test. -/
def Tally.turn : Tally := ⟨0, 0, 0, 1, 0⟩

/-- Sequential composition: counts add, storage is released between the parts. -/
def Tally.seq (a b : Tally) : Tally :=
  ⟨a.loads + b.loads, a.stores + b.stores, a.steps + b.steps, a.turns + b.turns,
    max a.extra b.extra⟩

/-- Visits in the unit of `WaveletCost.compactRun`: a load is four byte reads and one entry
write, a store is four byte writes; every step and turn is one visit. -/
def Tally.visits (t : Tally) : Nat := 5 * t.loads + 4 * t.stores + t.steps + t.turns

/-! ## Loads -/

/-- `copyStep` with its tally. -/
def copyMeter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (P : Cells N)
    (ss ds : USize) (hss : ss.toNat < 1073741824) (hds : ds.toNat < 1073741824)
    (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * ss.toNat < N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + m * ds.toNat < T) : Vector Int32 T × Tally :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + ss).toNat = src.toNat + ss.toNat := uadd (by omega)
    have d1 : (d + ds).toNat = d.toNat + ds.toNat := uadd (by omega)
    let q := copyMeter hN hT P ss ds hss hds (src + ss)
      (lineSet v d (P.uget src (by omega) hN) (by omega)) (d + ds) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
    (q.1, Tally.seq ⟨1, 0, 0, 1, 0⟩ q.2)
  else (v, .turn)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- **A strided copy** of `cnt` cells loads each once and returns the line of `copyStep`. -/
theorem copy_work (K : LineKernel) {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (P : Cells N) (ss ds : USize) (hss : ss.toNat < 1073741824) (hds : ds.toNat < 1073741824)
    (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * ss.toNat < N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + m * ds.toNat < T) :
    copyMeter hN hT P ss ds hss hds src v d cnt hs hd =
      (copyStep K hN hT P ss ds hss hds src v d cnt hs hd,
        ⟨cnt.toNat, 0, 0, cnt.toNat + 1, 0⟩) := by
  fun_induction copyMeter with
  | case1 src v d cnt hs hd h hc hc1 s0 d0 s1 d1 q ih =>
    rw [copyStep, dite_eq_left_of_eq_true (eq_true h)]
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢
    rw [i2, hc1]
    simp only [Tally.seq, Tally.mk.injEq, Nat.max_self, and_true, true_and, Nat.add_zero]
    omega
  | case2 src v d cnt hs hd h =>
    rw [copyStep, dite_eq_right_of_eq_false (eq_false h)]
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    rw [hc]; rfl

/-- `loadRowWord` with its tally. -/
def loadRowMeter {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (P : Cells N) (base : USize)
    (hb : base.toNat + (a1 - a0) ≤ N) (v : Vector Int32 T) : Vector Int32 T × Tally :=
  have h1 : (1 : USize).toNat < 1073741824 := by rw [u1]; omega
  have h2 : (2 : USize).toNat < 1073741824 := by rw [u2]; omega
  have := A.len; have := A.low
  let a := copyMeter hN hT P 1 2 h1 h2 base v par sn
    (fun m hm => by rw [u1]; omega) (fun m hm => by rw [u2, A.parity]; omega)
  let b := copyMeter hN hT P 1 2 h1 h2 (base + sn) a.1 (1 - par) (n - sn)
    (fun m hm => by rw [A.high] at hm; rw [uadd (by omega), u1]; omega)
    (fun m hm => by rw [A.high] at hm; rw [u2, A.flip]; omega)
  (b.1, a.2.seq b.2)

/-- **A row load** reads each cell of the row once. -/
theorem loadRow_work (K : LineKernel) {N T a0 a1 : Nat} (hN : N < 1073741824)
    (hT : T < 1073741824) (n par sn : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T)
    (P : Cells N) (base : USize) (hb : base.toNat + (a1 - a0) ≤ N) (v : Vector Int32 T) :
    loadRowMeter hN hT n par sn A hn P base hb v =
      (loadRowWord K hN hT n par sn A hn P base hb v, ⟨a1 - a0, 0, 0, a1 - a0 + 2, 0⟩) := by
  have := A.len; have := A.low; have := A.high
  unfold loadRowMeter loadRowWord
  simp only [copy_work K]
  refine Prod.ext rfl ?_
  simp only [Tally.seq, Tally.mk.injEq, Nat.max_self, and_true, true_and, Nat.add_zero]
  omega

/-- `copyCols` with its tally. -/
def copyColsMeter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (P : Cells N)
    (pw bw H : USize) (hpw : pw.toNat < 1073741824) (hbT : bw.toNat * H.toNat ≤ T)
    (hH : H.toNat < 1073741824) (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * pw.toNat + bw.toNat ≤ N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + 2 * m < H.toNat) : Vector Int32 T × Tally :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + pw).toNat = src.toNat + pw.toNat := uadd (by omega)
    have d1 : (d + 2).toNat = d.toNat + 2 := uadd2 (by omega)
    let a := copyMeter hN hT P 1 H (by rw [u1]; omega) hH src v d bw
      (fun m hm => by rw [u1]; omega)
      (fun m hm => by
        have := idx_lt (show d.toNat < H.toNat by omega) hm
        rw [Nat.mul_comm H.toNat] at this; omega)
    let q := copyColsMeter hN hT P pw bw H hpw hbT hH (src + pw) a.1 (d + 2) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); omega)
    (q.1, Tally.turn.seq (a.2.seq q.2))
  else (v, .turn)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- **A block of plane rows** loads each of its `cnt · bw` cells once. -/
theorem copyCols_work (K : LineKernel) {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (P : Cells N) (pw bw H : USize) (hpw : pw.toNat < 1073741824)
    (hbT : bw.toNat * H.toNat ≤ T) (hH : H.toNat < 1073741824) (src : USize)
    (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * pw.toNat + bw.toNat ≤ N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + 2 * m < H.toNat) :
    copyColsMeter hN hT P pw bw H hpw hbT hH src v d cnt hs hd =
      (copyCols K hN hT P pw bw H hpw hbT hH src v d cnt hs hd,
        ⟨cnt.toNat * bw.toNat, 0, 0, cnt.toNat * bw.toNat + 2 * cnt.toNat + 1, 0⟩) := by
  fun_induction copyColsMeter with
  | case1 src v d cnt hs hd h hc hc1 s0 d0 s1 d1 a q ih =>
    rw [copyCols, dite_eq_left_of_eq_true (eq_true h)]
    have ea : a = _ := copy_work K ..
    have i1 : q.1 = _ := congrArg Prod.fst ih
    have i2 : q.2 = _ := congrArg Prod.snd ih
    refine Prod.ext ?_ ?_
    · dsimp only at i1 ⊢
      rw [i1]; congr 1; rw [ea]
    · dsimp only at i2 ⊢
      rw [i2, ea, hc1]
      have : cnt.toNat * bw.toNat = (cnt.toNat - 1) * bw.toNat + bw.toNat := by
        rw [← Nat.succ_mul]; congr 1; omega
      simp only [Tally.seq, Tally.turn, Tally.mk.injEq, Nat.max_self, and_true, true_and,
        Nat.add_zero]
      omega
  | case2 src v d cnt hs hd h =>
    rw [copyCols, dite_eq_right_of_eq_false (eq_false h)]
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    rw [hc, Nat.zero_mul]; rfl

/-- `loadColsWord` with its tally. -/
def loadColsMeter {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (P : Cells N) (x bw : USize)
    (hx : x.toNat + bw.toNat ≤ pw.toNat) (hbT : bw.toNat * (a1 - a0) ≤ T)
    (hn : a1 - a0 < 1073741824) (v : Vector Int32 T) : Vector Int32 T × Tally :=
  have := A.len; have := A.low
  have row : ∀ m, m < a1 - a0 → m * pw.toNat + pw.toNat ≤ N := fun m hm => by
    have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
    rw [Nat.succ_mul] at this; omega
  have hsn : n.toNat - sn.toNat ≠ 0 → sn.toNat * pw.toNat + pw.toNat ≤ N :=
    fun h => row _ (by omega)
  let a := copyColsMeter hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega) x v par sn
    (fun m hm => by have := row m (by omega); omega) (fun m hm => by rw [A.parity]; omega)
  if h : 0 < n - sn then
    have h' : n.toNat - sn.toNat ≠ 0 := by
      rw [USize.lt_iff_toNat_lt, u0, A.high] at h; omega
    have h2 := hsn h'
    have e1 : (sn * pw).toNat = sn.toNat * pw.toNat := umul (by omega)
    have e2 : (x + sn * pw).toNat = x.toNat + sn.toNat * pw.toNat := by
      rw [uadd (by omega), e1]
    let b := copyColsMeter hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega)
      (x + sn * pw) a.1 (1 - par) (n - sn)
      (fun m hm => by
        rw [A.high] at hm
        have := row (sn.toNat + m) (by omega)
        rw [Nat.add_mul] at this; omega)
      (fun m hm => by rw [A.high] at hm; rw [A.flip]; omega)
    (b.1, Tally.turn.seq (a.2.seq b.2))
  else (a.1, Tally.turn.seq a.2)

/-- **A column batch load** reads each of its `bw · height` cells once. -/
theorem loadCols_work (K : LineKernel) {N T a0 a1 : Nat} (hN : N < 1073741824)
    (hT : T < 1073741824) (n par sn pw : USize) (A : Axis a0 a1 n par sn)
    (hpw : pw.toNat < 1073741824) (hH : (a1 - a0) * pw.toNat ≤ N) (P : Cells N) (x bw : USize)
    (hx : x.toNat + bw.toNat ≤ pw.toNat) (hbT : bw.toNat * (a1 - a0) ≤ T)
    (hn : a1 - a0 < 1073741824) (v : Vector Int32 T) :
    let m := loadColsMeter hN hT n par sn pw A hpw hH P x bw hx hbT hn v
    m.1 = loadColsWord K hN hT n par sn pw A hpw hH P x bw hx hbT hn v ∧
      m.2.loads = (a1 - a0) * bw.toNat ∧ m.2.stores = 0 ∧ m.2.steps = 0 ∧
      m.2.turns ≤ (a1 - a0) * bw.toNat + 2 * (a1 - a0) + 3 ∧ m.2.extra = 0 := by
  have := A.len; have := A.low; have hh := A.high
  dsimp only
  unfold loadColsMeter loadColsWord
  simp only [copyCols_work K]
  split
  · have : (a1 - a0) * bw.toNat = sn.toNat * bw.toNat + (n - sn).toNat * bw.toNat := by
      rw [← Nat.add_mul]; congr 1; omega
    refine ⟨rfl, ?_⟩
    simp only [Tally.seq, Tally.turn, Nat.max_self, and_true, true_and, Nat.add_zero, Nat.zero_add]
    omega
  · rename_i h
    rw [USize.lt_iff_toNat_lt, u0] at h
    have : sn.toNat = a1 - a0 := by omega
    refine ⟨rfl, ?_⟩
    simp only [Tally.seq, Tally.turn, Nat.max_self, and_true, true_and, Nat.add_zero, Nat.zero_add,
      this]
    omega

/-! ## The loops around a metered kernel -/

/-- A line kernel with a tally: it returns the result of `K`, stores each of the `n` cells of
its line once, takes at most `a · n + b` steps and holds at most `e` line entries of its own. -/
structure Metered (K : LineKernel) (a b e : Nat) where
  /-- The kernel with its tally. -/
  run : ∀ (N T : Nat), N < 1073741824 → T < 1073741824 → Vector Int32 T →
    ∀ (n _par vb st : USize), vb.toNat + n.toNat ≤ T → st.toNat < 1073741824 →
    Cells N → ∀ (dst : USize), Bool →
    (∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) → (Cells N × Bool) × Tally
  /-- The kernel's result. -/
  value : ∀ N T hN hT v n par vb st hv hst P dst ok hd,
    (run N T hN hT v n par vb st hv hst P dst ok hd).1 = K N T hN hT v n par vb st hv hst P dst ok hd
  /-- The kernel's cost. -/
  cost : ∀ N T hN hT v n par vb st hv hst P dst ok hd,
    let t := (run N T hN hT v n par vb st hv hst P dst ok hd).2
    t.loads = 0 ∧ t.stores = n.toNat ∧ t.steps ≤ a * n.toNat + b ∧ t.turns = 0 ∧ t.extra ≤ e

/-- A tally that loads and stores `cells` plane cells, each once, within the other bounds. -/
structure Tally.Within (t : Tally) (cells steps turns extra : Nat) : Prop where
  /-- Cells loaded. -/
  loads : t.loads = cells
  /-- Cells stored. -/
  stores : t.stores = cells
  /-- Kernel steps. -/
  steps : t.steps ≤ steps
  /-- Outer tests. -/
  turns : t.turns ≤ turns
  /-- Extra line entries. -/
  extra : t.extra ≤ extra

private theorem succ_split {c : Nat} (h : 0 < c) (k : Nat) : c * k = (c - 1) * k + k := by
  rw [← Nat.succ_mul]; congr 1; omega

/-- `rowsWord` with its tally. -/
def rowsMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw : USize)
    (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N) :
    (Cells N × Vector Int32 T × Bool) × Tally :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have b0 := hb 0 hc
    have b1 : (base + pw).toNat = base.toNat + pw.toNat := uadd (by omega)
    let l := loadRowMeter hN hT n par sn A hn P base (by omega) v
    let s := M.run N T hN hT l.1 n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) P base ok
      (fun m hm => by rw [A.len] at hm; rw [u1]; omega)
    let q := rowsMeter M hN hT n par sn pw A hn hW hpw s.1.1 l.1 s.1.2 (base + pw) (cnt - 1)
      (fun y hy => by have := hb (y + 1) (by omega); rw [Nat.succ_mul] at this; omega)
    (q.1, Tally.turn.seq (l.2.seq (s.2.seq q.2)))
  else ((P, v, ok), .turn)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- **The compiled horizontal pass** over `cnt` rows of a level loads and stores each cell once
and returns the plane, line and flag of `rowsWord`. -/
theorem rows_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw : USize)
    (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N) :
    (rowsMeter M hN hT n par sn pw A hn hW hpw P v ok base cnt hb).1 =
        rowsWord K hN hT n par sn pw A hn hW hpw P v ok base cnt hb ∧
      (rowsMeter M hN hT n par sn pw A hn hW hpw P v ok base cnt hb).2.Within
        (cnt.toNat * (a1 - a0)) (cnt.toNat * (ka * (a1 - a0) + kb))
        (cnt.toNat * (a1 - a0 + 3) + 1) e := by
  fun_induction rowsMeter with
  | case1 P v ok base cnt hb h hc hc1 b0 b1 l s q ih =>
    rw [rowsWord, dite_eq_left_of_eq_true (eq_true h)]
    have el : l = _ := loadRow_work K ..
    have es : s.1 = _ := M.value ..
    have cs := M.cost N T hN hT l.1 n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) P
      base ok (fun m hm => by rw [A.len] at hm; rw [u1]; omega)
    change s.2.loads = 0 ∧ s.2.stores = _ ∧ s.2.steps ≤ _ ∧ s.2.turns = 0 ∧ s.2.extra ≤ e at cs
    obtain ⟨i1, i2⟩ := ih
    replace i2 : q.2.Within _ _ _ _ := i2
    refine ⟨?_, ?_⟩
    · refine i1.trans ?_
      have e1 : l.1 = _ := congrArg Prod.fst el
      dsimp only at e1 ⊢
      rw [es, e1]
    · have := succ_split hc (a1 - a0)
      have := succ_split hc (ka * (a1 - a0) + kb)
      have := succ_split hc (a1 - a0 + 3)
      have := i2.loads; have := i2.stores; have := i2.steps; have := i2.turns; have := i2.extra
      rw [A.len] at cs
      rw [hc1] at *
      constructor <;> simp only [el, Tally.seq, Tally.turn] <;> omega
  | case2 P v ok base cnt hb h =>
    rw [rowsWord, dite_eq_right_of_eq_false (eq_false h)]
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    refine ⟨rfl, ?_⟩
    rw [hc]
    constructor <;> simp [Tally.turn]

/-- `colLinesTo` with its tally. -/
def colLinesMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (H par pw : USize) (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool)
    (vb dst cnt : USize) (hv : vb.toNat + cnt.toNat * H.toNat ≤ T)
    (hd : ∀ m, m < H.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) :
    (Cells N × Bool) × Tally :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have hv' : vb.toNat + (cnt.toNat - 1) * H.toNat + H.toNat ≤ T := by
      have := succ_split hc H.toNat; omega
    let s := M.run N T hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    if h1 : 1 < cnt then
      have h1' : 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      have v1 : (vb + H).toNat = vb.toNat + H.toNat := uadd (by omega)
      if hH : 0 < H then
        have hH' : 0 < H.toNat := by rw [USize.lt_iff_toNat_lt, u0] at hH; exact hH
        have e1 : (dst + 1).toNat = dst.toNat + 1 := uadd1 (by have := hd 0 hH'; omega)
        let q := colLinesMeter M hN hT v H par pw hpw s.1.1 s.1.2 (vb + H) (dst + 1) (cnt - 1)
          (by rw [v1, hc1]; omega) (fun m hm => by have := hd m hm; omega)
        (q.1, Tally.seq ⟨0, 0, 0, 3, 0⟩ (s.2.seq q.2))
      else (s.1, Tally.seq ⟨0, 0, 0, 3, 0⟩ s.2)
    else (s.1, Tally.seq ⟨0, 0, 0, 2, 0⟩ s.2)
  else ((P, ok), .turn)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- **The compiled lifting of a column batch** runs the kernel once per column and returns the
plane and flag of `colLinesTo`. -/
theorem colLines_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (H par pw : USize) (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool)
    (vb dst cnt : USize) (hv : vb.toNat + cnt.toNat * H.toNat ≤ T)
    (hd : ∀ m, m < H.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) :
    let m := colLinesMeter M hN hT v H par pw hpw P ok vb dst cnt hv hd
    m.1 = colLinesTo K hN hT v H par pw hpw P ok vb dst cnt hv hd ∧
      m.2.loads = 0 ∧ m.2.stores = cnt.toNat * H.toNat ∧
      m.2.steps ≤ cnt.toNat * (ka * H.toNat + kb) ∧ m.2.turns ≤ 3 * cnt.toNat + 1 ∧
      m.2.extra ≤ e := by
  dsimp only
  fun_induction colLinesMeter with
  | case1 P ok vb dst cnt hv hd h hc hc1 hv' s h1 h1' v1 hH hH' e1 q ih =>
    have es : s.1 = _ := M.value ..
    have cs := M.cost N T hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    change s.2.loads = 0 ∧ s.2.stores = _ ∧ s.2.steps ≤ _ ∧ s.2.turns = 0 ∧ s.2.extra ≤ e at cs
    obtain ⟨i1, i2⟩ := ih
    replace i2 : q.2.loads = 0 ∧ q.2.stores = _ ∧ q.2.steps ≤ _ ∧ q.2.turns ≤ _ ∧
      q.2.extra ≤ e := i2
    rw [colLinesTo, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hH)]
    refine ⟨?_, ?_⟩
    · refine i1.trans ?_
      rw [es]
    · have := succ_split hc H.toNat
      have := succ_split hc (ka * H.toNat + kb)
      rw [hc1] at i2
      simp only [Tally.seq]
      omega
  | case2 P ok vb dst cnt hv hd h hc hc1 hv' s h1 h1' v1 hH =>
    have es : s.1 = _ := M.value ..
    have cs := M.cost N T hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    change s.2.loads = 0 ∧ s.2.stores = _ ∧ s.2.steps ≤ _ ∧ s.2.turns = 0 ∧ s.2.extra ≤ e at cs
    rw [colLinesTo, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hH)]
    refine ⟨es, ?_⟩
    have h0 : H.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at hH; omega
    have := succ_split hc (ka * H.toNat + kb)
    have : cnt.toNat * H.toNat = 0 := by rw [h0, Nat.mul_zero]
    simp only [Tally.seq]
    omega
  | case3 P ok vb dst cnt hv hd h hc hc1 hv' s h1 =>
    have es : s.1 = _ := M.value ..
    have cs := M.cost N T hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    change s.2.loads = 0 ∧ s.2.stores = _ ∧ s.2.steps ≤ _ ∧ s.2.turns = 0 ∧ s.2.extra ≤ e at cs
    rw [colLinesTo, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    refine ⟨es, ?_⟩
    have c1 : cnt.toNat = 1 := by rw [USize.lt_iff_toNat_lt, u1] at h1; omega
    rw [c1, Nat.one_mul, Nat.one_mul]
    simp only [Tally.seq]
    omega
  | case4 P ok vb dst cnt hv hd h =>
    rw [colLinesTo, dite_eq_right_of_eq_false (eq_false h)]
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    rw [hc]
    simp [Tally.turn]

/-- `colsWord` with its tally. -/
def colsMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw W : USize)
    (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824) (hH : (a1 - a0) * pw.toNat ≤ N)
    (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T) (P : Cells N) (v : Vector Int32 T)
    (ok : Bool) (x : USize) : (Cells N × Vector Int32 T × Bool) × Tally :=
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
    have hn : a1 - a0 < 1073741824 := by simp only [batch] at hbT; omega
    have hd : ∀ m, m < n.toNat → x.toNat + bw.toNat + m * pw.toNat ≤ N := fun m hm => by
      rw [A.len] at hm
      have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
      rw [Nat.succ_mul] at this; omega
    let l := loadColsMeter hN hT n par sn pw A hpw hH P x bw (by omega) hbw hn v
    let s := colLinesMeter M hN hT l.1 n par pw hpw P ok 0 x bw (by rw [u0, A.len]; omega) hd
    let q := colsMeter M hN hT n par sn pw W A hpw hH hW hbT s.1.1 l.1 s.1.2 (x + bw)
    (q.1, Tally.seq ⟨0, 0, 0, 2, 0⟩ (l.2.seq (s.2.seq q.2)))
  else ((P, v, ok), .turn)
termination_by W.toNat - x.toNat
decreasing_by rw [e1]; omega

private theorem batch_split {R b : Nat} (h : b ≤ R) (k : Nat) :
    R * k = (R - b) * k + b * k := by
  rw [← Nat.add_mul]; congr 1; omega

/-- **The compiled vertical pass** over the columns from `x` loads and stores each cell once and
returns the plane, line and flag of `colsWord`. -/
theorem cols_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw W : USize)
    (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824) (hH : (a1 - a0) * pw.toNat ≤ N)
    (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T) (P : Cells N) (v : Vector Int32 T)
    (ok : Bool) (x : USize) :
    (colsMeter M hN hT n par sn pw W A hpw hH hW hbT P v ok x).1 =
        colsWord K hN hT n par sn pw W A hpw hH hW hbT P v ok x ∧
      (colsMeter M hN hT n par sn pw W A hpw hH hW hbT P v ok x).2.Within
        ((W.toNat - x.toNat) * (a1 - a0)) ((W.toNat - x.toNat) * (ka * (a1 - a0) + kb))
        ((W.toNat - x.toNat) * (3 * (a1 - a0) + 9) + 1) e := by
  fun_induction colsMeter with
  | case1 P v ok x hx hx' bw hb hle hbw e1 pos hn hd l s q ih =>
    have cl := loadCols_work K hN hT n par sn pw A hpw hH P x bw (by omega) hbw hn v
    have cs := colLines_work M hN hT l.1 n par pw hpw P ok 0 x bw (by rw [u0, A.len]; omega) hd
    replace cl : l.1 = _ ∧ l.2.loads = _ ∧ l.2.stores = 0 ∧ l.2.steps = 0 ∧ l.2.turns ≤ _ ∧
      l.2.extra = 0 := cl
    replace cs : s.1 = _ ∧ s.2.loads = 0 ∧ s.2.stores = _ ∧ s.2.steps ≤ _ ∧ s.2.turns ≤ _ ∧
      s.2.extra ≤ e := cs
    obtain ⟨i1, i2⟩ := ih
    replace i2 : q.2.Within _ _ _ _ := i2
    rw [colsWord, dite_eq_left_of_eq_true (eq_true hx)]
    refine ⟨?_, ?_⟩
    · refine i1.trans ?_
      dsimp only
      rw [cs.1, cl.1]
    · have hr : bw.toNat ≤ W.toNat - x.toNat := by omega
      have := batch_split hr (a1 - a0)
      have := batch_split hr (ka * (a1 - a0) + kb)
      have := batch_split hr (3 * (a1 - a0) + 9)
      have : bw.toNat * (3 * (a1 - a0) + 9) = 3 * (bw.toNat * (a1 - a0)) + 9 * bw.toNat := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm bw.toNat 9]
      have := Nat.le_mul_of_pos_left (a1 - a0) pos
      have := Nat.mul_comm (a1 - a0) bw.toNat
      have er : W.toNat - (x + bw).toNat = W.toNat - x.toNat - bw.toNat := by omega
      rw [er] at i2
      have := i2.loads; have := i2.stores; have := i2.steps; have := i2.turns; have := i2.extra
      obtain ⟨-, cs⟩ := cs; rw [A.len] at cs
      constructor <;> simp only [Tally.seq] <;> omega
  | case2 P v ok x hx =>
    rw [colsWord, dite_eq_right_of_eq_false (eq_false hx)]
    have hc : W.toNat - x.toNat = 0 := by rw [USize.lt_iff_toNat_lt] at hx; omega
    refine ⟨rfl, ?_⟩
    rw [hc]
    constructor <;> simp [Tally.turn]

/-- `levelWord` with its tally; nine visits set up the machine words of the two axes. -/
def levelMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (r : Rect) (pw : Nat)
    (hW : r.x1 - r.x0 ≤ pw) (hH : (r.y1 - r.y0) * pw ≤ N) (hpw : pw < 1073741824)
    (hT1 : batch * (r.y1 - r.y0) ≤ T) (hT2 : r.x1 - r.x0 ≤ T) (P : Cells N)
    (v : Vector Int32 T) (ok : Bool) : (Cells N × Vector Int32 T × Bool) × Tally :=
  have hy : r.y1 - r.y0 < 1073741824 := by simp only [batch] at hT1; omega
  have epw : (USize.ofNat pw).toNat = pw := ofNat_small (by omega)
  have ew : (USize.ofNat (r.x1 - r.x0)).toNat = r.x1 - r.x0 := ofNat_small (by omega)
  have eh : (USize.ofNat (r.y1 - r.y0)).toNat = r.y1 - r.y0 := ofNat_small (by omega)
  let s := rowsMeter M hN hT _ _ _ (USize.ofNat pw) (axis_of r.x0 r.x1 (by omega)) hT2
    (by omega) (by omega) P v ok 0 (USize.ofNat (r.y1 - r.y0)) (fun y hy => by
      have := Nat.mul_le_mul_right pw (show y + 1 ≤ r.y1 - r.y0 by omega)
      rw [Nat.succ_mul] at this; rw [u0, epw]; omega)
  let t := colsMeter M hN hT _ _ _ (USize.ofNat pw) (USize.ofNat (r.x1 - r.x0))
    (axis_of r.y0 r.y1 hy) (by omega) (by rw [epw]; exact hH) (by omega) hT1 s.1.1 s.1.2.1 s.1.2.2 0
  (t.1, Tally.seq ⟨0, 0, 0, 9, 0⟩ (s.2.seq t.2))

/-- **One compiled level** on a `w × h` rectangle loads and stores each cell twice, once per
direction, and returns the plane, line and flag of `levelWord`. -/
theorem level_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (r : Rect) (pw : Nat)
    (hW : r.x1 - r.x0 ≤ pw) (hH : (r.y1 - r.y0) * pw ≤ N) (hpw : pw < 1073741824)
    (hT1 : batch * (r.y1 - r.y0) ≤ T) (hT2 : r.x1 - r.x0 ≤ T) (P : Cells N)
    (v : Vector Int32 T) (ok : Bool) :
    (levelMeter M hN hT r pw hW hH hpw hT1 hT2 P v ok).1 =
        levelWord K hN hT r pw hW hH hpw hT1 hT2 P v ok ∧
      (levelMeter M hN hT r pw hW hH hpw hT1 hT2 P v ok).2.Within
        (2 * (r.width * r.height))
        (r.height * (ka * r.width + kb) + r.width * (ka * r.height + kb))
        (4 * (r.width * r.height) + 3 * r.height + 9 * r.width + 11) e := by
  have ew : (USize.ofNat (r.x1 - r.x0)).toNat = r.width := ofNat_small (by omega)
  have eh : (USize.ofNat (r.y1 - r.y0)).toNat = r.height :=
    ofNat_small (by simp only [batch] at hT1; omega)
  unfold levelMeter levelWord
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [(cols_work M ..).1, (rows_work M ..).1]
  · generalize hs : rowsMeter M hN hT _ _ _ _ _ _ _ _ P v ok 0 _ _ = s
    have a : s.2.Within _ _ _ _ := hs ▸ (rows_work M ..).2
    generalize ht : colsMeter M hN hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ = t
    have b : t.2.Within _ _ _ _ := ht ▸ (cols_work M ..).2
    rw [eh] at a
    rw [ew, u0, Nat.sub_zero] at b
    change s.2.Within (r.height * r.width) (r.height * (ka * r.width + kb))
      (r.height * (r.width + 3) + 1) e at a
    change t.2.Within (r.width * r.height) (r.width * (ka * r.height + kb))
      (r.width * (3 * r.height + 9) + 1) e at b
    have := a.loads; have := a.stores; have := a.steps; have := a.turns; have := a.extra
    have := b.loads; have := b.stores; have := b.steps; have := b.turns; have := b.extra
    have := Nat.mul_comm r.height r.width
    have : r.height * (r.width + 3) = r.width * r.height + 3 * r.height := by
      rw [Nat.mul_add, Nat.mul_comm r.height 3, Nat.mul_comm r.height]
    have : r.width * (3 * r.height + 9) = 3 * (r.width * r.height) + 9 * r.width := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm r.width 9]
    constructor <;> simp only [Tally.seq] <;> omega

/-- `halfN` with its visits: one per recursion and one per halved coordinate. -/
def halfMeter (tc : Rect) : Nat → Rect × Nat
  | 0 => (tc, 1)
  | k + 1 => let q := halfMeter tc k; (halfRect q.1, q.2 + 5)

/-- Recomputing the rectangle of level `k` makes `5k + 1` visits. -/
theorem half_work (tc : Rect) : ∀ k, halfMeter tc k = (halfN tc k, 5 * k + 1)
  | 0 => rfl
  | k + 1 => by simp only [halfMeter, half_work tc k, halfN]; exact Prod.ext rfl (by dsimp only; omega)

/-- `levelsWord` with its tally. -/
def levelsMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (tc : Rect) (pw : Nat)
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : (tc.y1 - tc.y0) * pw ≤ N) (hpos : pw < 1073741824)
    (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    Nat → Cells N → Vector Int32 T → Bool → (Cells N × Bool) × Tally
  | 0, P, _, ok => ((P, ok), .turn)
  | k + 1, P, v, ok =>
    have hr := halfN_le tc k
    let s := levelMeter M hN hT (halfN tc k) pw (Nat.le_trans hr.1 hpw)
      (Nat.le_trans (Nat.mul_le_mul_right _ hr.2) hph) hpos
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT1) (Nat.le_trans hr.1 hT2) P v ok
    let q := levelsMeter M hN hT tc pw hpw hph hpos hT1 hT2 k s.1.1 s.1.2.1 s.1.2.2
    (q.1, Tally.turn.seq (Tally.seq ⟨0, 0, 0, (halfMeter tc k).2, 0⟩ (s.2.seq q.2)))

/-- Cells of the `nl` rectangles the levels run on, each counted once per direction. -/
def levelCells (tc : Rect) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * ((halfN tc k).width * (halfN tc k).height) + levelCells tc k

/-- No level is larger than the tile-component. -/
theorem levelCells_le (tc : Rect) : ∀ nl, levelCells tc nl ≤ nl * (2 * (tc.width * tc.height))
  | 0 => Nat.zero_le _
  | k + 1 => by
    have hr := halfN_le tc k
    have : (halfN tc k).width * (halfN tc k).height ≤ tc.width * tc.height :=
      Nat.mul_le_mul hr.1 hr.2
    have := levelCells_le tc k
    rw [levelCells, Nat.add_one_mul k]; omega

/-- **All compiled levels** load and store exactly `levelCells` cells and return the plane and
flag of `levelsWord`. Steps and tests are linear in the area per level. -/
theorem levels_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (tc : Rect) (pw : Nat)
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : (tc.y1 - tc.y0) * pw ≤ N) (hpos : pw < 1073741824)
    (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T)
    (w0 : 0 < tc.width) (h0 : 0 < tc.height) : ∀ (nl : Nat) (P : Cells N) (v : Vector Int32 T)
    (ok : Bool),
    (levelsMeter M hN hT tc pw hpw hph hpos hT1 hT2 nl P v ok).1 =
        levelsWord K hN hT tc pw hpw hph hpos hT1 hT2 nl P v ok ∧
      (levelsMeter M hN hT tc pw hpw hph hpos hT1 hT2 nl P v ok).2.Within (levelCells tc nl)
        (nl * (2 * (ka + kb) * (tc.width * tc.height)))
        (nl * (5 * nl + 16 * (tc.width * tc.height) + 13) + 1) e
  | 0, P, v, ok => by
    refine ⟨rfl, ?_⟩
    constructor <;> simp [levelsMeter, Tally.turn, levelCells]
  | k + 1, P, v, ok => by
    have hr := halfN_le tc k
    unfold levelsMeter levelsWord
    dsimp only
    generalize hs : levelMeter M hN hT (halfN tc k) pw _ _ _ _ _ P v ok = s
    have a := level_work M hN hT (halfN tc k) pw (Nat.le_trans hr.1 hpw)
      (Nat.le_trans (Nat.mul_le_mul_right _ hr.2) hph) hpos
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT1) (Nat.le_trans hr.1 hT2) P v ok
    rw [hs] at a
    obtain ⟨a1, a2⟩ := a
    have b := levels_work M hN hT tc pw hpw hph hpos hT1 hT2 w0 h0 k s.1.1 s.1.2.1 s.1.2.2
    refine ⟨b.1.trans (by rw [a1]), ?_⟩
    obtain ⟨-, b⟩ := b
    generalize levelsMeter M hN hT tc pw hpw hph hpos hT1 hT2 k s.1.1 s.1.2.1 s.1.2.2 = q at b ⊢
    have := a2.loads; have := a2.stores; have := a2.steps; have := a2.turns; have := a2.extra
    have := b.loads; have := b.stores; have := b.steps; have := b.turns; have := b.extra
    have hw : (halfN tc k).width ≤ tc.width := hr.1
    have hh : (halfN tc k).height ≤ tc.height := hr.2
    have wa := Nat.le_trans hw (Nat.le_mul_of_pos_right tc.width h0)
    have ha := Nat.le_trans hh (Nat.le_mul_of_pos_left tc.height w0)
    have ar := Nat.mul_le_mul hw hh
    have st : (halfN tc k).height * (ka * (halfN tc k).width + kb) +
        (halfN tc k).width * (ka * (halfN tc k).height + kb) ≤
          2 * (ka + kb) * (tc.width * tc.height) := by
      have e1 : (halfN tc k).height * (ka * (halfN tc k).width) =
          ka * ((halfN tc k).width * (halfN tc k).height) := by ac_rfl
      have e2 : (halfN tc k).width * (ka * (halfN tc k).height) =
          ka * ((halfN tc k).width * (halfN tc k).height) := by ac_rfl
      have := Nat.mul_le_mul_left ka ar
      have := Nat.mul_le_mul_right kb wa
      have := Nat.mul_le_mul_right kb ha
      have := Nat.mul_comm (tc.width * tc.height) kb
      rw [Nat.mul_add, Nat.mul_add, e1, e2, Nat.mul_assoc, Nat.add_mul]; omega
    have tu := Nat.mul_le_mul_left k
      (show 5 * k + 16 * (tc.width * tc.height) + 13 ≤
        5 * (k + 1) + 16 * (tc.width * tc.height) + 13 by omega)
    have := Nat.add_one_mul k (5 * (k + 1) + 16 * (tc.width * tc.height) + 13)
    have := Nat.add_one_mul k (2 * (ka + kb) * (tc.width * tc.height))
    constructor <;> simp only [Tally.seq, Tally.turn, half_work, levelCells] <;> omega

/-! ## The 5/3 line kernel -/

/-- `DWT53.fuseLine` with its tally. Two positions cost nine steps: three tests, two entries
read, two values computed and two checked for overflow. A last single position costs four. -/
def fuseMeter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst i : USize) (e h : Int32) (ok : Bool)
    (hd : ∀ m, i.toNat + m < n.toNat → dst.toNat + m * st.toNat < N) :
    (Cells N × Bool) × Tally :=
  if hi : i < n then
    have hi' : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hi
    have h0 := hd 0 (by omega)
    have i1 : (i + 1).toNat = i.toNat + 1 := uadd1 (by omega)
    have i2 : (i + 2).toNat = i.toNat + 2 := uadd2 (by omega)
    if hj : i + 1 < n then
      have hj' : i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      have h1 := hd 1 hj'
      have p1 : (vb + (i + 1)).toNat = vb.toNat + (i.toNat + 1) := by rw [uadd (by omega), i1]
      have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      let h' := if hk : i + 2 < n then
          v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega)
        else h
      let x := DWT53.updW h h' (v.uget (vb + (i + 1)) (by omega))
      let e' := x.toInt32
      let z := DWT53.prdW e e' h
      let P := P.uset dst z.toInt32 (by omega) hN
      let P := P.uset (dst + st) e' (by omega) hN
      let q := fuseMeter hN hT v n vb st hv hst P (dst + st + st) (i + 2) e' h'
        (ok && fits x && fits z)
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 2, 9, 0, 0⟩ q.2)
    else
      let z := DWT53.prdW e e h
      ((P.uset dst z.toInt32 (by omega) hN, ok && fits z), ⟨0, 1, 4, 0, 0⟩)
  else ((P, ok), ⟨0, 0, 1, 0, 0⟩)
termination_by n.toNat - i.toNat
decreasing_by rw [i2]; omega

private theorem fuse_work {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst i : USize) (e h : Int32) (ok : Bool)
    (hd : ∀ m, i.toNat + m < n.toNat → dst.toNat + m * st.toNat < N) :
    let m := fuseMeter hN hT v n vb st hv hst P dst i e h ok hd
    m.1 = DWT53.fuseLine hN hT v n vb st hv hst P dst i e h ok hd ∧ m.2.loads = 0 ∧
      m.2.stores = n.toNat - i.toNat ∧ m.2.steps ≤ 5 * (n.toNat - i.toNat) + 1 ∧
      m.2.turns = 0 ∧ m.2.extra = 0 := by
  dsimp only
  fun_induction fuseMeter with
  | case1 P dst i e h ok hd hi hi' h0 i1 i2 hj hj' h1 p1 t1 t2 h' x e' z P1 P2 q ih =>
    rw [DWT53.fuseLine, dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    obtain ⟨a, b⟩ := ih
    replace b : q.2.loads = 0 ∧ q.2.stores = _ ∧ q.2.steps ≤ _ ∧ q.2.turns = 0 ∧
      q.2.extra = 0 := b
    refine ⟨a, ?_⟩
    rw [i2] at b
    simp only [Tally.seq]
    omega
  | case2 P dst i e h ok hd hi hi' h0 i1 i2 hj z =>
    rw [DWT53.fuseLine, dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hj)]
    rw [USize.lt_iff_toNat_lt, i1] at hj
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> omega
  | case3 P dst i e h ok hd hi =>
    rw [DWT53.fuseLine, dite_eq_right_of_eq_false (eq_false hi)]
    rw [USize.lt_iff_toNat_lt] at hi
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> dsimp only <;> omega

/-- `DWT53.lineTo` with its tally. -/
def lineMeter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : (Cells N × Bool) × Tally :=
  if hn : 1 < n then
    have hn' : 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, u1] at hn; exact hn
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have p1 : (vb + 1).toNat = vb.toNat + 1 := uadd1 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    let a := v.uget vb (by omega)
    let b := v.uget (vb + 1) (by omega)
    if par = 0 then
      let x := DWT53.updW b b a
      let q := fuseMeter hN hT v n vb st hv hst (P.uset dst x.toInt32 (by omega) hN) (dst + st) 1
        x.toInt32 b (ok && fits x)
        (fun m hm => by have := hd (m + 1) (by rw [u1] at hm; omega); rw [Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 1, 6, 0, 0⟩ q.2)
    else
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      let h' := if hk : 2 < n then
          v.uget (vb + 2) (by
            rw [USize.lt_iff_toNat_lt, u2] at hk; rw [uadd2 (by omega)]; omega)
        else a
      let x := DWT53.updW a h' b
      let e := x.toInt32
      let z := DWT53.prdW e e a
      let P := P.uset dst z.toInt32 (by omega) hN
      let P := P.uset (dst + st) e (by omega) hN
      let q := fuseMeter hN hT v n vb st hv hst P (dst + st + st) 2 e h' (ok && fits x && fits z)
        (fun m hm => by
          have := hd (m + 2) (by rw [u2] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 2, 10, 0, 0⟩ q.2)
  else if h1 : n = 1 then
    have h1' : n.toNat = 1 := by rw [h1, u1]
    have h0 := hd 0 (by omega)
    let a := v.uget vb (by omega)
    ((P.uset dst (if par = 1 then a >>> 1 else a) (by omega) hN, ok), ⟨0, 1, 5, 0, 0⟩)
  else ((P, ok), ⟨0, 0, 2, 0, 0⟩)

/-- **The compiled 5/3 line kernel** (`DWT53.lineTo`) on `n` positions stores `n` cells in at
most `5n + 2` steps and holds no line entries of its own. -/
theorem line53_work {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) :
    let m := lineMeter hN hT v n par vb st hv hst P dst ok hd
    m.1 = DWT53.lineTo hN hT v n par vb st hv hst P dst ok hd ∧ m.2.loads = 0 ∧
      m.2.stores = n.toNat ∧ m.2.steps ≤ 5 * n.toNat + 2 ∧ m.2.turns = 0 ∧ m.2.extra ≤ 0 := by
  dsimp only
  unfold lineMeter DWT53.lineTo
  by_cases hn : 1 < n
  · have hn' : 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, u1] at hn; exact hn
    rw [dite_eq_left_of_eq_true (eq_true hn), dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only
    split
    · generalize hq : fuseMeter .. = q
      have w := hq ▸ fuse_work ..
      refine ⟨w.1, ?_⟩
      obtain ⟨-, w⟩ := w
      rw [u1] at w
      simp only [Tally.seq]; omega
    · generalize hq : fuseMeter .. = q
      have w := hq ▸ fuse_work ..
      refine ⟨w.1, ?_⟩
      obtain ⟨-, w⟩ := w
      rw [u2] at w
      simp only [Tally.seq]; omega
  · rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_right_of_eq_false (eq_false hn)]
    rw [USize.lt_iff_toNat_lt, u1] at hn
    split
    · rename_i h1
      have : n.toNat = 1 := by rw [h1, u1]
      refine ⟨rfl, rfl, ?_, ?_, rfl, Nat.le_refl _⟩ <;> dsimp only <;> omega
    · rename_i h1
      have : n.toNat ≠ 1 := fun h => h1 (USize.toNat_inj.mp (by rw [h, u1]))
      refine ⟨rfl, rfl, ?_, ?_, rfl, Nat.le_refl _⟩ <;> dsimp only <;> omega

/-- The metered 5/3 kernel. -/
def metered53 : Metered (@DWT53.lineTo) 5 2 0 where
  run := @lineMeter
  value := fun _ _ hN hT v n par vb st hv hst P dst ok hd =>
    (line53_work hN hT v n par vb st hv hst P dst ok hd).1
  cost := fun _ _ hN hT v n par vb st hv hst P dst ok hd =>
    (line53_work hN hT v n par vb st hv hst P dst ok hd).2

/-! ## The 9/7 line kernel -/

/-- `DWT97.sweep97` with its tally. Two positions cost 17 steps: three tests, two entries read,
six values computed and six checked for overflow. The two exits cost eleven and six. -/
def sweepMeter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst i : USize) (s d g b : Int32) (acc : UInt64) (h2 : 2 ≤ i.toNat)
    (hin : i.toNat ≤ n.toNat)
    (hd : ∀ m, i.toNat + m < n.toNat + 2 → dst.toNat + m * st.toNat < N) :
    (Cells N × Bool) × Tally :=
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
          DWT97.scaleW DWT97.invKW (v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega))
        else s.toInt64
      let s' := xs.toInt32
      let xe := DWT97.scaleW DWT97.kW
        (v.uget (vb + (i + 1)) (by rw [uadd (by omega), i1]; omega))
      let xd := DWT97.liftW DWT97.mDeltaW s s' xe.toInt32
      let d' := xd.toInt32
      let xg := DWT97.liftW DWT97.mGammaW d d' s
      let g' := xg.toInt32
      let xb := DWT97.liftW DWT97.mBetaW g g' d
      let b' := xb.toInt32
      let xa := DWT97.liftW DWT97.mAlphaW b b' g
      let P := P.uset dst xa.toInt32 (by omega) hN
      let P := P.uset (dst + st) b' (by omega) hN
      let q := sweepMeter hN hT v n vb st hv hst P (dst + st + st) (i + 2) s' d' g' b'
        (acc ||| DWT97.spill xs ||| DWT97.spill xe ||| DWT97.spill xd ||| DWT97.spill xg |||
          DWT97.spill xb ||| DWT97.spill xa)
        (by omega) (by omega)
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 2, 17, 0, 0⟩ q.2)
    else
      let xg := DWT97.liftW DWT97.mGammaW d d s
      let g' := xg.toInt32
      let xb := DWT97.liftW DWT97.mBetaW g g' d
      let b' := xb.toInt32
      let xa := DWT97.liftW DWT97.mAlphaW b b' g
      let xz := DWT97.liftW DWT97.mAlphaW b' b' g'
      let P := P.uset dst xa.toInt32 (by omega) hN
      let P := P.uset (dst + st) b' (by omega) hN
      ((P.uset (dst + st + st) xz.toInt32 (by omega) hN,
        (acc ||| DWT97.spill xg ||| DWT97.spill xb ||| DWT97.spill xa ||| DWT97.spill xz) == 0),
        ⟨0, 3, 11, 0, 0⟩)
  else
    let xb := DWT97.liftW DWT97.mBetaW g g d
    let b' := xb.toInt32
    let xa := DWT97.liftW DWT97.mAlphaW b b' g
    let P := P.uset dst xa.toInt32 (by omega) hN
    ((P.uset (dst + st) b' (by omega) hN,
      (acc ||| DWT97.spill xb ||| DWT97.spill xa) == 0), ⟨0, 2, 6, 0, 0⟩)
termination_by n.toNat - i.toNat
decreasing_by rw [i2]; omega

private theorem sweep_work {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst i : USize) (s d g b : Int32) (acc : UInt64)
    (h2 : 2 ≤ i.toNat) (hin : i.toNat ≤ n.toNat)
    (hd : ∀ m, i.toNat + m < n.toNat + 2 → dst.toNat + m * st.toNat < N) :
    let m := sweepMeter hN hT v n vb st hv hst P dst i s d g b acc h2 hin hd
    m.1 = DWT97.sweep97 hN hT v n vb st hv hst P dst i s d g b acc h2 hin hd ∧ m.2.loads = 0 ∧
      m.2.stores = n.toNat - i.toNat + 2 ∧ m.2.steps ≤ 9 * (n.toNat - i.toNat) + 6 ∧
      m.2.turns = 0 ∧ m.2.extra = 0 := by
  dsimp only
  fun_induction sweepMeter with
  | case1 P dst i s d g b acc h2 hin hd d0 d1 t1 hi hi' i1 i2 d2 t2 hj hj' xs s' xe xd d' xg g' xb
      b' xa P1 P2 q ih =>
    rw [DWT97.sweep97, dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    obtain ⟨a, b⟩ := ih
    replace b : q.2.loads = 0 ∧ q.2.stores = _ ∧ q.2.steps ≤ _ ∧ q.2.turns = 0 ∧
      q.2.extra = 0 := b
    refine ⟨a, ?_⟩
    rw [i2] at b
    simp only [Tally.seq]
    omega
  | case2 P dst i s d g b acc h2 hin hd d0 d1 t1 hi hi' i1 i2 d2 t2 hj =>
    rw [DWT97.sweep97, dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false hj)]
    rw [USize.lt_iff_toNat_lt, i1] at hj
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> omega
  | case3 P dst i s d g b acc h2 hin hd d0 d1 t1 hi =>
    rw [DWT97.sweep97, dite_eq_right_of_eq_false (eq_false hi)]
    rw [USize.lt_iff_toNat_lt] at hi
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> dsimp only <;> omega

/-- `DWT97.shortStore` with its tally: a test and an entry read per cell, and a last test. -/
def shortStoreMeter {N k : Nat} (hN : N < 1073741824) (w : Vector Int32 k) (st : USize)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (m : Nat)
    (hd : ∀ j, m + j < k → dst.toNat + j * st.toNat < N) : Cells N × Tally :=
  if h : m < k then
    have d0 := hd 0 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    let q := shortStoreMeter hN w st hst (P.uset dst w[m] (by omega) hN) (dst + st) (m + 1)
      (fun j hj => by have := hd (j + 1) (by omega); rw [Nat.succ_mul] at this; omega)
    (q.1, Tally.seq ⟨0, 1, 2, 0, 0⟩ q.2)
  else (P, ⟨0, 0, 1, 0, 0⟩)
termination_by k - m

private theorem shortStore_work {N k : Nat} (hN : N < 1073741824) (w : Vector Int32 k)
    (st : USize) (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (m : Nat)
    (hd : ∀ j, m + j < k → dst.toNat + j * st.toNat < N) :
    shortStoreMeter hN w st hst P dst m hd =
      (DWT97.shortStore hN w st hst P dst m hd, ⟨0, k - m, 2 * (k - m) + 1, 0, 0⟩) := by
  fun_induction shortStoreMeter with
  | case1 P dst m hd h d0 t1 q ih =>
    rw [DWT97.shortStore, dite_eq_left_of_eq_true (eq_true h)]
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢
    rw [i2]
    simp only [Tally.seq, Tally.mk.injEq, Nat.max_self, and_true, true_and, Nat.add_zero]
    omega
  | case2 P dst m hd h =>
    rw [DWT97.shortStore, dite_eq_right_of_eq_false (eq_false h)]
    rw [show k - m = 0 by omega]

/-- `DWT97.shortTo` with its tally: the copy of the line reads and writes each entry, the
reference kernel runs on the copy (`WaveletCost.kernelL`), and the copy is stored. The copy's
`n` entries are the only line storage outside the shared buffer. -/
def shortMeter {N T : Nat} (hN : N < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : (Cells N × Bool) × Tally :=
  let r := WaveletCost.kernelL n.toNat par.toNat
    (Vector.ofFn fun k : Fin n.toNat => v[vb.toNat + k.val]) ok
  let s := shortStoreMeter hN r.value.1 st hst P dst 0 (fun j hj => hd j (by omega))
  ((s.1, r.value.2), Tally.seq ⟨0, 0, 2 * n.toNat + r.visits, 0, n.toNat⟩ s.2)

private theorem short_work {N T : Nat} (hN : N < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) :
    let m := shortMeter hN v n par vb st hv hst P dst ok hd
    m.1 = DWT97.shortTo hN v n par vb st hv hst P dst ok hd ∧ m.2.loads = 0 ∧
      m.2.stores = n.toNat ∧ m.2.steps ≤ 27 * n.toNat + 7 ∧ m.2.turns = 0 ∧
      m.2.extra = n.toNat := by
  dsimp only
  unfold shortMeter DWT97.shortTo
  dsimp only
  generalize WaveletCost.kernelL n.toNat par.toNat _ ok = r
  obtain ⟨_, c, rfl, hc⟩ := r
  rw [shortStore_work]
  refine ⟨rfl, ?_⟩
  simp only [Tally.seq, true_and]
  omega

/-- `DWT97.lineTo97` with its tally. The even start costs three tests, four entries read, eight
values and eight checks; the odd start four, five, eleven and eleven. -/
def line97Meter {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : (Cells N × Bool) × Tally :=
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
      let x0 := DWT97.scaleW DWT97.kW v0
      let x1 := DWT97.scaleW DWT97.invKW v1
      let x2 := DWT97.scaleW DWT97.kW v2
      let x3 := DWT97.scaleW DWT97.invKW v3
      let s1 := x1.toInt32
      let s3 := x3.toInt32
      let y0 := DWT97.liftW DWT97.mDeltaW s1 s1 x0.toInt32
      let y2 := DWT97.liftW DWT97.mDeltaW s1 s3 x2.toInt32
      let y1 := DWT97.liftW DWT97.mGammaW y0.toInt32 y2.toInt32 s1
      let g1 := y1.toInt32
      let z0 := DWT97.liftW DWT97.mBetaW g1 g1 y0.toInt32
      let q := sweepMeter hN hT v n vb st hv hst (P.uset dst z0.toInt32 (by omega) hN) (dst + st) 3
        s3 y2.toInt32 g1 z0.toInt32
        (acc ||| DWT97.spill x0 ||| DWT97.spill x1 ||| DWT97.spill x2 ||| DWT97.spill x3 |||
          DWT97.spill y0 ||| DWT97.spill y2 ||| DWT97.spill y1 ||| DWT97.spill z0)
        (by rw [u3]; omega) (by rw [u3]; omega)
        (fun m hm => by
          have := hd (m + 1) (by rw [u3] at hm; omega); rw [Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 1, 23, 0, 0⟩ q.2)
    else
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        have := hd 2 (by omega)
        rw [uadd (by omega), t1]
      let x0 := DWT97.scaleW DWT97.invKW v0
      let x1 := DWT97.scaleW DWT97.kW v1
      let x2 := DWT97.scaleW DWT97.invKW v2
      let x3 := DWT97.scaleW DWT97.kW v3
      let s0 := x0.toInt32
      let s2 := x2.toInt32
      let x4 : Int64 := if hk : 4 < n then
          DWT97.scaleW DWT97.invKW (v.uget (vb + 4) (by
            rw [USize.lt_iff_toNat_lt, u4] at hk; rw [uadd (by rw [u4]; omega), u4]; omega))
        else s2.toInt64
      let s4 := x4.toInt32
      let y1 := DWT97.liftW DWT97.mDeltaW s0 s2 x1.toInt32
      let y3 := DWT97.liftW DWT97.mDeltaW s2 s4 x3.toInt32
      let y0 := DWT97.liftW DWT97.mGammaW y1.toInt32 y1.toInt32 s0
      let y2 := DWT97.liftW DWT97.mGammaW y1.toInt32 y3.toInt32 s2
      let g0 := y0.toInt32
      let g2 := y2.toInt32
      let z1 := DWT97.liftW DWT97.mBetaW g0 g2 y1.toInt32
      let b1 := z1.toInt32
      let z0 := DWT97.liftW DWT97.mAlphaW b1 b1 g0
      let P := P.uset dst z0.toInt32 (by omega) hN
      let P := P.uset (dst + st) b1 (by omega) hN
      let q := sweepMeter hN hT v n vb st hv hst P (dst + st + st) 4 s4 y3.toInt32 g2 b1
        (acc ||| DWT97.spill x0 ||| DWT97.spill x1 ||| DWT97.spill x2 ||| DWT97.spill x3 |||
          DWT97.spill x4 ||| DWT97.spill y1 ||| DWT97.spill y3 ||| DWT97.spill y0 |||
          DWT97.spill y2 ||| DWT97.spill z1 ||| DWT97.spill z0)
        (by rw [u4]; omega) (by rw [u4]; omega)
        (fun m hm => by
          have := hd (m + 2) (by rw [u4] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
      (q.1, Tally.seq ⟨0, 2, 31, 0, 0⟩ q.2)
  else
    let q := shortMeter hN v n par vb st hv hst P dst ok hd
    (q.1, Tally.seq ⟨0, 0, 1, 0, 0⟩ q.2)

/-- **The compiled 9/7 line kernel** (`DWT97.lineTo97`) on `n` positions stores `n` cells in at
most `9n + 62` steps. The constant pays for `kernel97` on a line of fewer than four positions,
whose copy of at most three entries is the kernel's only storage. -/
theorem line97_work {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) :
    let m := line97Meter hN hT v n par vb st hv hst P dst ok hd
    m.1 = DWT97.lineTo97 hN hT v n par vb st hv hst P dst ok hd ∧ m.2.loads = 0 ∧
      m.2.stores = n.toNat ∧ m.2.steps ≤ 9 * n.toNat + 62 ∧ m.2.turns = 0 ∧ m.2.extra ≤ 3 := by
  dsimp only
  unfold line97Meter DWT97.lineTo97
  by_cases hn : 3 < n
  · have hn' : 3 < n.toNat := by rw [USize.lt_iff_toNat_lt, u3] at hn; exact hn
    rw [dite_eq_left_of_eq_true (eq_true hn), dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only
    by_cases hp : par = 0
    · rw [ite_eq_left hp, ite_eq_left hp]
      generalize hq : sweepMeter .. = q
      have w := hq ▸ sweep_work ..
      refine ⟨w.1, ?_⟩
      obtain ⟨-, w⟩ := w
      rw [u3] at w
      simp only [Tally.seq]; omega
    · rw [ite_eq_right hp, ite_eq_right hp]
      generalize hq : sweepMeter .. = q
      have w := hq ▸ sweep_work ..
      refine ⟨w.1, ?_⟩
      obtain ⟨-, w⟩ := w
      rw [u4] at w
      simp only [Tally.seq]; omega
  · rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_right_of_eq_false (eq_false hn)]
    rw [USize.lt_iff_toNat_lt, u3] at hn
    have w := short_work hN v n par vb st hv hst P dst ok hd
    refine ⟨w.1, ?_⟩
    obtain ⟨-, w⟩ := w
    simp only [Tally.seq]; omega

/-- The metered 9/7 kernel. -/
def metered97 : Metered (@DWT97.lineTo97) 9 62 3 where
  run := @line97Meter
  value := fun _ _ hN hT v n par vb st hv hst P dst ok hd =>
    (line97_work hN hT v n par vb st hv hst P dst ok hd).1
  cost := fun _ _ hN hT v n par vb st hv hst P dst ok hd =>
    (line97_work hN hT v n par vb st hv hst P dst ok hd).2

/-! ## The whole transform -/

/-- Visits of a transform, and the largest number of 8-byte line entries it holds at once. -/
structure Usage where
  /-- Visits, in the unit of `Tally.visits`. -/
  visits : Nat
  /-- Line entries held at once, 8 bytes each. -/
  entries : Nat

/-- The planes that take the word loops; the others run the reference transform. -/
abbrev Small (p : Plane) : Prop :=
  p.width * p.height < 1073741824 ∧ max p.width (batch * p.height) < 1073741824

/-- `idwtWord` with its usage. Filling the line buffer is one visit per entry. The reference
transform, for large planes, brings its own usage. -/
def transformMeter {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    (slow : Unit → Option Plane × Usage) (p : Plane) (tc : Rect) (nl : Nat) :
    Option Plane × Usage :=
  if hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    if p.width = 0 ∨ p.height = 0 then (some p, ⟨2, 0⟩)
    else
      let N := p.width * p.height
      let T := max p.width (batch * p.height)
      if hg : N < 1073741824 ∧ T < 1073741824 then
        let s := levelsMeter M hg.1 hg.2 tc p.width (by omega)
          (by rw [← hw.2, Nat.mul_comm]; exact Nat.le_refl _)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg.2)
          (by rw [← hw.2]; exact Nat.le_max_right _ _)
          (by rw [← hw.1]; exact Nat.le_max_left _ _)
          nl ⟨p.data, p.size_eq⟩ (Vector.replicate T 0) true
        (if s.1.2 then
            some { width := p.width, height := p.height, data := s.1.1.1, size_eq := s.1.1.2 }
          else none, ⟨3 + T + s.2.visits, T + s.2.extra⟩)
      else
        let q := slow ()
        (q.1, ⟨3 + q.2.visits, q.2.entries⟩)
  else (none, ⟨1, 0⟩)

/-- Visits of the word loops on area `A` with `D` levels, for a kernel of `ka · n + kb` steps. -/
def lineBudget (ka kb A D : Nat) : Nat := 4 + 8 * A + D * (5 * D + (34 + 2 * (ka + kb)) * A + 13)

private theorem lineBudget_mono {ka kb A B C D : Nat} (h : A ≤ B) (d : C ≤ D) :
    lineBudget ka kb A C ≤ lineBudget ka kb B D := by
  unfold lineBudget
  have a := Nat.mul_le_mul_left (34 + 2 * (ka + kb)) h
  have := Nat.mul_le_mul d (show 5 * C + (34 + 2 * (ka + kb)) * A + 13 ≤
    5 * D + (34 + 2 * (ka + kb)) * B + 13 by omega)
  omega

private theorem buffer_le {w h : Nat} (w0 : 0 < w) (h0 : 0 < h) :
    max w (batch * h) ≤ 8 * (w * h) := by
  have := Nat.le_mul_of_pos_left h w0
  have := Nat.le_mul_of_pos_right w h0
  unfold batch; omega

/-- **The shared compiled transform**, for any metered kernel: it returns the result of
`idwtWord`; on a small plane it makes at most `lineBudget` visits and holds the one line buffer
of `max width (batch · height)` entries and the kernel's own; a large plane costs three tests
and the reference transform. -/
theorem transform_work {K : LineKernel} {ka kb e : Nat} (M : Metered K ka kb e)
    (slow : Unit → Option Plane × Usage) (p : Plane) (tc : Rect) (nl : Nat) :
    (transformMeter M slow p tc nl).1 = idwtWord K (fun u => (slow u).1) p tc nl ∧
      (Small p → (transformMeter M slow p tc nl).2.visits ≤
          lineBudget ka kb (tc.width * tc.height) nl ∧
        (transformMeter M slow p tc nl).2.entries ≤ WaveletCost.scratchCells p tc + e) ∧
      (¬ Small p → (transformMeter M slow p tc nl).2.visits ≤ 3 + (slow ()).2.visits ∧
        (transformMeter M slow p tc nl).2.entries ≤ (slow ()).2.entries) := by
  unfold transformMeter idwtWord
  split
  · rename_i hw
    have hw' : p.width = tc.width ∧ p.height = tc.height := hw
    split
    · refine ⟨rfl, fun _ => ⟨?_, Nat.zero_le _⟩, fun _ => ⟨?_, Nat.zero_le _⟩⟩
      · unfold lineBudget; dsimp only; omega
      · dsimp only; omega
    · rename_i hz
      dsimp only
      split
      · rename_i hg
        refine ⟨?_, fun _ => ?_, fun h => absurd hg h⟩
        · exact congrArg (fun s : Cells (p.width * p.height) × Bool =>
              if s.2 then some (⟨p.width, p.height, s.1.1, s.1.2⟩ : Plane) else none)
            (levels_work M hg.1 hg.2 tc p.width _ _ _ _ _ (by omega) (by omega) nl _ _ _).1
        · dsimp only
          generalize hs : levelsMeter M hg.1 hg.2 tc p.width _ _ _ _ _ nl _ _ true = s
          have w : s.2.Within _ _ _ _ := hs ▸ (levels_work M hg.1 hg.2 tc p.width _ _ _ _ _
            (by omega) (by omega) nl _ _ _).2
          have := w.loads; have := w.stores; have := w.steps; have := w.turns; have := w.extra
          have := levelCells_le tc nl
          have := buffer_le (w := p.width) (h := p.height) (by omega) (by omega)
          have ar : p.width * p.height = tc.width * tc.height := by rw [hw'.1, hw'.2]
          have sum : nl * (5 * nl + (34 + 2 * (ka + kb)) * (tc.width * tc.height) + 13) =
              9 * (nl * (2 * (tc.width * tc.height))) +
              nl * (2 * (ka + kb) * (tc.width * tc.height)) +
              nl * (5 * nl + 16 * (tc.width * tc.height) + 13) := by
            rw [Nat.mul_left_comm 9, ← Nat.mul_add, ← Nat.mul_add, Nat.add_mul 34]
            congr 1; omega
          refine ⟨?_, ?_⟩
          · unfold lineBudget Tally.visits; omega
          · unfold WaveletCost.scratchCells
            rw [ite_eq_left hw', ite_eq_right hz]; omega
      · rename_i hg
        exact ⟨rfl, fun h => absurd h hg, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · refine ⟨rfl, fun _ => ⟨?_, Nat.zero_le _⟩, fun _ => ⟨?_, Nat.zero_le _⟩⟩
    · unfold lineBudget; dsimp only; omega
    · dsimp only; omega

/-- The compiled transform that the component dispatcher calls. -/
abbrev word (irrev : Bool) := if irrev then DWT97.idwt97Word else DWT53.idwt53Word

/-- The reference transform with the visits of its own meter. Its line storage is charged as
`scratchCells` entries of 8 bytes; `Compact` counts that many packed 4-byte cells for the 5/3
and uses it as a bound for a 9/7 line. -/
def referenceMeter (irrev : Bool) (p : Plane) (tc : Rect) (nl : Nat) : Option Plane × Usage :=
  let r := WaveletCost.compactRun irrev p tc nl
  (r.value, ⟨r.visits, WaveletCost.scratchCells p tc⟩)

/-- `idwt53Word` or `idwt97Word` with its usage. -/
def wordMeter (irrev : Bool) (p : Plane) (tc : Rect) (nl : Nat) : Option Plane × Usage :=
  if irrev then transformMeter metered97 (fun _ => referenceMeter true p tc nl) p tc nl
  else transformMeter metered53 (fun _ => referenceMeter false p tc nl) p tc nl

/-- Visits of the word loops: `4 + 8A + D(5D + 48A + 13)` for the 5/3 and
`4 + 8A + D(5D + 176A + 13)` for the 9/7. -/
def wordBudget (irrev : Bool) (A D : Nat) : Nat :=
  if irrev then lineBudget 9 62 A D else lineBudget 5 2 A D

/-- On a nonempty area the word loops stay under the ceiling of the reference meter. -/
theorem wordBudget_le (irrev : Bool) {A : Nat} (D : Nat) (h : 0 < A) :
    wordBudget irrev A D ≤ WaveletCost.compactBudget A D := by
  have a := Nat.mul_le_mul_left D (show 5 * D + 48 * A + 13 ≤ 5 * D + 4500 * A + 5 by omega)
  have b := Nat.mul_le_mul_left D (show 5 * D + 176 * A + 13 ≤ 5 * D + 4500 * A + 5 by omega)
  unfold wordBudget lineBudget WaveletCost.compactBudget
  cases irrev <;> simp <;> omega

/-- **The compiled inverse transforms** `idwt53Word` and `idwt97Word`: the meter returns their
result, which is that of the reference transform. A small plane stays within `wordBudget`; a
large one costs three tests more than the reference meter counts. Either way at most
`scratchCells + 3` line entries are held at once. -/
theorem word_work (irrev : Bool) (p : Plane) (r : Rect) (nl A D : Nat)
    (ha : r.width * r.height ≤ A) (hd : nl ≤ D) :
    (wordMeter irrev p r nl).1 = word irrev p r nl ∧
      word irrev p r nl = WaveletCost.fast irrev p r nl ∧
      (Small p → (wordMeter irrev p r nl).2.visits ≤ wordBudget irrev A D) ∧
      (¬ Small p → (wordMeter irrev p r nl).2.visits ≤
        3 + (WaveletCost.compactRun irrev p r nl).visits) ∧
      (wordMeter irrev p r nl).2.entries ≤
        WaveletCost.scratchCells p r + (if irrev then 3 else 0) := by
  cases irrev
  · have t := transform_work metered53 (fun _ => referenceMeter false p r nl) p r nl
    refine ⟨t.1.trans ?_, (congrFun (congrFun (congrFun DWT53.idwt53Fast_eq_word p) r) nl).symm,
      fun h => Nat.le_trans (t.2.1 h).1 (lineBudget_mono ha hd), fun h => (t.2.2 h).1, ?_⟩
    · exact congrArg (fun s => idwtWord (@DWT53.lineTo) s p r nl)
        (funext fun _ => (WaveletCost.compactRun false p r nl).erase)
    · by_cases h : Small p
      · exact (t.2.1 h).2
      · exact (t.2.2 h).2
  · have t := transform_work metered97 (fun _ => referenceMeter true p r nl) p r nl
    refine ⟨t.1.trans ?_, (congrFun (congrFun (congrFun DWT97.idwt97Fast_eq_word p) r) nl).symm,
      fun h => Nat.le_trans (t.2.1 h).1 (lineBudget_mono ha hd), fun h => (t.2.2 h).1, ?_⟩
    · exact congrArg (fun s => idwtWord (@DWT97.lineTo97) s p r nl)
        (funext fun _ => (WaveletCost.compactRun true p r nl).erase)
    · by_cases h : Small p
      · exact (t.2.1 h).2
      · exact Nat.le_trans (t.2.2 h).2 (Nat.le_add_right _ _)

/-- **Compiled against reference**: on every plane the compiled transform makes at most three
visits more than the ceiling `compact_work` proves for the reference one. -/
theorem word_visits (irrev : Bool) (p : Plane) (r : Rect) (nl A D : Nat)
    (ha : r.width * r.height ≤ A) (hd : nl ≤ D) (h0 : 0 < A) :
    (wordMeter irrev p r nl).2.visits ≤ WaveletCost.compactBudget A D + 3 := by
  have w := word_work irrev p r nl A D ha hd
  by_cases h : Small p
  · exact Nat.le_trans (w.2.2.1 h) (Nat.le_trans (wordBudget_le irrev D h0) (Nat.le_add_right _ _))
  · have := w.2.2.2.1 h
    have := (WaveletCost.compact_work irrev p r nl A D ha hd).2.1
    omega

/-- **Line storage in bytes**: at most `64 · max width height + 24`, and at most twice the
packed scratch `scratchCells` plus those 24 bytes. -/
theorem word_bytes (irrev : Bool) (p : Plane) (r : Rect) (nl : Nat) :
    8 * (wordMeter irrev p r nl).2.entries ≤ 64 * max p.width p.height + 24 ∧
      8 * (wordMeter irrev p r nl).2.entries ≤ 2 * (4 * WaveletCost.scratchCells p r) + 24 := by
  have w := (word_work irrev p r nl _ _ (Nat.le_refl _) (Nat.le_refl _)).2.2.2.2
  have e : (if irrev then 3 else 0) ≤ 3 := by cases irrev <;> decide
  have s : WaveletCost.scratchCells p r ≤ 8 * max p.width p.height := by
    unfold WaveletCost.scratchCells batch; split <;> try split
    all_goals omega
  omega

end JPEG2000.Spec.Resources.Compiled.Wavelet
