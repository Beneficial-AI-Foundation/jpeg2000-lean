import JPEG2000.Tier1.Modes
import Spec.Resources.Tier1CompactWork

/-!
# Work of the Tier-1 register kernels (Plan.md §3 rule 3, §4 S3, §6; T.800 D.1–D.7)

The compiled passes run `Tier1.Kernel.kLoop` (task 8.2k). `kernelMeter` is that loop with a
counter: one unit for each stripe, column and row transition, plus the decisions the column start
or row step reports. The row steps below repeat the kernels with a counted decision (`tick`), so
erasing the counter gives the kernel the compiler runs. A decision itself shifts the registers at
most 15 times (`decision_shifts`).
-/

namespace JPEG2000.Spec.Resources.Compiled

open JPEG2000 JPEG2000.Tier1 JPEG2000.Tier1.Kernel JPEG2000.MQ.Kernel
open JPEG2000.Spec.Resources.Tier1Work (passBudget)

/-! ## The loop -/

/-- `Kernel.kLoop`, counting transitions and the work reported by `start` and `step`. -/
def kernelMeter (start : KS → USize → USize → KSpan × Nat) (step : KS → USize → KS × Nat)
    (st w left base rows cols top pending i : USize) (k : KS) : KS × Nat :=
  if h0 : pending = 0 then
    if h1 : cols = 0 then
      if h2 : left = 0 then (k, 0)
      else
        let q := kernelMeter start step st w (left - stripeRows left) (base + 4 * st)
          (stripeRows left) w base 0 0 k
        (q.1, q.2 + 1)
    else
      let r := start k top rows
      let q := kernelMeter start step st w left base rows (cols - 1) (top + 1) r.1.count r.1.index r.1.ks
      (q.1, q.2 + r.2 + 1)
  else
    let r := step k i
    let q := kernelMeter start step st w left base rows cols top (pending - 1) (i + st) r.1
    (q.1, q.2 + r.2 + 1)
termination_by (left.toNat, cols.toNat, pending.toNat)
decreasing_by
  · have h : left.toNat ≠ 0 := fun e => h2 (USize.toNat_inj.mp (by rw [e, lit0]))
    apply Prod.Lex.left
    rw [usub (by rw [stripeRows_toNat]; omega), stripeRows_toNat]; omega
  · have h : cols.toNat ≠ 0 := fun e => h1 (USize.toNat_inj.mp (by rw [e, lit0]))
    refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
    rw [usub (by rw [lit1]; omega), lit1]; omega
  · have h : pending.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by rw [e, lit0]))
    refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
    rw [usub (by rw [lit1]; omega), lit1]; omega

/-- Allowance for `left` rows of width `w` still to be scanned. -/
def rowsBudget (w left : Nat) : Nat := (left + 3) / 4 * (1 + 2 * w) + left * (3 * w)

/-- Erasing the counter leaves `kLoop`. -/
private theorem meter_value (start : KS → USize → USize → KSpan × Nat)
    (step : KS → USize → KS × Nat) (st w left base rows cols top pending i : USize) (k : KS) :
    (kernelMeter start step st w left base rows cols top pending i k).1 =
      kRun (fun k i n => (start k i n).1) (fun k i => (step k i).1)
        st w left base rows cols top pending i k := by
  fun_induction kernelMeter with
  | case1 => rw [kRun, kLoop]; simp
  | case2 left base rows top i k h2 q ih =>
    rw [kRun, kLoop]; simp only [↓reduceDIte, h2]; exact ih
  | case3 left base rows cols top i k h1 r q ih =>
    rw [kRun, kLoop]; simp only [↓reduceDIte, h1]; exact ih
  | case4 left base rows cols top pending i k h0 r q ih =>
    rw [kRun, kLoop]; simp only [↓reduceDIte, h0]; exact ih

private theorem meter_bound (start : KS → USize → USize → KSpan × Nat)
    (step : KS → USize → KS × Nat)
    (hstart : ∀ k i n, (start k i n).2 + 3 * (start k i n).1.count.toNat ≤ 3 * n.toNat + 1)
    (hstep : ∀ k i, (step k i).2 ≤ 2) (st w left base rows cols top pending i : USize) (k : KS) :
    (kernelMeter start step st w left base rows cols top pending i k).2 ≤
      3 * pending.toNat + cols.toNat * (3 * rows.toNat + 2) + rowsBudget w.toNat left.toNat := by
  fun_induction kernelMeter with
  | case1 => exact Nat.zero_le _
  | case2 left base rows top i k h2 q ih =>
    have h : left.toNat ≠ 0 := fun e => h2 (USize.toNat_inj.mp (by rw [e, lit0]))
    have hs := stripeRows_toNat left
    have hd : (left - stripeRows left).toNat = left.toNat - min 4 left.toNat := by
      rw [usub (by rw [hs]; omega), hs]
    rw [hs, hd] at ih
    simp only [lit0, Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at ih ⊢
    generalize left.toNat = l at *
    generalize w.toNat = n at *
    have e1 : (l + 3) / 4 = (l - min 4 l + 3) / 4 + 1 := by omega
    have e2 : l = (l - min 4 l) + min 4 l := by omega
    have e3 : l * (3 * n) = (l - min 4 l) * (3 * n) + min 4 l * (3 * n) := by
      rw [← Nat.add_mul, ← e2]
    have e4 : n * (3 * min 4 l + 2) = min 4 l * (3 * n) + 2 * n := by
      rw [Nat.mul_add, Nat.mul_comm n 2, Nat.mul_left_comm n 3, Nat.mul_left_comm _ 3,
        Nat.mul_comm n]
    unfold rowsBudget at ih ⊢
    rw [e1, Nat.succ_mul, e3]
    rw [e4] at ih
    change q.2 + 1 ≤ _
    change q.2 ≤ _ at ih
    omega
  | case3 left base rows cols top i k h1 r q ih =>
    have h : cols.toNat ≠ 0 := fun e => h1 (USize.toNat_inj.mp (by rw [e, lit0]))
    have hd : (cols - 1).toNat = cols.toNat - 1 := by rw [usub (by rw [lit1]; omega), lit1]
    have hs := hstart k top rows
    obtain ⟨c, hc⟩ : ∃ c, cols.toNat = c + 1 := ⟨cols.toNat - 1, by omega⟩
    rw [hd, hc, Nat.add_sub_cancel] at ih
    rw [hc, Nat.add_mul c 1, lit0]
    change q.2 + r.2 + 1 ≤ _
    change r.2 + 3 * r.1.count.toNat ≤ _ at hs
    change q.2 ≤ _ at ih
    omega
  | case4 left base rows cols top pending i k h0 r q ih =>
    have h : pending.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by rw [e, lit0]))
    have hd : (pending - 1).toNat = pending.toNat - 1 := by rw [usub (by rw [lit1]; omega), lit1]
    have hs := hstep k i
    rw [hd] at ih
    change q.2 + r.2 + 1 ≤ _
    change r.2 ≤ 2 at hs
    change q.2 ≤ _ at ih
    omega

/-! ## Counted decisions -/

/-- One MQ decision, counted. -/
private def tick (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (k : KS × Nat)
    (i : USize) : KS × Nat := (decK data stop hs k.1 i, k.2 + 1)

/-- `sigK` with its sign decision counted. -/
private def sigT (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (vis : Bool) (k : KS × Nat) (i : USize) : KS × Nat :=
  let e := scU (rd k.1.fl i)
  let t := tick data stop hs k (e >>> 1).toUSize
  (⟨t.1.r, publish t.1.fl i st (t.1.r.bit != (e &&& 1 != 0)) vis,
    wr t.1.mags i (rd t.1.mags i + one)⟩, t.2)

private theorem sigT_eq (data stop hs st one vis k i) :
    sigT data stop hs st one vis k i = (sigK data stop hs st one vis k.1 i, k.2 + 1) := rfl

/-- `spK` with its decisions counted. -/
def spMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (g : Geo)
    (st : USize) (one : UInt32) (k : KS) (i : USize) : KS × Nat :=
  let f := rd k.fl i
  if (f &&& 0x10FF) - 1 < 0xFF then
    let t := tick data stop hs (k, 0) (zcU g.zc g.hzc f)
    if t.1.r.bit then sigT data stop hs st one true t i
    else (⟨t.1.r, wr t.1.fl i (f ||| VIS), t.1.mags⟩, t.2)
  else (k, 0)

/-- `mrK` with its decision counted. -/
def mrMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (one : UInt32)
    (k : KS) (i : USize) : KS × Nat :=
  let f := rd k.fl i
  if f &&& (SIG ||| VIS) == SIG then
    let t := tick data stop hs (k, 0)
      (if f &&& REF != 0 then 16 else if f &&& SIG_NBRS != 0 then 15 else 14)
    (⟨t.1.r, wr t.1.fl i (f ||| REF),
      wr t.1.mags i (rd t.1.mags i + (if t.1.r.bit then one else 0))⟩, t.2)
  else (k, 0)

/-- `cuK` with its decisions counted. -/
def cuMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (g : Geo)
    (st : USize) (one : UInt32) (k : KS) (i : USize) : KS × Nat :=
  let f := rd k.fl i
  if f &&& (SIG ||| VIS) == 0 then
    let t := tick data stop hs (k, 0) (zcU g.zc g.hzc f)
    if t.1.r.bit then sigT data stop hs st one false t i else t
  else if f &&& VIS == 0 then (k, 0)
  else (⟨k.r, wr k.fl i (f &&& ~~~VIS), k.mags⟩, 0)

/-- `cuStart` with the run-length, position and sign decisions counted. -/
def runMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (k : KS) (i rows : USize) : KSpan × Nat :=
  if rlU k.fl st i rows then
    let t := tick data stop hs (k, 0) 17
    if t.1.r.bit then
      let t1 := tick data stop hs t 18
      let t0 := tick data stop hs t1 18
      let j := if t1.1.r.bit then (if t0.1.r.bit then i + st + st + st else i + st + st)
        else (if t0.1.r.bit then i + st else i)
      let n : USize := if t1.1.r.bit then (if t0.1.r.bit then 0 else 1)
        else (if t0.1.r.bit then 2 else 3)
      let u := sigT data stop hs st one false t0 j
      (⟨n, j + st, u.1⟩, u.2)
    else (⟨0, i, t.1⟩, t.2)
  else (⟨rows, i, k⟩, 0)

/-- `rawSpK` with its raw decisions counted. -/
def rawSpMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (k : KS) (i : USize) : KS × Nat :=
  let f := rd k.fl i
  if (f &&& 0x10FF) - 1 < 0xFF then
    let u := rawU data stop hs k.r.c k.r.ct k.r.pos
    if u.b then
      let v := rawU data stop hs u.c u.ct u.pos
      (⟨⟨k.r.a, v.c, v.ct, v.pos, k.r.cx, k.r.bit⟩, publish k.fl i st v.b true,
        wr k.mags i (rd k.mags i + one)⟩, 2)
    else (⟨⟨k.r.a, u.c, u.ct, u.pos, k.r.cx, k.r.bit⟩, wr k.fl i (f ||| VIS), k.mags⟩, 1)
  else (k, 0)

/-- `rawMrK` with its raw decision counted. -/
def rawMrMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (one : UInt32)
    (k : KS) (i : USize) : KS × Nat :=
  let f := rd k.fl i
  if f &&& (SIG ||| VIS) == SIG then
    let u := rawU data stop hs k.r.c k.r.ct k.r.pos
    (⟨⟨k.r.a, u.c, u.ct, u.pos, k.r.cx, k.r.bit⟩, wr k.fl i (f ||| REF),
      wr k.mags i (rd k.mags i + (if u.b then one else 0))⟩, 1)
  else (k, 0)

/-- A column start without a prefix makes no decision. -/
def plainMeter (k : KS) (i rows : USize) : KSpan × Nat := (plainStart k i rows, 0)

/-- **The counted steps are the compiled kernels.** Each row step makes at most two decisions. -/
theorem step_work (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (g : Geo)
    (st : USize) (one : UInt32) (k : KS) (i : USize) :
    ((spMeter data stop hs g st one k i).1 = spK data stop hs g st one k i ∧
      (spMeter data stop hs g st one k i).2 ≤ 2) ∧
    ((mrMeter data stop hs one k i).1 = mrK data stop hs one k i ∧
      (mrMeter data stop hs one k i).2 ≤ 2) ∧
    ((cuMeter data stop hs g st one k i).1 = cuK data stop hs g st one k i ∧
      (cuMeter data stop hs g st one k i).2 ≤ 2) ∧
    ((rawSpMeter data stop hs st one k i).1 = rawSpK data stop hs st one k i ∧
      (rawSpMeter data stop hs st one k i).2 ≤ 2) ∧
    ((rawMrMeter data stop hs one k i).1 = rawMrK data stop hs one k i ∧
      (rawMrMeter data stop hs one k i).2 ≤ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩, e⟩ :
        ∃ t, decK data stop hs k (zcU g.zc g.hzc (rd k.fl i)) = t := ⟨_, rfl⟩
    unfold spMeter spK
    simp only [sigT_eq, tick, e]
    split
    · clear e
      cases b <;> constructor <;> simp
    · exact ⟨rfl, by simp⟩
  · unfold mrMeter mrK
    simp only [tick]
    split
    · exact ⟨rfl, by simp⟩
    · exact ⟨rfl, by simp⟩
  · obtain ⟨⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩, e⟩ :
        ∃ t, decK data stop hs k (zcU g.zc g.hzc (rd k.fl i)) = t := ⟨_, rfl⟩
    unfold cuMeter cuK
    simp only [sigT_eq, tick, e]
    split
    · clear e
      cases b <;> constructor <;> simp
    · split <;> exact ⟨rfl, by simp⟩
  · unfold rawSpMeter rawSpK
    dsimp only
    split
    · generalize rawU data stop hs k.r.c k.r.ct k.r.pos = u
      obtain ⟨b, c, ct, pos⟩ := u
      cases b <;> constructor <;> simp
    · exact ⟨rfl, by simp⟩
  · unfold rawMrMeter rawMrK
    dsimp only
    split <;> exact ⟨rfl, by simp⟩

/-- The counted cleanup prefix is the compiled one. Its decisions (at most four) and three units
for each row it leaves fit three units per row of the column and one more. -/
theorem start_work (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (k : KS) (i rows : USize) :
    (runMeter data stop hs st one k i rows).1 = cuStart data stop hs st one k i rows ∧
      (runMeter data stop hs st one k i rows).2 +
        3 * (runMeter data stop hs st one k i rows).1.count.toNat ≤ 3 * rows.toNat + 1 := by
  have hr : rlU k.fl st i rows = true → rows.toNat = 4 := by
    intro h
    simp only [rlU, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, lit4]
  obtain ⟨⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩, e⟩ : ∃ t, decK data stop hs k 17 = t := ⟨_, rfl⟩
  obtain ⟨⟨⟨a1, c1, ct1, pos1, cx1, b1⟩, fl1, mags1⟩, e1⟩ :
    ∃ t, decK data stop hs ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ 18 = t := ⟨_, rfl⟩
  obtain ⟨⟨⟨a0, c0, ct0, pos0, cx0, b0⟩, fl0, mags0⟩, e0⟩ :
    ∃ t, decK data stop hs ⟨⟨a1, c1, ct1, pos1, cx1, b1⟩, fl1, mags1⟩ 18 = t := ⟨_, rfl⟩
  unfold runMeter cuStart
  simp only [sigT_eq, tick, e]
  by_cases h : rlU k.fl st i rows = true
  · have hr := hr h
    simp only [h, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, lit0, true_and]
      omega
    · simp only [↓reduceIte, e1, e0]
      constructor
      · trivial
      · cases b1 <;> cases b0 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, lit0, lit1, lit2, lit3] <;> omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte, true_and]
    omega

/-- `MQ.Kernel.feed` with its rounds counted. -/
def feedMeter (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) :
    Nat → UInt32 → UInt32 → USize → UInt64 → UInt64 × Nat
  | 0, c, ct, _, adv => (c.toUInt64 + (ct.toUInt64 <<< 32) + (adv <<< 40), 0)
  | n + 1, c, ct, pos, adv =>
    let q := if ct == 0 then
        let b1 := byteU data stop hs (pos + 1)
        if byteU data stop hs pos == 0xFF then
          if b1 > 0x8F then feedMeter data stop hs n ((c + 0xFF00) <<< 1) 7 pos adv
          else feedMeter data stop hs n ((c + (b1 <<< 9)) <<< 1) 6 (pos + 1) (adv + 1)
        else feedMeter data stop hs n ((c + (b1 <<< 8)) <<< 1) 7 (pos + 1) (adv + 1)
      else feedMeter data stop hs n (c <<< 1) (ct - 1) pos adv
    (q.1, q.2 + 1)

/-- The renormalisation loop inside one decision runs once per shift, and both shift counts
`stepU` can pass are at most 15. -/
theorem decision_shifts (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) :
    (∀ n c ct pos adv, feedMeter data stop hs n c ct pos adv = (feed data stop hs n c ct pos adv, n)) ∧
      (∀ s : UInt8, (lpsShiftU s).toNat ≤ 15) := by
  constructor
  · intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro c ct pos adv
      simp only [feedMeter, feed, ih]
      repeat' split
      all_goals rfl
  · intro s
    rw [lpsShiftU_eq]
    have h : lpsShiftOf s.toNat ≤ 15 := Nat.sub_le ..
    rw [show (lpsShiftOf s.toNat).toUInt32.toNat = lpsShiftOf s.toNat % 2 ^ 32 from UInt32.toNat_ofNat']
    omega

/-! ## A whole kernel pass -/

/-- `Kernel.passK` through `kernelMeter`. -/
def passMeter
    (start : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → USize → KSpan × Nat)
    (step : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → KS × Nat)
    (g : Geo) (s : St) (h : Fits g s) : St × Nat :=
  have hs : s.mq.stop.toUSize.toNat ≤ s.mq.data.size := by
    rw [utoNat (Nat.le_trans h.2.1 (by decide))]; exact s.mq.stop_le
  let q := kernelMeter (start s.mq.data s.mq.stop.toUSize hs) (step s.mq.data s.mq.stop.toUSize hs)
    g.st.toUSize g.w.toUSize g.h.toUSize (g.st.toUSize + 1) 0 0 0 0 0 (KS.of s)
  (⟨{ s.mq with pos := q.1.r.pos.toNat, c := q.1.r.c, a := q.1.r.a, ct := q.1.r.ct, cx := q.1.r.cx,
                bit := q.1.r.bit }, q.1.fl, q.1.mags⟩, q.2)

/-- **A register pass** returns the state of the compiled `passK`, and its stripe, column and row
transitions together with its decisions cost at most
`⌈h/4⌉ · (1 + 2w) + 3wh` units. That is at most `⌈h/4⌉` more than the pass budget of the metered
reference scan. -/
theorem kernel_pass_work
    (start : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → USize → KSpan × Nat)
    (step : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → KS × Nat)
    (hstart : ∀ data stop hs k i n,
      (start data stop hs k i n).2 + 3 * (start data stop hs k i n).1.count.toNat ≤ 3 * n.toNat + 1)
    (hstep : ∀ data stop hs k i, (step data stop hs k i).2 ≤ 2) (g : Geo) (s : St) (h : Fits g s) :
    let m := passMeter start step g s h
    m.1 = passK (fun data stop hs k i n => (start data stop hs k i n).1)
        (fun data stop hs k i => (step data stop hs k i).1) g s h ∧
      m.2 ≤ rowsBudget g.w g.h ∧ m.2 ≤ passBudget g.w g.h + (g.h + 3) / 4 := by
  have hb : (passMeter start step g s h).2 ≤ rowsBudget g.w g.h := by
    have hs : s.mq.stop.toUSize.toNat ≤ s.mq.data.size := by
      rw [utoNat (Nat.le_trans h.2.1 (by decide))]; exact s.mq.stop_le
    obtain ⟨_, _, _, _, h9, h10⟩ := h
    have m9 : (g.h + 9) * g.st = (g.h + 8) * g.st + g.st := Nat.succ_mul ..
    have B := meter_bound _ _ (hstart s.mq.data s.mq.stop.toUSize hs)
      (hstep s.mq.data s.mq.stop.toUSize hs) g.st.toUSize g.w.toUSize g.h.toUSize
      (g.st.toUSize + 1) 0 0 0 0 0 (KS.of s)
    rw [lit0, utoNat h9, utoNat (by omega : g.w ≤ lim)] at B
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at B
    exact B
  refine ⟨?_, hb, Nat.le_trans hb ?_⟩
  · obtain ⟨⟨data, stop, hs, pos, c, a, ct, cx, bit⟩, fl, mags⟩ := s
    simp only [passMeter, meter_value]
    rfl
  · unfold rowsBudget passBudget
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e1 : g.w * (g.h * 6) = 2 * (g.h * (3 * g.w)) := by
      rw [Nat.mul_left_comm g.h 3, Nat.mul_comm g.h 6, Nat.mul_left_comm g.w 6, Nat.mul_comm g.w g.h]
      omega
    have e2 : g.w * ((g.h + 3) / 4 * 8) = 4 * ((g.h + 3) / 4 * (2 * g.w)) := by
      rw [Nat.mul_left_comm _ 2, Nat.mul_comm _ 8, Nat.mul_left_comm g.w 8, Nat.mul_comm g.w]
      omega
    omega

end JPEG2000.Spec.Resources.Compiled
