import Spec.Resources.Compiled.Tier1Kernel
import Spec.Resources.Tier1Meter
import Spec.Resources.Tier1Stripe

/-!
# Work of the compiled Tier-1 passes (Plan.md §3 rule 3, §4 S3, §6; T.800 D.1–D.7)

Each `@[csimp]` pass of `Tier1.Kernel` and `Tier1.Modes` picks one of two loops: the register
kernel when the ranges fit, else the fused stripe scan. The meters here follow the same choice.
A kernel pass is charged by `passMeter`. A fused pass is charged its actual row and column
transitions (`spanMeter`) plus the reader operations of the reference trace, whose decisions it
takes. Clearing `VIS` is charged per word. Every pass costs at most twice the `passCharge` of the
metered reference pass, so the segment and pass loops do too.
-/

namespace JPEG2000.Spec.Resources.Compiled

open JPEG2000 JPEG2000.Tier1 JPEG2000.Tier1.Kernel JPEG2000.MQ.Kernel JPEG2000.Bytes
open JPEG2000.Spec.Resources.Tier1Work

/-! ## Clearing the border words -/

/-- `clearVisStep`, counting the words visited. -/
def clearMeter (st : Nat) (fl : Array UInt32) : Nat → Nat → Array UInt32 × Nat
  | 0, _ => (fl, 0)
  | k + 1, i =>
    let q := clearMeter st (fset fl i (fget fl i &&& ~~~VIS)) k (i + st)
    (q.1, q.2 + 1)

private theorem clearMeter_eq (st : Nat) (fl : Array UInt32) (k i : Nat) :
    clearMeter st fl k i = (clearVisStep st fl k i, k) := by
  induction k generalizing fl i with
  | zero => rfl
  | succ k ih => simp only [clearMeter, clearVisStep, ih]

private theorem clear_size (st : Nat) (fl : Array UInt32) (k i : Nat) :
    (clearVisStep st fl k i).size = fl.size := by
  induction k generalizing fl i with
  | zero => rfl
  | succ k ih => rw [clearVisStep, ih, fset_size]

/-- `clearBorder`, counting the words of its four runs. -/
def borderMeter (g : Geo) (fl : Array UInt32) : Array UInt32 × Nat :=
  let a := clearMeter 1 fl g.st 0
  let b := clearMeter 1 a.1 (a.1.size - (g.h + 1) * g.st) ((g.h + 1) * g.st)
  let c := clearMeter g.st b.1 g.h g.st
  let d := clearMeter g.st c.1 g.h (g.st + g.w + 1)
  (d.1, a.2 + b.2 + c.2 + d.2)

/-- The flag words are the `(w + 2) × (h + 2)` bordered raster every decoder call allocates. -/
def Framed (g : Geo) (s : St) : Prop := g.st = g.w + 2 ∧ s.flags.size = (g.w + 2) * (g.h + 2)

/-- The border sweep visits `2 (w + 2) + 2 h` words of a framed block. -/
theorem border_work (g : Geo) (fl : Array UInt32) (hw : g.st = g.w + 2)
    (hf : fl.size = (g.w + 2) * (g.h + 2)) :
    borderMeter g fl = (clearBorder g fl, 2 * (g.w + 2) + 2 * g.h) := by
  simp only [borderMeter, clearMeter_eq, clearBorder, clear_size]
  refine Prod.ext rfl ?_
  dsimp only
  have e : (g.w + 2) * (g.h + 2) = (g.h + 1) * (g.w + 2) + (g.w + 2) := by
    rw [Nat.mul_comm, ← Nat.succ_mul]
  rw [hf, hw, e]
  omega

private theorem border_le (g : Geo) : 2 * (g.w + 2) + 2 * g.h ≤ (g.w + 2) * (g.h + 2) := by
  have : (g.w + 2) * (g.h + 2) = g.w * g.h + 2 * g.w + 2 * g.h + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  omega

/-! ## The passes -/

/-- The fused scan of a pass that does not use the kernel: transitions plus `ops` reader
operations. -/
def fusedMeter (start : St → Nat → Nat → RowSpan) (step : St → Nat → St) (g : Geo) (s : St)
    (ops : Nat) : St × Nat :=
  let m := spanMeter start step g ((g.h + 3) / 4) s 0
  (m.1, m.2 + ops)

/-- Sweep the border after a scan that cleared the interior `VIS` bits. -/
private def sweep (g : Geo) (t : St × Nat) : St × Nat :=
  let b := borderMeter g t.1.flags
  (⟨t.1.mq, b.1, t.1.mags⟩, t.2 + b.2)

/-- `sigPropPassK` with its work. -/
def sigMeter (g : Geo) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if h : MqFits g s then
    passMeter (fun _ _ _ => plainMeter) (fun data stop hs => spMeter data stop hs g g.st.toUSize one)
      g s h.1
  else fusedMeter (skipSpan (spSkip g)) (spStep g one) g s ops

/-- `magRefPassK` with its work. -/
def magMeter (g : Geo) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if h : MqFits g s then
    passMeter (fun _ _ _ => plainMeter) (fun data stop hs => mrMeter data stop hs one) g s h.1
  else fusedMeter (skipSpan (mrSkip g)) (mrStep one) g s ops

/-- `cleanupPassK` with its work. -/
def cleanMeter (g : Geo) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if h : MqFits g s ∧ g.st = g.w + 2 then
    sweep g (passMeter (fun data stop hs => runMeter data stop hs g.st.toUSize one)
      (fun data stop hs => cuMeter data stop hs g g.st.toUSize one) g s h.1.1)
  else if g.st = g.w + 2 then
    sweep g (fusedMeter (cleanupPrefix g (becomeSig g one false) (fun n t j => ⟨n, j, t⟩))
      (cuStepV g one) g s ops)
  else
    let t := fusedMeter (cleanupPrefix g (becomeSig g one false) (fun n t j => ⟨n, j, t⟩))
      (cuStep g one) g s ops
    (clearVis t.1, t.2 + t.1.flags.size)

/-- `sigPropPassMK` with its work. -/
def sigMeterM (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if vsc then fusedMeter (skipSpan (spSkip g)) (spStepM g vsc one) g s ops
  else sigMeter g one s ops

/-- `cleanupPassMV` with its work. -/
def cleanMeterM (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if vsc = false then cleanMeter g one s ops
  else if g.st = g.w + 2 then
    sweep g (fusedMeter (cleanupPrefix g (becomeSigM g vsc one false) (fun n t j => ⟨n, j, t⟩))
      (cuStepMV g vsc one) g s ops)
  else
    let t := fusedMeter (cleanupPrefix g (becomeSigM g vsc one false) (fun n t j => ⟨n, j, t⟩))
      (cuStepM g vsc one) g s ops
    (clearVis t.1, t.2 + t.1.flags.size)

/-- `rawSigPropPassK` with its work. -/
def rawSigMeter (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if h : RawFits g s ∧ vsc = false then
    passMeter (fun _ _ _ => plainMeter) (fun data stop hs => rawSpMeter data stop hs g.st.toUSize one)
      g s h.1.1
  else fusedMeter (skipSpan (spSkip g)) (rawSpStep g vsc one) g s ops

/-- `rawMagRefPassK` with its work. -/
def rawMagMeter (g : Geo) (one : UInt32) (s : St) (ops : Nat) : St × Nat :=
  if h : RawFits g s then
    passMeter (fun _ _ _ => plainMeter) (fun data stop hs => rawMrMeter data stop hs one) g s h.1
  else fusedMeter (skipSpan (mrSkip g)) (rawMrStep one) g s ops

private theorem scanPass_spans (col start step) (g : Geo) (h : col = spanColumn start step g.st)
    (s : St) : scanPass col start step g h s = scanSpans start step g s := by
  rw [scanPass, scanSpans_eq_scanBlock, h]

/-- Allowance of one scan before clearing. -/
private def scanCap (g : Geo) (ops : Nat) := passBudget g.w g.h + (g.h + 3) / 4 + ops

private theorem fused (start step) (g : Geo) (s : St) (ops : Nat)
    (fits : ∀ t i n, (start t i n).count ≤ n) :
    (fusedMeter start step g s ops).1 = scanSpans start step g s ∧
      (fusedMeter start step g s ops).2 ≤ scanCap g ops := by
  obtain ⟨e, b⟩ := fused_scan_work start step g s fits
  refine ⟨e, ?_⟩
  unfold scanCap
  exact Nat.add_le_add_right (Nat.le_trans b (Nat.le_add_right ..)) ops

private theorem skip_fits (skip : St → Nat → Nat → Bool) (t : St) (i n : Nat) :
    (skipSpan skip t i n).count ≤ n := by simp only [skipSpan]; split <;> omega

private theorem run_fits (g : Geo) (sig : St → Nat → St) (t : St) (i n : Nat) :
    (cleanupPrefix g sig (fun n t j => RowSpan.mk n j t) t i n).count ≤ n :=
  (stripe_prefix (spSkip g) g sig t i n).2

private theorem plain_start (data : ByteArray) (stop : USize) (_ : stop.toNat ≤ data.size) (k : KS)
    (i n : USize) : (plainMeter k i n).2 + 3 * (plainMeter k i n).1.count.toNat ≤ 3 * n.toNat + 1 := by
  simp only [plainMeter, plainStart]; omega

private theorem sig_pass (g : Geo) (one : UInt32) (s : St) (ops : Nat) :
    (sigMeter g one s ops).1 = sigPropPass g one s ∧ (sigMeter g one s ops).2 ≤ scanCap g ops := by
  unfold sigMeter
  split
  · rename_i h
    obtain ⟨e, _, b⟩ := kernel_pass_work (fun _ _ _ => plainMeter)
      (fun data stop hs => spMeter data stop hs g g.st.toUSize one) plain_start
      (fun data stop hs k i => (step_work data stop hs g _ one k i).1.2) g s h.1
    refine ⟨?_, Nat.le_trans b (Nat.le_add_right ..)⟩
    rw [e, sigPropPass_eq_kernel, sigPropPassK, dite_eq_left_of_eq_true (eq_true h)]
    simp only [(step_work _ _ _ g _ one _ _).1.1]; rfl
  · obtain ⟨e, b⟩ := fused (skipSpan (spSkip g)) (spStep g one) g s ops (skip_fits _)
    exact ⟨by rw [e]; simp only [sigPropPass, scanSkipping, scanPass_spans], b⟩

private theorem mag_pass (g : Geo) (one : UInt32) (s : St) (ops : Nat) :
    (magMeter g one s ops).1 = magRefPass g one s ∧ (magMeter g one s ops).2 ≤ scanCap g ops := by
  unfold magMeter
  split
  · rename_i h
    obtain ⟨e, _, b⟩ := kernel_pass_work (fun _ _ _ => plainMeter)
      (fun data stop hs => mrMeter data stop hs one) plain_start
      (fun data stop hs k i => (step_work data stop hs g 0 one k i).2.1.2) g s h.1
    refine ⟨?_, Nat.le_trans b (Nat.le_add_right ..)⟩
    rw [e, magRefPass_eq_kernel, magRefPassK, dite_eq_left_of_eq_true (eq_true h)]
    simp only [(step_work _ _ _ g 0 one _ _).2.1.1]; rfl
  · obtain ⟨e, b⟩ := fused (skipSpan (mrSkip g)) (mrStep one) g s ops (skip_fits _)
    exact ⟨by rw [e]; simp only [magRefPass, scanSkipping, scanPass_spans], b⟩

private theorem rawSig_pass (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat) :
    (rawSigMeter g vsc one s ops).1 = rawSigPropPass g vsc one s ∧
      (rawSigMeter g vsc one s ops).2 ≤ scanCap g ops := by
  unfold rawSigMeter
  split
  · rename_i h
    obtain ⟨e, _, b⟩ := kernel_pass_work (fun _ _ _ => plainMeter)
      (fun data stop hs => rawSpMeter data stop hs g.st.toUSize one) plain_start
      (fun data stop hs k i => (step_work data stop hs g _ one k i).2.2.2.1.2) g s h.1.1
    refine ⟨?_, Nat.le_trans b (Nat.le_add_right ..)⟩
    rw [e, rawSigPropPass_eq_kernel, rawSigPropPassK, dite_eq_left_of_eq_true (eq_true h)]
    simp only [(step_work _ _ _ g _ one _ _).2.2.2.1.1]; rfl
  · obtain ⟨e, b⟩ := fused (skipSpan (spSkip g)) (rawSpStep g vsc one) g s ops (skip_fits _)
    exact ⟨by rw [e]; simp only [rawSigPropPass, scanSkipping, scanPass_spans], b⟩

private theorem rawMag_pass (g : Geo) (one : UInt32) (s : St) (ops : Nat) :
    (rawMagMeter g one s ops).1 = rawMagRefPass g one s ∧
      (rawMagMeter g one s ops).2 ≤ scanCap g ops := by
  unfold rawMagMeter
  split
  · rename_i h
    obtain ⟨e, _, b⟩ := kernel_pass_work (fun _ _ _ => plainMeter)
      (fun data stop hs => rawMrMeter data stop hs one) plain_start
      (fun data stop hs k i => (step_work data stop hs g 0 one k i).2.2.2.2.2) g s h.1
    refine ⟨?_, Nat.le_trans b (Nat.le_add_right ..)⟩
    rw [e, rawMagRefPass_eq_kernel, rawMagRefPassK, dite_eq_left_of_eq_true (eq_true h)]
    simp only [(step_work _ _ _ g 0 one _ _).2.2.2.2.1]; rfl
  · obtain ⟨e, b⟩ := fused (skipSpan (mrSkip g)) (rawMrStep one) g s ops (skip_fits _)
    exact ⟨by rw [e]; simp only [rawMagRefPass, scanSkipping, scanPass_spans], b⟩

private theorem sweep_eq (g : Geo) (t : St × Nat) (hw : g.st = g.w + 2)
    (hf : (clearBorder g t.1.flags).size = (g.w + 2) * (g.h + 2)) :
    sweep g t = (⟨t.1.mq, clearBorder g t.1.flags, t.1.mags⟩, t.2 + (2 * (g.w + 2) + 2 * g.h)) := by
  have hf' : t.1.flags.size = (g.w + 2) * (g.h + 2) := by
    rw [← hf]; simp only [clearBorder, clear_size]
  simp only [sweep, border_work g _ hw hf']

private theorem clean_pass (g : Geo) (one : UInt32) (s : St) (ops : Nat) (hw : g.st = g.w + 2)
    (hf : (cleanupPass g one s).flags.size = (g.w + 2) * (g.h + 2)) :
    (cleanMeter g one s ops).1 = cleanupPass g one s ∧
      (cleanMeter g one s ops).2 ≤ scanCap g ops + (g.w + 2) * (g.h + 2) := by
  have B := border_le g
  unfold cleanMeter
  split
  · rename_i h
    obtain ⟨e, _, b⟩ := kernel_pass_work
      (fun data stop hs => runMeter data stop hs g.st.toUSize one)
      (fun data stop hs => cuMeter data stop hs g g.st.toUSize one)
      (fun data stop hs k i n => (start_work data stop hs _ one k i n).2)
      (fun data stop hs k i => (step_work data stop hs g _ one k i).2.2.1.2) g s h.1.1
    simp only [(step_work _ _ _ g _ one _ _).2.2.1.1, (start_work _ _ _ _ one _ _ _).1] at e
    have v : cleanupPass g one s = ⟨(passMeter (fun data stop hs => runMeter data stop hs g.st.toUSize one)
        (fun data stop hs => cuMeter data stop hs g g.st.toUSize one) g s h.1.1).1.mq,
        clearBorder g (passMeter (fun data stop hs => runMeter data stop hs g.st.toUSize one)
        (fun data stop hs => cuMeter data stop hs g g.st.toUSize one) g s h.1.1).1.flags,
        (passMeter (fun data stop hs => runMeter data stop hs g.st.toUSize one)
        (fun data stop hs => cuMeter data stop hs g g.st.toUSize one) g s h.1.1).1.mags⟩ := by
      rw [cleanupPass_eq_kernel, cleanupPassK, dite_eq_left_of_eq_true (eq_true h), e]
    rw [sweep_eq g _ hw (by rw [v] at hf; exact hf)]
    refine ⟨v.symm, ?_⟩
    unfold scanCap
    dsimp only at b ⊢
    omega
  · obtain ⟨e, b⟩ := fused (cleanupPrefix g (becomeSig g one false) (fun n t j => ⟨n, j, t⟩))
      (cuStepV g one) g s ops (run_fits g _)
    have v : cleanupPass g one s = ⟨(scanSpans (cleanupPrefix g (becomeSig g one false)
        (fun n t j => ⟨n, j, t⟩)) (cuStepV g one) g s).mq, clearBorder g (scanSpans
        (cleanupPrefix g (becomeSig g one false) (fun n t j => ⟨n, j, t⟩)) (cuStepV g one) g s).flags,
        (scanSpans (cleanupPrefix g (becomeSig g one false) (fun n t j => ⟨n, j, t⟩))
          (cuStepV g one) g s).mags⟩ := by
      rw [cleanupPass_eq_fused, cleanupPassV]
      simp only [hw, ↓reduceIte, scanCleanup, scanPass_spans]
    rw [sweep_eq g _ hw (by rw [e]; rw [v] at hf; exact hf), e]
    refine ⟨v.symm, ?_⟩
    dsimp only
    omega

private theorem sigM_pass (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat) :
    (sigMeterM g vsc one s ops).1 = sigPropPassM g vsc one s ∧
      (sigMeterM g vsc one s ops).2 ≤ scanCap g ops := by
  cases vsc
  · exact sig_pass g one s ops
  · obtain ⟨e, b⟩ := fused (skipSpan (spSkip g)) (spStepM g true one) g s ops (skip_fits _)
    exact ⟨e.trans (by simp only [sigPropPassM, scanSkipping, scanPass_spans]), b⟩

private theorem cleanM_pass (g : Geo) (vsc : Bool) (one : UInt32) (s : St) (ops : Nat)
    (hw : g.st = g.w + 2) (hf : (cleanupPassM g vsc one s).flags.size = (g.w + 2) * (g.h + 2)) :
    (cleanMeterM g vsc one s ops).1 = cleanupPassM g vsc one s ∧
      (cleanMeterM g vsc one s ops).2 ≤ scanCap g ops + (g.w + 2) * (g.h + 2) := by
  rw [cleanupPassM_eq_fused] at hf ⊢
  cases vsc
  · exact clean_pass g one s ops hw hf
  · have B := border_le g
    simp only [cleanMeterM, cleanupPassMV, Bool.true_eq_false, hw, ↓reduceIte, scanCleanup,
      scanPass_spans] at hf ⊢
    obtain ⟨e, b⟩ := fused (cleanupPrefix g (becomeSigM g true one false) (fun n t j => ⟨n, j, t⟩))
      (cuStepMV g true one) g s ops (run_fits g _)
    rw [sweep_eq g _ hw (by rw [e]; exact hf), e]
    refine ⟨rfl, ?_⟩
    dsimp only
    omega

/-! ## Pass and segment loops -/

/-- `runPassK` with its work, including two units of dispatch. -/
def passWork (g : Geo) (K : Nat) (s : St) (i : Nat) : St × Nat :=
  let one : UInt32 := (1 : UInt32) <<< (passPlane K i).toUInt32
  let ops := (compactPlainReads g K s i).operations
  let q := match passKind i with
    | 0 => sigMeter g one s ops
    | 1 => magMeter g one s ops
    | _ => cleanMeter g one s ops
  (q.1, q.2 + 2)

/-- The scan of a pass in any style, by pass type and raw/MQ choice, with its work. -/
def scanWorkM (m : Style) (g : Geo) (one : UInt32) (s : St) (i ops : Nat) : St × Nat :=
  if isRawPass m i then
    (match passKind i with
     | 0 => rawSigMeter g m.vertCausal one s ops
     | 1 => rawMagMeter g one s ops
     | _ => cleanMeterM g m.vertCausal one s ops)
  else
    (match passKind i with
     | 0 => sigMeterM g m.vertCausal one s ops
     | 1 => magMeter g one s ops
     | _ => cleanMeterM g m.vertCausal one s ops)

/-- What follows the scan of pass `i`: four D.5 decisions, then the D.7 context reset, and two
units of dispatch. -/
def endMeter (m : Style) (i bad : Nat) (q : St × Nat) : (St × Nat) × Nat :=
  let b := if m.segSymbols && passKind i == 2 then (segSymbol q.1 bad, 4) else ((q.1, bad), 0)
  if m.reset then
    ((⟨{ b.1.1.mq with cx := JPEG2000.MQ.tier1Contexts }, b.1.1.flags, b.1.1.mags⟩, b.1.2),
      q.2 + b.2 + 3)
  else (b.1, q.2 + b.2 + 2)

/-- `runPassM` with its work. -/
def passWorkM (m : Style) (g : Geo) (K : Nat) (s : St) (bad i : Nat) : (St × Nat) × Nat :=
  endMeter m i bad (scanWorkM m g ((1 : UInt32) <<< (passPlane K i).toUInt32) s i
    (compactModeReads m g K s bad i).operations)

private theorem flags_kept (g : Geo) (K : Nat) (s : St) (i : Nat) :
    (JPEG2000.Tier1.runPass g K s i).flags.size = s.flags.size :=
  congrArg Prod.fst (compact_storage {} g K default [] [i] s 0).1

private theorem flags_keptM (m : Style) (g : Geo) (K : Nat) (s : St) (bad i : Nat) :
    (runPassM m g K s bad i).1.flags.size = s.flags.size :=
  congrArg Prod.fst (compact_storage m g K default [.pass i] [] s bad).2

/-- **One compiled pass**: the meter returns the state of `runPass`, and costs at most twice the
charge of the metered reference pass. -/
theorem pass_work (g : Geo) (K : Nat) (s : St) (i : Nat) (hf : Framed g s) :
    (passWork g K s i).1 = JPEG2000.Tier1.runPass g K s i ∧
      (passWork g K s i).2 ≤ 2 * passCharge g.w g.h s.flags.size := by
  have O := (compactPlainReads g K s i).operations_le
  have Z := flags_kept g K s i
  rw [hf.2] at Z ⊢
  unfold JPEG2000.Tier1.runPass at Z ⊢
  unfold passWork passCharge
  generalize (compactPlainReads g K s i).operations = ops at O
  dsimp only at Z ⊢
  split at Z
  · rename_i h
    obtain ⟨e, b⟩ := sig_pass g ((1 : UInt32) <<< (passPlane K i).toUInt32) s ops
    unfold scanCap at b
    simp only [h]; exact ⟨e, by omega⟩
  · rename_i h
    obtain ⟨e, b⟩ := mag_pass g ((1 : UInt32) <<< (passPlane K i).toUInt32) s ops
    unfold scanCap at b
    simp only [h]; exact ⟨e, by omega⟩
  · rename_i h0 h1
    obtain ⟨e, b⟩ := clean_pass g ((1 : UInt32) <<< (passPlane K i).toUInt32) s ops hf.1 Z
    unfold scanCap at b
    split <;> first | contradiction | exact ⟨e, by omega⟩

private theorem cleanM_size (g : Geo) (vsc : Bool) (K : Nat) (s : St) (i : Nat)
    (h0 : passKind i ≠ 0) (h1 : passKind i ≠ 1) :
    (cleanupPassM g vsc ((1 : UInt32) <<< (passPlane K i).toUInt32) s).flags.size = s.flags.size := by
  have h := flags_keptM { vertCausal := vsc } g K s 0 i
  unfold runPassM at h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split at h <;> exact h

private theorem scan_workM (m : Style) (g : Geo) (one : UInt32) (s : St) (i ops : Nat)
    (hw : g.st = g.w + 2) (hz : passKind i ≠ 0 → passKind i ≠ 1 →
      (cleanupPassM g m.vertCausal one s).flags.size = (g.w + 2) * (g.h + 2)) :
    (scanWorkM m g one s i ops).1 =
        (if isRawPass m i then
          (match passKind i with
           | 0 => rawSigPropPass g m.vertCausal one s
           | 1 => rawMagRefPass g one s
           | _ => cleanupPassM g m.vertCausal one s)
        else
          (match passKind i with
           | 0 => sigPropPassM g m.vertCausal one s
           | 1 => magRefPass g one s
           | _ => cleanupPassM g m.vertCausal one s)) ∧
      (scanWorkM m g one s i ops).2 ≤ scanCap g ops + (g.w + 2) * (g.h + 2) := by
  have le {q : St × Nat} {t : St} (h : q.1 = t ∧ q.2 ≤ scanCap g ops) :
      q.1 = t ∧ q.2 ≤ scanCap g ops + (g.w + 2) * (g.h + 2) := ⟨h.1, by have := h.2; omega⟩
  unfold scanWorkM
  generalize passKind i = k at hz ⊢
  split
  · match k, hz with
    | 0, _ => exact le (rawSig_pass ..)
    | 1, _ => exact le (rawMag_pass ..)
    | k + 2, hz => exact cleanM_pass g m.vertCausal one s ops hw (hz (by omega) (by omega))
  · match k, hz with
    | 0, _ => exact le (sigM_pass ..)
    | 1, _ => exact le (mag_pass ..)
    | k + 2, hz => exact cleanM_pass g m.vertCausal one s ops hw (hz (by omega) (by omega))

private theorem end_work (m : Style) (i bad : Nat) (q : St × Nat) :
    (endMeter m i bad q).1 =
        (let u := if m.segSymbols && passKind i == 2 then segSymbol q.1 bad else (q.1, bad)
         if m.reset then (⟨{ u.1.mq with cx := JPEG2000.MQ.tier1Contexts }, u.1.flags, u.1.mags⟩, u.2)
         else u) ∧
      (endMeter m i bad q).2 ≤ q.2 + 7 := by
  unfold endMeter
  dsimp only
  split <;> split <;> exact ⟨rfl, by dsimp only; omega⟩

/-- **One compiled pass in any style**, with the raw/MQ choice, segmentation symbol and context
reset: the meter returns the state of `runPassM`, and costs at most twice the charge of the
metered reference pass. -/
theorem pass_workM (m : Style) (g : Geo) (K : Nat) (s : St) (bad i : Nat) (hf : Framed g s) :
    (passWorkM m g K s bad i).1 = runPassM m g K s bad i ∧
      (passWorkM m g K s bad i).2 ≤ 2 * passCharge g.w g.h s.flags.size := by
  have O := (compactModeReads m g K s bad i).operations_le
  obtain ⟨e, b⟩ := scan_workM m g ((1 : UInt32) <<< (passPlane K i).toUInt32) s i
    (compactModeReads m g K s bad i).operations hf.1
    (fun h0 h1 => (cleanM_size g m.vertCausal K s i h0 h1).trans hf.2)
  obtain ⟨e', b'⟩ := end_work m i bad (scanWorkM m g ((1 : UInt32) <<< (passPlane K i).toUInt32) s i
    (compactModeReads m g K s bad i).operations)
  refine ⟨?_, ?_⟩
  · rw [e] at e'; exact e'
  · rw [hf.2]
    unfold scanCap at b
    unfold passWorkM passCharge
    omega

/-- `runPassesK` with its work. -/
def passesMeter (g : Geo) (K : Nat) : Nat → St → Nat → St × Nat
  | 0, s, _ => (s, 0)
  | n + 1, s, i =>
    let p := passWork g K s i
    let q := passesMeter g K n p.1 (i + 1)
    (q.1, p.2 + q.2)

/-- **The compiled single-segment pass loop** returns the state of `runPasses` and costs at most
twice the bound `Tier1Work.fast_work` gives the reference loop. It works in the two bordered
arrays it is given: their sizes do not change. -/
theorem passes_work (g : Geo) (K n : Nat) (s : St) (first : Nat) (hf : Framed g s) :
    let v := passesMeter g K n s first
    v.1 = runPasses g K n s first ∧ v.2 ≤ 2 * (passCharge g.w g.h s.flags.size * n) ∧
      (v.1.flags.size, v.1.mags.size) = (s.flags.size, s.mags.size) := by
  have st : ∀ n s i, (passesMeter g K n s i).1 = runPasses g K n s i →
      ((passesMeter g K n s i).1.flags.size, (passesMeter g K n s i).1.mags.size) =
        (s.flags.size, s.mags.size) := by
    intro n s i e
    rw [e, compact_plain_schedule]
    exact (compact_storage {} g K default [] (List.range' i n) s 0).1
  induction n generalizing s first with
  | zero => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | succ n ih =>
    obtain ⟨e, b⟩ := pass_work g K s first hf
    have z := flags_kept g K s first
    obtain ⟨e', b', _⟩ := ih (JPEG2000.Tier1.runPass g K s first) (first + 1) ⟨hf.1, z.trans hf.2⟩
    have v : (passesMeter g K (n + 1) s first).1 = runPasses g K (n + 1) s first := by
      simp only [passesMeter, runPasses, e]; exact e'
    refine ⟨v, ?_, st _ _ _ v⟩
    simp only [passesMeter, e]
    rw [z] at b'
    rw [Nat.mul_succ]
    omega

/-- The compiled segmented loop, metered on the reference schedule of restarts and passes. -/
def segsMeter (m : Style) (g : Geo) (K : Nat) (data : ByteArray) (segs : Array Seg) (first : Nat)
    (s : St × Nat) : (St × Nat) × Nat :=
  measureEvents (compactEvent m g K data) (fun t e => match e with
    | .restart .. => 1
    | .pass i => (passWorkM m g K t.1 t.2 i).2) (schedule segs.toList first) s

/-- **The compiled segmented loop** returns the state and D.5 count of `runSegs` and costs at most
twice the bound `Tier1Work.compact_work` gives the reference loop, in the same two arrays. -/
theorem segs_work (m : Style) (g : Geo) (K : Nat) (data : ByteArray) (segs : Array Seg)
    (first : Nat) (s : St × Nat) (hf : Framed g s.1) :
    let v := segsMeter m g K data segs first s
    v.1 = runSegs m g K data segs segs.size 0 s.1 s.2 first ∧
      v.2 ≤ 2 * (segs.size + passCharge g.w g.h s.1.flags.size * segsPasses segs) ∧
      (v.1.1.flags.size, v.1.1.mags.size) = (s.1.flags.size, s.1.mags.size) := by
  dsimp only [segsMeter]
  have v := measure_value (compactEvent m g K data) (fun t e => match e with
    | .restart .. => 1
    | .pass i => (passWorkM m g K t.1 t.2 i).2) (schedule segs.toList first) s
  refine ⟨by rw [v, compact_schedule], ?_, by
    rw [v]; exact (compact_storage m g K data (schedule segs.toList first) [] s.1 s.2).2⟩
  have A := schedule_allowance segs.toList first 1 (2 * passCharge g.w g.h s.1.flags.size)
  have B := measure_le (compactEvent m g K data) (fun t e => match e with
      | .restart .. => 1
      | .pass i => (passWorkM m g K t.1 t.2 i).2) (fun t => t.1.flags.size = s.1.flags.size)
    (fun t e ht => (congrArg Prod.fst (compact_storage m g K data [e] [] t.1 t.2).2).trans ht)
    1 (2 * passCharge g.w g.h s.1.flags.size) (fun t e ht => by
      cases e with
      | restart => exact Nat.le_refl _
      | pass i => exact ht ▸ (pass_workM m g K t.1 t.2 i ⟨hf.1, ht.trans hf.2⟩).2)
    (schedule segs.toList first) s rfl
  rw [A, ← Tier1EquivM.segsPasses_eq, Array.length_toList, Nat.mul_assoc] at B
  omega

/-! ## Output plane -/

/-- `fillCells`, counting the cells. -/
def fillMeter (fl mags : Array UInt32) (e : USize) (dst : ByteArray) (o i : USize)
    (hz : dst.size < USize.size) (he : e.toNat ≤ dst.size) (h4 : (e.toNat - o.toNat) % 4 = 0) :
    ByteArray × Nat :=
  if lt : o < e then
    have l := USize.lt_iff_toNat_lt.mp lt
    have ho : o.toNat + 4 ≤ dst.size := by omega
    have no : (o + 4).toNat = o.toNat + 4 := offset_next ho hz
    let m := (rd mags i).toInt32
    let v := if rd fl i &&& NEG != 0 then -m else m
    have z := size_storeCell dst o v ho hz
    let q := fillMeter fl mags e (storeCell dst o v ho hz) (o + 4) (i + 1) (z ▸ hz) (z ▸ he) (by omega)
    (q.1, q.2 + 1)
  else (dst, 0)
termination_by e.toNat - o.toNat
decreasing_by rw [no]; omega

private theorem fillMeter_eq (fl mags e dst o i hz he h4) :
    (fillMeter fl mags e dst o i hz he h4).1 = fillCells fl mags e dst o i hz he h4 ∧
      4 * (fillMeter fl mags e dst o i hz he h4).2 = e.toNat - o.toNat := by
  fun_induction fillMeter with
  | case1 dst o i hz he h4 lt l ho no m v z q ih =>
    rw [fillCells, dite_eq_left_of_eq_true (eq_true lt)]
    exact ⟨ih.1, by have := ih.2; rw [no] at this; change 4 * (q.2 + 1) = _; change 4 * q.2 = _ at this; omega⟩
  | case2 dst o i hz he h4 lt =>
    rw [fillCells, dite_eq_right_of_eq_false (eq_false lt)]
    exact ⟨rfl, by have : ¬ o.toNat < e.toNat := fun h => lt (USize.lt_iff_toNat_lt.mpr h); dsimp only; omega⟩

/-- `fillRowK` with its cell visits; the reference branch visits every cell of the row. -/
def rowMeter (fl mags : Array UInt32) (k : Nat) (p : Plane) (j i : Nat) : Plane × Nat :=
  if h : RowFits fl mags k p j i then
    match p, h with
    | ⟨w, ht, dst, sz⟩, h =>
      have eo : (4 * j).toUSize.toNat = 4 * j :=
        utoNat (by have : 4 * (j + k) ≤ dst.size := h.2.2.2.1; have : dst.size ≤ lim := h.2.2.1; omega)
      have ee : (4 * (j + k)).toUSize.toNat = 4 * (j + k) := utoNat (Nat.le_trans h.2.2.2.1 h.2.2.1)
      have hd : (4 * (j + k)).toUSize.toNat ≤ dst.size := by rw [ee]; exact h.2.2.2.1
      let q := fillMeter fl mags (4 * (j + k)).toUSize dst (4 * j).toUSize i.toUSize
        (addressable h.2.2.1) hd (by omega)
      (⟨w, ht, q.1, (congrArg ByteArray.size (fillMeter_eq ..).1).trans ((size_fillCells ..).trans sz)⟩, q.2)
  else (fillRow fl mags k p j i, k)

private theorem rowMeter_eq (fl mags : Array UInt32) (k : Nat) (p : Plane) (j i : Nat) :
    rowMeter fl mags k p j i = (fillRow fl mags k p j i, k) := by
  rw [fillRow_eq_kernel]
  unfold rowMeter fillRowK
  split
  · rename_i h
    obtain ⟨w, ht, dst, sz⟩ := p
    have eo : (4 * j).toUSize.toNat = 4 * j :=
      utoNat (by have : 4 * (j + k) ≤ dst.size := h.2.2.2.1; have : dst.size ≤ lim := h.2.2.1; omega)
    have ee : (4 * (j + k)).toUSize.toNat = 4 * (j + k) := utoNat (Nat.le_trans h.2.2.2.1 h.2.2.1)
    have F := fillMeter_eq fl mags (4 * (j + k)).toUSize dst (4 * j).toUSize i.toUSize
      (addressable h.2.2.1) (by rw [ee]; exact h.2.2.2.1) (by omega)
    dsimp only
    refine Prod.ext ?_ (by have := F.2; dsimp only; omega)
    simp only [F.1]
  · rfl

/-- `fillRowsK` with its row and cell visits. -/
def rowsMeter (g : Geo) (fl mags : Array UInt32) : Nat → Plane → Nat → Plane × Nat
  | 0, p, _ => (p, 0)
  | k + 1, p, y =>
    let r := rowMeter fl mags g.w p (y * g.w) ((y + 1) * g.st + 1)
    let q := rowsMeter g fl mags k r.1 (y + 1)
    (q.1, r.2 + q.2 + 1)

/-- **The compiled output fill** visits each of the `k` rows once and each cell once. -/
theorem fill_rows_work (g : Geo) (fl mags : Array UInt32) (k : Nat) (p : Plane) (y : Nat) :
    rowsMeter g fl mags k p y = (fillRows g fl mags k p y, k * (g.w + 1)) := by
  induction k generalizing p y with
  | zero => simp only [rowsMeter, fillRows, Nat.zero_mul]
  | succ k ih =>
    simp only [rowsMeter, fillRows, rowMeter_eq, ih, Nat.succ_mul]
    refine Prod.ext rfl ?_
    dsimp only; omega

end JPEG2000.Spec.Resources.Compiled
