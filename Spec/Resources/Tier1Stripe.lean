import Spec.Resources.Tier1CompactWork

/-!
# Work of the compiled Tier-1 stripe scan (Plan.md §§4, 6, T.800 D.1–D.4)

The compact pass executes the register-carrying scan through a compiler-proved
replacement. Count its transitions on the actual evolving state, including a
skipped column or an interrupted cleanup run, against the existing pass allowance.
-/

namespace JPEG2000.Spec.Resources.Tier1Work
open JPEG2000.Tier1

/-- Result and number of row and column transitions in one compiled D.1 stripe. -/
def stripeMeter (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (st rows cols top pending i : Nat) (s : St) : St × Nat :=
  match pending with
  | n+1 =>
    let q := stripeMeter start step st rows cols top n (i+st) (step s i)
    (q.1,q.2+1)
  | 0 => match cols with
    | 0 => (s,0)
    | k+1 =>
      let r := start s top rows
      let q := stripeMeter start step st rows k (top+1) r.count r.index r.state
      (q.1,q.2+1)
termination_by (cols,pending)

/-- The measured execution gives the exact state returned by the compiled loop and
charges one transition per reached column plus at most its remaining row count. -/
theorem stripe_work (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (st rows cols top pending i : Nat) (s : St)
    (bound : ∀ t j, (start t j rows).count ≤ rows) :
    let q := stripeMeter start step st rows cols top pending i s
    q.1 = stripeLoop start step st rows cols top pending i s.mq s.flags s.mags ∧
      q.2 ≤ pending + cols*(rows+1) := by
  fun_induction stripeMeter
  all_goals dsimp only
  case case1 cols top i s n q ih =>
    rw [stripeLoop.eq_def]
    have visits : q.2 ≤ n + cols*(rows+1) := ih.2
    exact ⟨ih.1, by omega⟩
  case case2 =>
    rw [stripeLoop.eq_def]
    exact ⟨rfl,Nat.zero_le _⟩
  case case3 top i s k r q ih =>
    rw [stripeLoop.eq_def]
    have count : r.count ≤ rows := bound s top
    have visits : q.2 ≤ r.count + k*(rows+1) := ih.2
    refine ⟨ih.1, ?_⟩
    rw [Nat.succ_mul]
    omega

/-- Every skip or cleanup prefix in the seven specializations supplies at most the
number of rows in its column, including a run interrupted on its final row. -/
theorem stripe_prefix (skip : St → Nat → Nat → Bool) (g : Geo)
    (significant : St → Nat → St) (s : St) (i rows : Nat) :
    (skipSpan skip s i rows).count ≤ rows ∧
    (cleanupPrefix g significant (fun n t j => RowSpan.mk n j t) s i rows).count ≤ rows := by
  constructor
  · simp only [skipSpan]
    split <;> omega
  · unfold cleanupPrefix
    split
    next h =>
      have hr : rows = 4 := by
        simp only [rlCond, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      dsimp only
      split <;> dsimp only <;> omega
    next => exact Nat.le_refl _

/-- Summing the full-column transition allowances over the actual D.1 stripe count
fits the existing compact pass budget for every width and height. -/
theorem stripe_pass_budget (w h : Nat) :
    ((h+3)/4)*(w*(4+1)) ≤ passBudget w h := by
  unfold passBudget
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  omega
/-- State and transitions over the remaining stripes of a compact pass. -/
def spanMeter (start : St → Nat → Nat → RowSpan) (step : St → Nat → St) (g : Geo) :
    Nat → St → Nat → St × Nat
  | 0, s, _ => (s,0)
  | k+1, s, y =>
    let first := stripeMeter start step g.st (min 4 (g.h-y)) g.w ((y+1)*g.st+1) 0 0 s
    let rest := spanMeter start step g k first.1 (y+4)
    (rest.1,first.2+rest.2)

private theorem span_bound (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (g : Geo) (fits : ∀ s i n, (start s i n).count ≤ n) (k : Nat) (s : St) (y : Nat) :
    let m := spanMeter start step g k s y
    m.1 = spanStripes start step g k s y ∧ m.2 ≤ k*(g.w*5) := by
  induction k generalizing s y with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    let n := min 4 (g.h-y)
    let first := stripeMeter start step g.st n g.w ((y+1)*g.st+1) 0 0 s
    obtain ⟨eqn,cap⟩ := stripe_work start step g.st n g.w ((y+1)*g.st+1) 0 0 s (fun t j => fits t j n)
    obtain ⟨erases,bound⟩ := ih first.1 (y+4)
    have small : n+1 ≤ 5 := by dsimp [n]; omega
    have visited : first.2 ≤ g.w*5 := Nat.le_trans (by simpa only [Nat.zero_add] using cap)
      (Nat.mul_le_mul_left _ small)
    constructor
    · simp only [spanMeter,spanStripes]
      rw [←eqn]
      exact erases
    · change first.2 + (spanMeter start step g k first.1 (y+4)).2 ≤ _
      rw [Nat.succ_mul, Nat.add_comm (k*(g.w*5))]
      exact Nat.add_le_add visited bound

/-- The compiled block scan returns the metered state. All row, column and skip
transitions fit the same S3 pass allowance as the reference scan. -/
theorem fused_scan_work (start : St → Nat → Nat → RowSpan) (step : St → Nat → St)
    (g : Geo) (s : St) (fits : ∀ t i n, (start t i n).count ≤ n) :
    let m := spanMeter start step g ((g.h+3)/4) s 0
    m.1 = scanSpans start step g s ∧ m.2 ≤ passBudget g.w g.h := by
  obtain ⟨eqn,bound⟩ := span_bound start step g fits ((g.h+3)/4) s 0
  exact ⟨eqn,Nat.le_trans bound (stripe_pass_budget ..)⟩

/-- All compact MQ and raw pass specializations use one of these two prefixes.
Their concrete compiled states and transition bounds require no input hypotheses. -/
theorem compact_scan_work (skip : St → Nat → Nat → Bool) (significant step : St → Nat → St)
    (g : Geo) (s : St) :
    let within := fun (start : St → Nat → Nat → RowSpan) =>
      let m := spanMeter start step g ((g.h+3)/4) s 0
      m.1 = scanSpans start step g s ∧ m.2 ≤ passBudget g.w g.h
    within (skipSpan skip) ∧ within (cleanupPrefix g significant (fun n t j => ⟨n,j,t⟩)) :=
  ⟨fused_scan_work _ _ g s (fun t i n => (stripe_prefix skip g significant t i n).1),
   fused_scan_work _ _ g s (fun t i n => (stripe_prefix skip g significant t i n).2)⟩

end JPEG2000.Spec.Resources.Tier1Work
