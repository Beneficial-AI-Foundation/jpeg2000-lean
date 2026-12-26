import JPEG2000.Tier2.Packet
import JPEG2000.Assemble

/-!
# Work of the in-place packet body and row copies (Plan.md §3 rule 3, §4 S3, §6; T.800 B.10.8, B.3)

Task 8.2c replaced two loops that copied more than they changed. `readBodyFast` takes a band out
of the precinct before it updates one code-block, so an update stores three slots where the
reference copied the whole code-block array of the band. `blitRowFast` copies a row of a tile as
one byte slice.

**What is counted.** Loop turns, slots stored and bytes copied. That a store or slice copy happens
in place rests on unique ownership at run time, which no theorem here states.
-/

namespace JPEG2000.Spec.Resources.Compiled.Copies

open JPEG2000 JPEG2000.Bytes JPEG2000.Tier2.Packet

/-! ## Packet bodies -/

/-- Units of one contribution: the band and block lookups, the three stores of `updateBlock`
(placeholder, block, band), and for every piece one range taken and one segment entry stored. -/
def contributionWork (c : Contribution) : Nat := 5 + 2 * c.pieces.length

/-- `readBodyFast` over a list of contributions, with its units. A contribution is charged in full
when it is reached, also if one of its pieces is truncated. -/
def bodyMeter : List Contribution → Array BandState → Reader →
    Except Error (Array BandState × Reader) × Nat
  | [], bands, body => (.ok (bands, body), 0)
  | c :: cs, bands, body =>
    match takePieces body c.pieces with
    | .error e => (.error e, contributionWork c)
    | .ok (rs, body) => match bands[c.band]? with
      | none => (.error (.malformed loc "band index out of range"), contributionWork c)
      | some bs => match bs.blocks[c.block]? with
        | none => (.error (.malformed loc "code-block index out of range"), contributionWork c)
        | some cb =>
          let t := bodyMeter cs (updateBlock bands c.band c.block (addPieces cb c.cont rs)) body
          (t.1, contributionWork c + t.2)

private theorem body_le (cs : List Contribution) (bands : Array BandState) (body : Reader) :
    (bodyMeter cs bands body).2 ≤ (cs.map contributionWork).sum := by
  induction cs generalizing bands body with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    unfold bodyMeter
    simp only [List.map_cons, List.sum_cons]
    repeat' split
    all_goals first
      | exact Nat.le_add_right _ _
      | exact Nat.add_le_add_left (ih _ _) _

/-- `readBodyFast` with its units. -/
def readBodyMeter (st : PrecState) (cs : Array Contribution) (body : Reader) :
    Except Error (PrecState × Reader) × Nat :=
  let t := bodyMeter cs.toList st.bands body
  (t.1.map fun r => ({ st with bands := r.1 }, r.2), t.2)

/-- **Compiled packet body.** The meter returns the result of `readBody`, which the compiled
decoder computes with `readBodyFast`, in five units per contribution and two per piece. No term
depends on the number of code-blocks in a band. -/
theorem readBody_work (st : PrecState) (cs : Array Contribution) (body : Reader) :
    (readBodyMeter st cs body).1 = readBodyFast st cs body ∧
      (readBodyMeter st cs body).1 = readBody st cs body ∧
      (readBodyMeter st cs body).2 ≤
        5 * cs.size + 2 * (cs.toList.map fun c => c.pieces.length).sum := by
  have run : (readBodyMeter st cs body).1 = readBodyFast st cs body := by
    unfold readBodyMeter readBodyFast
    dsimp only
    simp only [← Array.forIn_toList]
    generalize cs.toList = xs
    generalize st.bands = bands
    induction xs generalizing bands body with
    | nil => rfl
    | cons c xs ih =>
      unfold bodyMeter
      simp only [List.forIn_cons]
      cases takePieces body c.pieces with
      | error e => rfl
      | ok t =>
        obtain ⟨rs, body⟩ := t
        simp only [bind, Except.bind]
        cases hb : bands[c.band]? with
        | none => rfl
        | some bs =>
          dsimp only
          cases hc : bs.blocks[c.block]? with
          | none => rfl
          | some cb => exact ih _ _
  refine ⟨run, run.trans (congrFun (congrFun (congrFun readBody_eq_fast st) cs) body).symm, ?_⟩
  refine Nat.le_trans (body_le ..) (Nat.le_of_eq ?_)
  rw [← Array.length_toList]
  generalize cs.toList = xs
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, contributionWork]
    omega

/-! ## Row copies -/

/-- `blitRowFast` with the bytes it copies. The reference loop, taken when the run leaves one of
the planes, moves at most `k` cells of four bytes. -/
def blitRowMeter (src : Plane) (k si di : Nat) (dst : Plane) : Plane × Nat :=
  (Assemble.blitRowFast src k si di dst, 4 * k)

/-- `blitRows` with its rows and copied bytes. -/
def blitRowsMeter (src : Plane) (ox oy : Nat) : Nat → Nat → Plane → Plane × Nat
  | 0, _, dst => (dst, 0)
  | k + 1, y, dst =>
    let r := blitRowMeter src src.width (y * src.width) ((oy + y) * dst.width + ox) dst
    let t := blitRowsMeter src ox oy k (y + 1) r.1
    (t.1, 1 + r.2 + t.2)

private theorem rows_work (src : Plane) (ox oy k y : Nat) (dst : Plane) :
    blitRowsMeter src ox oy k y dst = (Assemble.blitRows src ox oy k y dst, k * (1 + 4 * src.width)) := by
  induction k generalizing y dst with
  | zero => simp [blitRowsMeter, Assemble.blitRows]
  | succ k ih =>
    simp only [blitRowsMeter, blitRowMeter, Assemble.blitRows, ih, ← Assemble.blitRow_eq_fast]
    congr 1
    simp only [Nat.add_mul, Nat.one_mul]; omega

/-- `Assemble.blit` with its cost; a refused rectangle copies nothing. -/
def blitMeter (dst src : Plane) (ox oy : Nat) : Except Error Plane × Nat :=
  if ox + src.width ≤ dst.width ∧ oy + src.height ≤ dst.height then
    let t := blitRowsMeter src ox oy src.height 0 dst
    (.ok t.1, t.2)
  else (Assemble.blit dst src ox oy, 0)

/-- **Compiled plane copy**: the bytes of the source plane and one visit per row. -/
theorem blit_work (dst src : Plane) (ox oy : Nat) :
    (blitMeter dst src ox oy).1 = Assemble.blit dst src ox oy ∧
      (blitMeter dst src ox oy).2 ≤ src.height + 4 * (src.width * src.height) := by
  unfold blitMeter
  split
  · rename_i fits
    rw [rows_work, Assemble.blit, ite_eq_left fits]
    refine ⟨rfl, Nat.le_of_eq ?_⟩
    dsimp only
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm src.height]
  · exact ⟨rfl, Nat.zero_le _⟩

end JPEG2000.Spec.Resources.Compiled.Copies
