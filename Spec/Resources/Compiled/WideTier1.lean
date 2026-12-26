import JPEG2000.Tier1.WideLimbs
import Spec.Resources.Compiled.Tier1

/-!
# Work and storage of the compiled wide Tier-1 path (Plan.md §§3, 4, 6; T.800 Annex D)

Blocks above 31 bit-planes run the compact kernels on limbs of 31 planes
(`JPEG2000.Tier1.WideLimbs`). The meters below return the decoder's own result. A pass costs
what a compact pass costs; each new limb adds one zeroed bordered array, and a block with `K`
planes has at most `(K − 1) / 31` finished limbs besides the current one.
-/

namespace JPEG2000.Spec.Resources.Compiled.WideTier1

open JPEG2000.Tier1
open JPEG2000.Tier1.WideLimbs
open JPEG2000.Spec.Resources.Tier1Work
open JPEG2000.Spec.Resources.Compiled

/-- `WideLimbs.runPass` with its work: the compact pass, and `size + 1` for a new limb. -/
def limbPassMeter (m : Style) (g : Geo) (K : Nat) (s : State) (i : Nat) : State × Nat :=
  let t := if startsLimb K i then (nextLimb s, s.st.mags.size + 1) else (s, 0)
  let q := passWorkM m g (K - 31 * (passPlane K i / 31)) t.1.st t.1.bad i
  (⟨q.1.1, q.1.2, t.1.hi⟩, t.2 + q.2)

/-- `WideLimbs.runPasses` with its work. -/
def limbPassesMeter (m : Style) (g : Geo) (K : Nat) : Nat → State → Nat → State × Nat
  | 0, s, _ => (s, 0)
  | n + 1, s, i =>
    let p := limbPassMeter m g K s i
    let q := limbPassesMeter m g K n p.1 (i + 1)
    (q.1, p.2 + q.2)

/-- `WideLimbs.runSegments` with its work: one unit per restart. -/
def limbSegsMeter (m : Style) (data : ByteArray) (g : Geo) (K : Nat) :
    List Seg → Nat → State → State × Nat
  | [], _, s => (s, 0)
  | sg :: rest, i, s =>
    let p := limbPassesMeter m g K sg.passes ⟨startSegment m data s.st i sg, s.bad, s.hi⟩ i
    let q := limbSegsMeter m data g K rest (i + sg.passes) p.1
    (q.1, 1 + p.2 + q.2)

/-- Both current arrays, and every finished limb, are the bordered raster. -/
structure Sized (g : Geo) (s : State) : Prop where
  /-- Flag words. -/
  flags : Framed g s.st
  /-- Current limb. -/
  mags : s.st.mags.size = (g.w + 2) * (g.h + 2)
  /-- Finished limbs. -/
  hi : ∀ a ∈ s.hi, a.size = (g.w + 2) * (g.h + 2)

/-- Work of one limb pass, limb growth and sizes. -/
private theorem pass_ok (m : Style) (g : Geo) (K : Nat) (s : State) (i : Nat) (Z : Sized g s) :
    let v := limbPassMeter m g K s i
    let A := (g.w + 2) * (g.h + 2)
    v.1 = runPass m g K s i ∧ Sized g v.1 ∧
      v.2 + (A + 1) * s.hi.length ≤ 2 * passCharge g.w g.h A + (A + 1) * v.1.hi.length ∧
      v.1.hi.length = s.hi.length + (if startsLimb K i then 1 else 0) := by
  have core : ∀ t : State, Sized g t → ∀ K',
      (passWorkM m g K' t.st t.bad i).1 = runPassM m g K' t.st t.bad i ∧
      Sized g ⟨(runPassM m g K' t.st t.bad i).1, (runPassM m g K' t.st t.bad i).2, t.hi⟩ ∧
      (passWorkM m g K' t.st t.bad i).2 ≤ 2 * passCharge g.w g.h ((g.w + 2) * (g.h + 2)) := by
    intro t T K'
    obtain ⟨e, b⟩ := pass_workM m g K' t.st t.bad i T.flags
    have c := (compact_storage m g K' default [.pass i] [] t.st t.bad).2
    have c1 := congrArg Prod.fst c
    have c2 := congrArg Prod.snd c
    exact ⟨e, ⟨⟨T.flags.1, c1.trans T.flags.2⟩, c2.trans T.mags, T.hi⟩, T.flags.2 ▸ b⟩
  dsimp only
  cases hs : startsLimb K i
  · obtain ⟨e, z, b⟩ := core s Z (K - 31 * (passPlane K i / 31))
    simp only [limbPassMeter, WideLimbs.runPass, hs, Bool.false_eq_true, ↓reduceIte, e]
    exact ⟨trivial, z, by omega, rfl⟩
  · have Z' : Sized g (nextLimb s) :=
      ⟨Z.flags, by simp only [nextLimb, Array.size_replicate]; exact Z.mags, fun a ha => by
        simp only [nextLimb, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact Z.mags
        · exact Z.hi a ha⟩
    obtain ⟨e, z, b⟩ := core _ Z' (K - 31 * (passPlane K i / 31))
    have l : (nextLimb s).hi.length = s.hi.length + 1 := rfl
    simp only [limbPassMeter, WideLimbs.runPass, hs, ↓reduceIte, e]
    refine ⟨trivial, z, ?_, l⟩
    rw [l, Z.mags, Nat.mul_succ ((g.w + 2) * (g.h + 2) + 1)]
    omega

/-- The limb index falls by one exactly at a new limb. -/
private theorem limb_index {K i : Nat} (hi : i < 3 * K - 2) :
    passPlane K (i - 1) / 31 = passPlane K i / 31 + (if startsLimb K i then 1 else 0) := by
  unfold startsLimb passKind
  by_cases h0 : i = 0
  · subst h0; rfl
  · simp only [h0, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, not_false_eq_true,
      true_and]
    unfold passPlane
    split <;> omega

private theorem passes_ok (m : Style) (g : Geo) (K : Nat) : ∀ n (s : State) (i : Nat),
    i + n ≤ 3 * K - 2 → Sized g s →
    let v := limbPassesMeter m g K n s i
    let A := (g.w + 2) * (g.h + 2)
    v.1 = runPasses m g K n s i ∧ Sized g v.1 ∧
      v.2 + (A + 1) * s.hi.length ≤ 2 * passCharge g.w g.h A * n + (A + 1) * v.1.hi.length ∧
      v.1.hi.length + passPlane K (i + n - 1) / 31 = s.hi.length + passPlane K (i - 1) / 31
  | 0, s, i, _, Z => ⟨rfl, Z, by simp [limbPassesMeter], rfl⟩
  | n + 1, s, i, hn, Z => by
    obtain ⟨e, z, b, l⟩ := pass_ok m g K s i Z
    obtain ⟨e', z', b', l'⟩ := passes_ok m g K n _ (i + 1) (by omega) z
    have x := limb_index (K := K) (i := i) (by omega)
    dsimp only at *
    simp only [limbPassesMeter, WideLimbs.runPasses]
    refine ⟨by rw [e', e], z', by rw [Nat.mul_succ (2 * _) n]; omega, ?_⟩
    rw [show i + (n + 1) - 1 = i + 1 + n - 1 by omega, l', l, Nat.add_sub_cancel, x]
    omega

private theorem segs_ok (m : Style) (data : ByteArray) (g : Geo) (K : Nat) :
    ∀ (segs : List Seg) (i : Nat) (s : State), i + (segs.map (·.passes)).sum ≤ 3 * K - 2 → Sized g s →
    let v := limbSegsMeter m data g K segs i s
    let A := (g.w + 2) * (g.h + 2)
    let n := (segs.map (·.passes)).sum
    v.1 = runSegments m data g K segs i s ∧ Sized g v.1 ∧
      v.2 + (A + 1) * s.hi.length ≤
        segs.length + 2 * passCharge g.w g.h A * n + (A + 1) * v.1.hi.length ∧
      v.1.hi.length + passPlane K (i + n - 1) / 31 = s.hi.length + passPlane K (i - 1) / 31
  | [], i, s, _, Z => ⟨rfl, Z, by simp [limbSegsMeter], rfl⟩
  | sg :: rest, i, s, hn, Z => by
    simp only [List.map_cons, List.sum_cons] at hn
    have z0 : Sized g ⟨startSegment m data s.st i sg, s.bad, s.hi⟩ := ⟨Z.flags, Z.mags, Z.hi⟩
    obtain ⟨e, z, b, l⟩ := passes_ok m g K sg.passes _ i (by omega) z0
    obtain ⟨e', z', b', l'⟩ := segs_ok m data g K rest (i + sg.passes) _ (by omega) z
    dsimp only at *
    simp only [limbSegsMeter, runSegments, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by rw [e', e], z', by rw [Nat.mul_add (2 * _) sg.passes]; omega, ?_⟩
    rw [← Nat.add_assoc, l', l]

/-- **The compiled wide segment loop.** From the initial state of `WideLimbs.decode`, the meter
returns the state of `runSegments`. Its work is at most one unit per segment, twice the compact
pass charge per pass (`Compiled.Tier1.pass_workM`), and one zeroed bordered array per finished
limb. There are at most `(K − 1) / 31` finished limbs, each of the bordered size. -/
theorem limb_work (m : Style) (data : ByteArray) (g : Geo) (K : Nat) (segs : List Seg)
    (hn : (segs.map (·.passes)).sum ≤ 3 * K - 2) (st : St) (bad : Nat) (hf : Framed g st)
    (hm : st.mags.size = (g.w + 2) * (g.h + 2)) :
    let v := limbSegsMeter m data g K segs 0 ⟨st, bad, []⟩
    let A := (g.w + 2) * (g.h + 2)
    v.1 = runSegments m data g K segs 0 ⟨st, bad, []⟩ ∧
      v.2 ≤ segs.length + 2 * passCharge g.w g.h A * (segs.map (·.passes)).sum +
        (A + 1) * ((K - 1) / 31) ∧
      v.1.hi.length ≤ (K - 1) / 31 ∧ Sized g v.1 := by
  obtain ⟨e, z, b, l⟩ := segs_ok m data g K segs 0 ⟨st, bad, []⟩ (by omega) ⟨hf, hm, by simp⟩
  dsimp only at *
  have len : (limbSegsMeter m data g K segs 0 ⟨st, bad, []⟩).1.hi.length ≤ (K - 1) / 31 := by
    have p : passPlane K (0 - 1) = K - 1 := by simp [passPlane]
    rw [p, List.length_nil] at l
    omega
  have := Nat.mul_le_mul_left ((g.w + 2) * (g.h + 2) + 1) len
  exact ⟨e, by simp only [List.length_nil] at b; omega, len, z⟩

/-! ## The output raster -/

/-- `limbsVal`, counting the limbs read. -/
def valMeter (i : Nat) : List (Array UInt32) → Nat × Nat
  | [] => (0, 0)
  | a :: rest =>
    let q := valMeter i rest
    ((fget a i).toNat + 2147483648 * q.1, q.2 + 1)

/-- A magnitude reads each limb once. -/
theorem val_work (i : Nat) : ∀ l, valMeter i l = (limbsVal i l, l.length)
  | [] => rfl
  | a :: rest => by simp [valMeter, limbsVal, val_work i rest]

/-- `pushRow`, counting the cells. -/
def rowMeter (cell : Nat → WidePlain.Cell) : Nat → Nat → Array WidePlain.Cell →
    Array WidePlain.Cell × Nat
  | 0, _, out => (out, 0)
  | k + 1, i, out =>
    let q := rowMeter cell k (i + 1) (out.push (cell i))
    (q.1, q.2 + 1)

/-- `pushRows`, counting the cells and one unit per row. -/
def rowsMeter (cell : Nat → WidePlain.Cell) (w : Nat) : Nat → Nat → Array WidePlain.Cell →
    Array WidePlain.Cell × Nat
  | 0, _, out => (out, 0)
  | k + 1, i, out =>
    let r := rowMeter cell w i out
    let q := rowsMeter cell w k (i + (w + 2)) r.1
    (q.1, r.2 + 1 + q.2)

private theorem rowMeter_eq (cell) (k i : Nat) (out) :
    rowMeter cell k i out = (pushRow cell k i out, k) := by
  induction k generalizing i out with
  | zero => rfl
  | succ k ih => simp only [rowMeter, pushRow, ih]

/-- The raster loop computes each of the `w × h` cells once. -/
theorem raster_work (cell : Nat → WidePlain.Cell) (w h i : Nat) (out : Array WidePlain.Cell) :
    rowsMeter cell w h i out = (pushRows cell w h i out, h * (w + 1)) := by
  induction h generalizing i out with
  | zero => simp [rowsMeter, pushRows]
  | succ h ih =>
    simp only [rowsMeter, pushRows, rowMeter_eq, ih, Nat.succ_mul]
    exact Prod.ext rfl (Nat.add_comm _ _)

end JPEG2000.Spec.Resources.Compiled.WideTier1
