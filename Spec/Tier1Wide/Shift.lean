import Spec.Tier1Equiv.Clamp

/-!
# Annex D decisions do not depend on magnitudes (Plan.md §§4, 5.1; T.800 Annex D)

Two spec states with the same coder and the same coefficient flags take the same decisions.
If one codes plane `q + s` where the other codes plane `q`, their magnitudes stay related by
`mag = H + 2^s · mag'` for a fixed offset `H` per coefficient (`Shift`). The wide decoder on
compact kernels (`JPEG2000.Tier1.WideLimbs`) uses this once per limb.
-/

namespace JPEG2000.Spec.Tier1Wide.Shift

open Spec.Tier1 (Coeff Geom DecState Mode)
open Tier1Equiv (coeffAt_setCoeff mem_stripeColumns decodeBit_coeffs)
open Tier1EquivM (decodeBit_eq rawBit_eq)

/-- One coefficient of the two states. -/
structure CellRel (H s : Nat) (c c' : Coeff) : Prop where
  /-- Same significance. -/
  sig : c.sig = c'.sig
  /-- Same sign. -/
  sign : c.sign = c'.sign
  /-- Same visited mark. -/
  visited : c.visited = c'.visited
  /-- Same refinement mark. -/
  refined : c.refined = c'.refined
  /-- Magnitudes up to offset and scale. -/
  mag : c.mag = H + 2 ^ s * c'.mag
  /-- An insignificant coefficient has no sign. -/
  neg : c.sig = false → c.sign = false

/-- The two states (module doc). -/
structure ShiftRel (g : Geom) (H : Nat → Nat → Nat) (s : Nat) (d d' : DecState) : Prop where
  /-- Same MQ registers. -/
  mq : d.mq = d'.mq
  /-- Same contexts. -/
  cxs : d.cxs = d'.cxs
  /-- Same raw reader. -/
  raw : d.raw = d'.raw
  /-- Same D.5 error count. -/
  bad : d.badSegSymbols = d'.badSegSymbols
  /-- Raster size. -/
  size : d.coeffs.size = g.width * g.height
  /-- Raster size. -/
  size' : d'.coeffs.size = g.width * g.height
  /-- Related coefficients. -/
  cell : ∀ x y : Nat, x < g.width → y < g.height →
    CellRel (H x y) s (g.coeffAt d.coeffs x y) (g.coeffAt d'.coeffs x y)

section
variable {g : Geom} {H : Nat → Nat → Nat} {s : Nat} {d d' : DecState}

private theorem at_flags (R : ShiftRel g H s d d') (X Y : Int) :
    (g.coeffAt d.coeffs X Y).sig = (g.coeffAt d'.coeffs X Y).sig ∧
    (g.coeffAt d.coeffs X Y).sign = (g.coeffAt d'.coeffs X Y).sign := by
  by_cases hin : 0 ≤ X ∧ X < g.width ∧ 0 ≤ Y ∧ Y < g.height
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hin.1
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hin.2.2.1
    have := R.cell x y (by omega) (by omega)
    exact ⟨this.sig, this.sign⟩
  · simp only [Geom.coeffAt, hin, ↓reduceIte, and_self]

private theorem nb_flags (R : ShiftRel g H s d d') (y : Nat) (X Y : Int) :
    (g.nbAt d.coeffs y X Y).sig = (g.nbAt d'.coeffs y X Y).sig ∧
    (g.nbAt d.coeffs y X Y).sign = (g.nbAt d'.coeffs y X Y).sign := by
  unfold Geom.nbAt
  split
  · exact ⟨rfl, rfl⟩
  · exact at_flags R X Y

private theorem counts_eq (R : ShiftRel g H s d d') (x y : Nat) :
    g.sigCounts d.coeffs x y = g.sigCounts d'.coeffs x y := by
  simp only [Geom.sigCounts, Geom.nbSig, (nb_flags R _ _ _).1]

private theorem any_eq (R : ShiftRel g H s d d') (x y : Nat) :
    g.anySigNeighbour d.coeffs x y = g.anySigNeighbour d'.coeffs x y := by
  simp only [Geom.anySigNeighbour, counts_eq R]

private theorem zc_eq (R : ShiftRel g H s d d') (x y : Nat) :
    g.zcCtx d.coeffs x y = g.zcCtx d'.coeffs x y := by
  simp only [Geom.zcCtx, counts_eq R]

private theorem sc_eq (R : ShiftRel g H s d d') (x y : Nat) :
    g.signContext d.coeffs x y = g.signContext d'.coeffs x y := by
  simp only [Geom.signContext, Geom.nbSign, (nb_flags R _ _ _).1, (nb_flags R _ _ _).2]

private theorem bit_rel (R : ShiftRel g H s d d') (cx : Nat) :
    ∃ v e e', d.decodeBit cx = (v, e) ∧ d'.decodeBit cx = (v, e') ∧ ShiftRel g H s e e' ∧
      e.coeffs = d.coeffs ∧ e'.coeffs = d'.coeffs := by
  rw [decodeBit_eq, decodeBit_eq, ← R.mq, ← R.cxs]
  exact ⟨_, _, _, rfl, rfl, ⟨rfl, rfl, R.raw, R.bad, R.size, R.size', R.cell⟩, rfl, rfl⟩

private theorem raw_rel (R : ShiftRel g H s d d') :
    ∃ v e e', d.rawBit = (v, e) ∧ d'.rawBit = (v, e') ∧ ShiftRel g H s e e' ∧
      e.coeffs = d.coeffs ∧ e'.coeffs = d'.coeffs := by
  rw [rawBit_eq, rawBit_eq, ← R.raw]
  exact ⟨_, _, _, rfl, rfl, ⟨R.mq, R.cxs, rfl, R.bad, R.size, R.size', R.cell⟩, rfl, rfl⟩

private theorem set_rel (R : ShiftRel g H s d d') {x y : Nat} (hx : x < g.width) (hy : y < g.height)
    {c c' : Coeff} (hc : CellRel (H x y) s c c') :
    ShiftRel g H s { d with coeffs := g.setCoeff d.coeffs x y c }
      { d' with coeffs := g.setCoeff d'.coeffs x y c' } := by
  refine ⟨R.mq, R.cxs, R.raw, R.bad, by simp [Geom.setCoeff, R.size],
    by simp [Geom.setCoeff, R.size'], fun X Y hX hY => ?_⟩
  simp only
  rw [coeffAt_setCoeff g _ R.size x y hx hy, coeffAt_setCoeff g _ R.size' x y hx hy]
  split
  · rename_i e
    obtain rfl : X = x := by omega
    obtain rfl : Y = y := by omega
    exact hc
  · exact R.cell X Y hX hY

private theorem mag_add (H s m q : Nat) : H + 2 ^ s * m + 2 ^ (q + s) = H + 2 ^ s * (m + 2 ^ q) := by
  rw [Nat.mul_add, ← Nat.pow_add, Nat.add_comm s q, Nat.add_assoc]

variable (q : Nat)

private theorem become_rel (R : ShiftRel g H s d d') (vis : Bool) {x y : Nat} (hx : x < g.width)
    (hy : y < g.height) :
    ShiftRel g H s (Spec.Tier1.becomeSignificant g (q + s) vis d x y)
      (Spec.Tier1.becomeSignificant g q vis d' x y) := by
  simp only [Spec.Tier1.becomeSignificant, Spec.Tier1.decodeSign, sc_eq R]
  obtain ⟨v, e, e', h1, h2, R1, c1, c2⟩ := bit_rel R (g.signContext d'.coeffs x y).1
  simp only [h1, h2]
  have C := R1.cell x y hx hy
  exact set_rel R1 hx hy ⟨rfl, rfl, rfl, C.refined, by simp only [C.mag, mag_add], fun h => by cases h⟩

private theorem zero_rel (R : ShiftRel g H s d d') (vis : Bool) {x y : Nat} (hx : x < g.width)
    (hy : y < g.height) :
    ShiftRel g H s (Spec.Tier1.zeroCode g (q + s) vis d x y) (Spec.Tier1.zeroCode g q vis d' x y) := by
  simp only [Spec.Tier1.zeroCode, zc_eq R]
  obtain ⟨v, e, e', h1, h2, R1, c1, c2⟩ := bit_rel R (g.zcCtx d'.coeffs x y)
  simp only [h1, h2]
  split
  · exact become_rel q R1 vis hx hy
  · have C := R1.cell x y hx hy
    exact set_rel R1 hx hy ⟨C.sig, C.sign, rfl, C.refined, C.mag, C.neg⟩

private theorem sp_rel (R : ShiftRel g H s d d') (pos : Nat × Nat)
    (hp : pos.1 < g.width ∧ pos.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.sigPropStep g (q + s) d pos) (Spec.Tier1.sigPropStep g q d' pos) := by
  obtain ⟨x, y⟩ := pos
  simp only [Spec.Tier1.sigPropStep, any_eq R, (R.cell x y hp.1 hp.2).sig]
  split
  · exact zero_rel q R true hp.1 hp.2
  · exact R

private theorem refine_cell {H s : Nat} {c c' : Coeff} (C : CellRel H s c c') (v : Bool) (hs : c.sig = true) :
    CellRel H s { c with mag := c.mag + (if v then 2 ^ (q + s) else 0), refined := true, lsbPlane := q + s }
      { c' with mag := c'.mag + (if v then 2 ^ q else 0), refined := true, lsbPlane := q } := by
  refine ⟨C.sig, C.sign, C.visited, rfl, ?_, fun h => by simp [hs] at h⟩
  cases v
  · simpa using C.mag
  · simp only [↓reduceIte, C.mag, mag_add]

private theorem mr_rel (R : ShiftRel g H s d d') (pos : Nat × Nat)
    (hp : pos.1 < g.width ∧ pos.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.magRefStep g (q + s) d pos) (Spec.Tier1.magRefStep g q d' pos) := by
  obtain ⟨x, y⟩ := pos
  have C := R.cell x y hp.1 hp.2
  have hcx : g.mrCtx d.coeffs x y = g.mrCtx d'.coeffs x y := by
    simp only [Geom.mrCtx, any_eq R, C.refined]
  simp only [Spec.Tier1.magRefStep, hcx, ← C.sig, ← C.visited]
  split
  · rename_i hs
    obtain ⟨v, e, e', h1, h2, R1, c1, c2⟩ := bit_rel R (g.mrCtx d'.coeffs x y)
    simp only [h1, h2]
    refine set_rel R1 hp.1 hp.2 (refine_cell q (R1.cell x y hp.1 hp.2) v ?_)
    rw [c1]
    simp only [Bool.and_eq_true] at hs
    exact hs.1
  · exact R

private theorem rawSp_rel (R : ShiftRel g H s d d') (pos : Nat × Nat)
    (hp : pos.1 < g.width ∧ pos.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.rawSigPropStep g (q + s) d pos) (Spec.Tier1.rawSigPropStep g q d' pos) := by
  obtain ⟨x, y⟩ := pos
  simp only [Spec.Tier1.rawSigPropStep, any_eq R, (R.cell x y hp.1 hp.2).sig]
  split
  · obtain ⟨v, e, e', h1, h2, R1, c1, c2⟩ := raw_rel R
    simp only [h1, h2]
    split
    · obtain ⟨n, f, f', h3, h4, R2, c3, c4⟩ := raw_rel R1
      simp only [h3, h4]
      have C := R2.cell x y hp.1 hp.2
      exact set_rel R2 hp.1 hp.2 ⟨rfl, rfl, rfl, C.refined, by simp only [C.mag, mag_add], fun h => by cases h⟩
    · have C := R1.cell x y hp.1 hp.2
      exact set_rel R1 hp.1 hp.2 ⟨C.sig, C.sign, rfl, C.refined, C.mag, C.neg⟩
  · exact R

private theorem rawMr_rel (R : ShiftRel g H s d d') (pos : Nat × Nat)
    (hp : pos.1 < g.width ∧ pos.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.rawMagRefStep g (q + s) d pos) (Spec.Tier1.rawMagRefStep g q d' pos) := by
  obtain ⟨x, y⟩ := pos
  have C := R.cell x y hp.1 hp.2
  simp only [Spec.Tier1.rawMagRefStep, ← C.sig, ← C.visited]
  split
  · rename_i hs
    obtain ⟨v, e, e', h1, h2, R1, c1, c2⟩ := raw_rel R
    simp only [h1, h2]
    refine set_rel R1 hp.1 hp.2 (refine_cell q (R1.cell x y hp.1 hp.2) v ?_)
    rw [c1]
    simp only [Bool.and_eq_true] at hs
    exact hs.1
  · exact R

private theorem cu_rel (R : ShiftRel g H s d d') (pos : Nat × Nat)
    (hp : pos.1 < g.width ∧ pos.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.cleanupStep g (q + s) d pos) (Spec.Tier1.cleanupStep g q d' pos) := by
  obtain ⟨x, y⟩ := pos
  have C := R.cell x y hp.1 hp.2
  simp only [Spec.Tier1.cleanupStep, C.sig, C.visited]
  split
  · exact zero_rel q R false hp.1 hp.2
  · exact R

private theorem col_rel (R : ShiftRel g H s d d') (col : List (Nat × Nat))
    (hc : ∀ p ∈ col, p.1 < g.width ∧ p.2 < g.height) :
    ShiftRel g H s (Spec.Tier1.cleanupColumn g (q + s) d col) (Spec.Tier1.cleanupColumn g q d' col) := by
  have fold (l : List (Nat × Nat)) (sub : l ⊆ col) {e e' : DecState} (R : ShiftRel g H s e e') :
      ShiftRel g H s (l.foldl (Spec.Tier1.cleanupStep g (q + s)) e)
        (l.foldl (Spec.Tier1.cleanupStep g q) e') :=
    List.foldl_rel R (fun pos hp _ _ R' => cu_rel q R' pos (hc pos (sub hp)))
  have hrl : Spec.Tier1.runLengthColumn g d.coeffs col = Spec.Tier1.runLengthColumn g d'.coeffs col := by
    unfold Spec.Tier1.runLengthColumn
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h ⟨x, y⟩ hp <;> have C := R.cell x y (hc _ hp).1 (hc _ hp).2 <;>
      simpa only [C.sig, C.visited, any_eq R] using h (x, y) hp
  simp only [Spec.Tier1.cleanupColumn, hrl]
  split
  · obtain ⟨v, e, e', h1, h2, R1, -, -⟩ := bit_rel R Spec.Tier1.ctxRunLength
    simp only [h1, h2]
    split
    · exact R1
    · obtain ⟨b1, f, f', h3, h4, R2, -, -⟩ := bit_rel R1 Spec.Tier1.ctxUniform
      obtain ⟨b0, k, k', h5, h6, R3, -, -⟩ := bit_rel R2 Spec.Tier1.ctxUniform
      simp only [h3, h4, h5, h6]
      have sub : col.drop ((if b1 then 2 else 0) + (if b0 then 1 else 0)) ⊆ col :=
        fun _ hp => List.mem_of_mem_drop hp
      generalize col.drop ((if b1 then 2 else 0) + (if b0 then 1 else 0)) = l at sub
      cases l with
      | nil => exact R3
      | cons pos rest =>
        have hp := hc pos (sub (by simp))
        exact fold rest (fun _ h => sub (List.mem_cons_of_mem _ h)) (become_rel q R3 false hp.1 hp.2)
  · exact fold col (fun _ h => h) R

private theorem scan_rel (step step' : DecState → Nat × Nat → DecState)
    (hs : ∀ e e' pos, ShiftRel g H s e e' → pos.1 < g.width ∧ pos.2 < g.height →
      ShiftRel g H s (step e pos) (step' e' pos)) (R : ShiftRel g H s d d') :
    ShiftRel g H s ((Spec.Tier1.scanOrder g.width g.height).foldl step d)
      ((Spec.Tier1.scanOrder g.width g.height).foldl step' d') :=
  List.foldl_rel R (fun pos hp _ _ R' => hs _ _ pos R' (Spec.Tier1.mem_scanOrder hp))

private theorem clean_rel (R : ShiftRel g H s d d') :
    ShiftRel g H s (Spec.Tier1.cleanupPass g (q + s) d) (Spec.Tier1.cleanupPass g q d') := by
  have R1 := List.foldl_rel (l := Spec.Tier1.stripeColumns g.width g.height) R
    (fun col hc _ _ R' => col_rel q R' col (mem_stripeColumns hc))
  unfold Spec.Tier1.cleanupPass
  dsimp only
  refine ⟨R1.mq, R1.cxs, R1.raw, R1.bad, by simp [Spec.Tier1.clearVisited, R1.size],
    by simp [Spec.Tier1.clearVisited, R1.size'], fun x y hx hy => ?_⟩
  have C := R1.cell x y hx hy
  simp only [Spec.Tier1.clearVisited]
  rw [Tier1Equiv.coeffAt_map _ _ _ rfl, Tier1Equiv.coeffAt_map _ _ _ rfl]
  exact ⟨C.sig, C.sign, rfl, C.refined, C.mag, C.neg⟩

private theorem seg_rel (R : ShiftRel g H s d d') :
    ShiftRel g H s (Spec.Tier1.segSymbol d) (Spec.Tier1.segSymbol d') := by
  obtain ⟨b3, d3, e3, h3, k3, R3, -, -⟩ := bit_rel R Spec.Tier1.ctxUniform
  obtain ⟨b2, d2, e2, h2, k2, R2, -, -⟩ := bit_rel R3 Spec.Tier1.ctxUniform
  obtain ⟨b1, d1, e1, h1, k1, R1, -, -⟩ := bit_rel R2 Spec.Tier1.ctxUniform
  obtain ⟨b0, d0, e0, h0, k0, R0, -, -⟩ := bit_rel R1 Spec.Tier1.ctxUniform
  simp only [Spec.Tier1.segSymbol, h3, k3, h2, k2, h1, k1, h0, k0]
  split
  · exact R0
  · exact ⟨R0.mq, R0.cxs, R0.raw, congrArg (· + 1) R0.bad, R0.size, R0.size', R0.cell⟩

/-- One coding pass of any style, on planes `s` apart. -/
theorem runPassM_shift (md : Mode) (K K' i : Nat)
    (hp : Spec.Tier1.passPlane K i = Spec.Tier1.passPlane K' i + s) (R : ShiftRel g H s d d') :
    ShiftRel g H s (Spec.Tier1.runPassM md g K d i) (Spec.Tier1.runPassM md g K' d' i) := by
  have body : ShiftRel g H s
      (if Spec.Tier1.isRawPass md i then Spec.Tier1.runRawPass g K d i else Spec.Tier1.runPass g K d i)
      (if Spec.Tier1.isRawPass md i then Spec.Tier1.runRawPass g K' d' i
        else Spec.Tier1.runPass g K' d' i) := by
    split
    · unfold Spec.Tier1.runRawPass
      rw [hp]
      cases Spec.Tier1.passKind i
      · exact scan_rel _ _ (fun _ _ pos R' h => rawSp_rel _ R' pos h) R
      · exact scan_rel _ _ (fun _ _ pos R' h => rawMr_rel _ R' pos h) R
      · exact clean_rel _ R
    · unfold Spec.Tier1.runPass
      rw [hp]
      cases Spec.Tier1.passKind i
      · exact scan_rel _ _ (fun _ _ pos R' h => sp_rel _ R' pos h) R
      · exact scan_rel _ _ (fun _ _ pos R' h => mr_rel _ R' pos h) R
      · exact clean_rel _ R
  unfold Spec.Tier1.runPassM
  dsimp only
  generalize (if Spec.Tier1.isRawPass md i = true then Spec.Tier1.runRawPass g K d i
    else Spec.Tier1.runPass g K d i) = a at body ⊢
  generalize (if Spec.Tier1.isRawPass md i = true then Spec.Tier1.runRawPass g K' d' i
    else Spec.Tier1.runPass g K' d' i) = a' at body ⊢
  have sym : ShiftRel g H s
      (if (md.segSymbols && Spec.Tier1.passKind i == .cleanup) = true then Spec.Tier1.segSymbol a else a)
      (if (md.segSymbols && Spec.Tier1.passKind i == .cleanup) = true then Spec.Tier1.segSymbol a' else a') := by
    split
    · exact seg_rel body
    · exact body
  split
  · exact ⟨sym.mq, rfl, sym.raw, sym.bad, sym.size, sym.size', sym.cell⟩
  · exact sym

/-- Starting a codeword segment on both sides. -/
theorem startSegment_shift (md : Mode) (i : Nat) (bytes : List UInt8) (R : ShiftRel g H s d d') :
    ShiftRel g H s (Spec.Tier1.startSegment md d i bytes) (Spec.Tier1.startSegment md d' i bytes) := by
  unfold Spec.Tier1.startSegment
  split
  · exact ⟨R.mq, R.cxs, rfl, R.bad, R.size, R.size', R.cell⟩
  · exact ⟨rfl, R.cxs, R.raw, R.bad, R.size, R.size', R.cell⟩

end

end JPEG2000.Spec.Tier1Wide.Shift
