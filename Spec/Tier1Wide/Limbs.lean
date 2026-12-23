import JPEG2000.Tier1.WideLimbs
import Spec.Tier1Wide.Segments
import Spec.Tier1Wide.Shift

/-!
# Wide blocks on compact kernels: equivalence (Plan.md §§4, 5.1; T.800 Annex D)

`Inv` relates the limb decoder before pass `i` to the Annex D state: the current limb
simulates (C3's relation) a spec state whose planes are shifted down by `31c`, and the full
magnitude is that limb plus the finished ones. A limb stays below `2^32`, so nothing wraps.
`decode_equiv` gives the whole raster and the D.5 count, for every style and plane count.
-/

namespace JPEG2000.Spec.Tier1Wide.Limbs

open JPEG2000
open JPEG2000.Tier2.Geometry (Band)
open JPEG2000.Tier1.WideLimbs (limbsVal startsLimb nextLimb)
open JPEG2000.Spec.Tier1 (Coeff Geom DecState Mode)
open Tier1Equiv
open Tier1EquivM
open Shift

variable {w h : Nat} {b : Band} {vc : Bool} {start : Nat}
variable {m : JPEG2000.Tier1.Style} {md : Mode}

/-- `passF_rel` for any plane count, when the pass codes a plane below 32. -/
private theorem passF_low (hm : StyleRel m md) (hvc : m.vertCausal = vc) (K : Nat)
    (s : JPEG2000.Tier1.St) (d : DecState) (i : Nat) (hp : Spec.Tier1.passPlane K i < 32)
    (R : RelM w h b vc start (Spec.Tier1.isRawPass md i) s d) :
    RelM w h b vc start (Spec.Tier1.isRawPass md i) (passF m (fgeo w h b) K s i)
      (if Spec.Tier1.isRawPass md i then Spec.Tier1.runRawPass (gV w h b vc) K d i
       else Spec.Tier1.runPass (gV w h b vc) K d i) := by
  have hone := hone_of _ hp
  unfold passF Spec.Tier1.runRawPass Spec.Tier1.runPass
  rw [isRawPass_eq hm, hvc]
  generalize hr : Spec.Tier1.isRawPass md i = raw at R ⊢
  cases raw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases passKind_cases i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2]
    · exact sigPropPassM_rel _ _ hone s d R
    · exact magRefPass_relM _ _ hone s d R
    · exact cleanupPassM_rel _ _ hone s d R
  · simp only [↓reduceIte]
    rcases passKind_cases i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2]
    · exact rawSigPropPass_rel _ _ hone s d R
    · exact rawMagRefPass_rel _ _ hone s d R
    · exfalso
      unfold Spec.Tier1.isRawPass at hr
      simp [e2] at hr

/-- `runPassM_rel` and `runPassM_bad` for any plane count, on a plane below 32. -/
private theorem runPassM_low (hm : StyleRel m md) (hvc : m.vertCausal = vc) (K : Nat)
    (s : JPEG2000.Tier1.St) (d : DecState) (bad i : Nat) (hp : Spec.Tier1.passPlane K i < 32)
    (R : RelM w h b vc start (Spec.Tier1.isRawPass md i) s d) (hb : bad = d.badSegSymbols) :
    RelM w h b vc start (Spec.Tier1.isRawPass md i)
      (JPEG2000.Tier1.runPassM m (fgeo w h b) K s bad i).1
      (Spec.Tier1.runPassM md (gV w h b vc) K d i) ∧
    (JPEG2000.Tier1.runPassM m (fgeo w h b) K s bad i).2 =
      (Spec.Tier1.runPassM md (gV w h b vc) K d i).badSegSymbols := by
  rw [runPassM_fst, runPassM_snd]
  unfold Spec.Tier1.runPassM resetF
  dsimp only
  have P := passF_low hm hvc K s d i hp R
  have hD := pass_bad (gV w h b vc) md K d i
  generalize passF m (fgeo w h b) K s i = S at P ⊢
  generalize (if Spec.Tier1.isRawPass md i = true then Spec.Tier1.runRawPass (gV w h b vc) K d i
    else Spec.Tier1.runPass (gV w h b vc) K d i) = D at P hD ⊢
  have hcond : (m.segSymbols && JPEG2000.Tier1.passKind i == 2) =
      (md.segSymbols && Spec.Tier1.passKind i == .cleanup) := by
    rw [hm.segSymbols]
    rcases passKind_cases i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]
  rw [hcond, hm.reset]
  cases hc : (md.segSymbols && Spec.Tier1.passKind i == .cleanup)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨reset_rel P, hb.trans hD.symm⟩
    · exact ⟨P, hb.trans hD.symm⟩
  · have hk : Spec.Tier1.passKind i = .cleanup := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
    have hr : Spec.Tier1.isRawPass md i = false := by
      unfold Spec.Tier1.isRawPass; simp [hk]
    rw [hr] at P ⊢
    simp only [↓reduceIte]
    have S1 := segSymbol_rel P bad
    have S2 := segSymbol_bad P bad (hb.trans hD.symm)
    split
    · exact ⟨reset_rel S1, by rw [S2]⟩
    · exact ⟨S1, S2⟩

/-- The simulation before pass `i`, with limb `c` current (module doc). -/
structure Inv (w h : Nat) (b : Band) (vc : Bool) (start : Nat) (raw : Bool) (K i c : Nat)
    (s : JPEG2000.Tier1.WideLimbs.State) (d : DecState) : Prop where
  /-- The current limb and the finished ones. -/
  limb : ∃ d' H, RelM w h b vc start raw s.st d' ∧ ShiftRel (gV w h b vc) H (31 * c) d d' ∧
    (∀ x y, x < w → y < h →
      H x y = 2 ^ (31 * c) * (2147483648 * limbsVal (bidx w x y) s.hi)) ∧
    AllPV w h b vc (Pre (min (K - 31 * c) 32) (i - 3 * (K - 31 * c - 32))) d'.coeffs
  /-- The D.5 count. -/
  bad : s.bad = d.badSegSymbols
  /-- The Annex D invariant of the full block. -/
  inv : AllPV w h b vc (Pre K i) d.coeffs

private theorem pre_base {K i : Nat} {c : Coeff} (H : Pre K i c) : Base K c := by
  unfold Pre at H
  split at H
  · exact H.1
  · unfold Post at H
    split at H
    · exact H.1
    · exact H.1
    · exact H.1.1

private theorem mag_lt {K i : Nat} {c : Coeff} (H : Pre K i c) (hK : K ≤ 32) : c.mag < 2 ^ 32 := by
  have B := pre_base H
  cases hs : c.sig
  · rw [(B.1 hs).1]; decide
  · exact Nat.lt_of_lt_of_le (B.2 hs).1 (Nat.pow_le_pow_right (by decide) hK)

private theorem kind_congr {i j : Nat} (h : i = j ∨ (1 ≤ i ∧ 1 ≤ j ∧ i % 3 = j % 3)) :
    Spec.Tier1.passKind i = Spec.Tier1.passKind j := by
  rcases h with rfl | ⟨hi, hj, e⟩
  · rfl
  · unfold Spec.Tier1.passKind
    simp only [show i ≠ 0 by omega, show j ≠ 0 by omega, ↓reduceIte,
      show (i - 1) % 3 = (j - 1) % 3 by omega]

/-- The Annex D invariant for a pass renumbered inside a smaller block. -/
private theorem inv_renumber (K K' i j : Nat) (hp : Spec.Tier1.passPlane K' i = Spec.Tier1.passPlane K j)
    (hk : Spec.Tier1.passKind i = Spec.Tier1.passKind j) (hj : j < 3 * K - 2) (d : DecState)
    (H : AllPV w h b vc (Pre K j) d.coeffs) :
    AllPV w h b vc (Pre K (j + 1)) (Spec.Tier1.runPassM md (gV w h b vc) K' d i).coeffs := by
  rw [runPassM_coeffs]
  have e : Pre K (j + 1) = Post K j := by simp [Pre]
  rw [e]
  unfold Pre at H
  split
  · have r : Spec.Tier1.runRawPass (gV w h b vc) K' d i = Spec.Tier1.runRawPass (gV w h b vc) K d j := by
      unfold Spec.Tier1.runRawPass; rw [hp, hk]
    rw [r]; exact runRawPass_invV K j hj d H
  · have r : Spec.Tier1.runPass (gV w h b vc) K' d i = Spec.Tier1.runPass (gV w h b vc) K d j := by
      unfold Spec.Tier1.runPass; rw [hp, hk]
    rw [r]; exact runPass_invV K j hj d H

/-- One pass on the limb of its plane. -/
private theorem pass_inv (hm : StyleRel m md) (hvc : m.vertCausal = vc) {K i c : Nat}
    (hi : i < 3 * K - 2) (hc : c = JPEG2000.Tier1.passPlane K i / 31)
    {s : JPEG2000.Tier1.WideLimbs.State} {d : DecState}
    (R : Inv w h b vc start (Spec.Tier1.isRawPass md i) K i c s d) :
    Inv w h b vc start (Spec.Tier1.isRawPass md i) K (i + 1) c
      ⟨(JPEG2000.Tier1.runPassM m (fgeo w h b) (K - 31 * c) s.st s.bad i).1,
       (JPEG2000.Tier1.runPassM m (fgeo w h b) (K - 31 * c) s.st s.bad i).2, s.hi⟩
      (Spec.Tier1.runPassM md (gV w h b vc) K d i) := by
  obtain ⟨⟨d', H, R1, S, hH, I⟩, hb, J⟩ := R
  unfold JPEG2000.Tier1.passPlane at hc
  have hlow : Spec.Tier1.passPlane (K - 31 * c) i < 32 := by unfold Spec.Tier1.passPlane; omega
  have hsh : Spec.Tier1.passPlane K i = Spec.Tier1.passPlane (K - 31 * c) i + 31 * c := by
    unfold Spec.Tier1.passPlane; omega
  obtain ⟨R2, b2⟩ := runPassM_low hm hvc (K - 31 * c) s.st d' s.bad i hlow R1 (hb.trans S.bad)
  have S2 := runPassM_shift md K (K - 31 * c) i hsh S
  have I2 := inv_renumber (md := md) (min (K - 31 * c) 32) (K - 31 * c) i (i - 3 * (K - 31 * c - 32))
    (by unfold Spec.Tier1.passPlane; omega) (kind_congr (by omega)) (by omega) d' I
  rw [show i - 3 * (K - 31 * c - 32) + 1 = i + 1 - 3 * (K - 31 * c - 32) by omega] at I2
  exact ⟨⟨_, H, R2, S2, hH, I2⟩, b2.trans S2.bad.symm, runPassM_invV md K i hi d J⟩

/-- The coefficient a new limb starts from. -/
private def fresh (c : Coeff) : Coeff := { c with mag := 0, lsbPlane := if c.sig then 31 else 0 }

private theorem fresh_bits (g : Geom) (cs : Array Coeff) (x y j : Nat) :
    specBitV g (cs.map fresh) x y j = specBitV g cs x y j := by
  have hat : ∀ X Y, g.coeffAt (cs.map fresh) X Y = fresh (g.coeffAt cs X Y) :=
    fun X Y => coeffAt_map g cs fresh rfl X Y
  have hnb : ∀ X Y, g.nbAt (cs.map fresh) y X Y = fresh (g.nbAt cs y X Y) := by
    intro X Y
    unfold Geom.nbAt
    split
    · rfl
    · exact hat X Y
  simp only [specBitV, hat, hnb]
  rfl

/-- Moving to the limb of pass `i`. -/
private theorem limb_inv {raw : Bool} {K i : Nat} (hi : i < 3 * K - 2)
    {s : JPEG2000.Tier1.WideLimbs.State} {d : DecState}
    (R : Inv w h b vc start raw K i (JPEG2000.Tier1.passPlane K (i - 1) / 31) s d) :
    Inv w h b vc start raw K i (JPEG2000.Tier1.passPlane K i / 31)
      (if startsLimb K i then nextLimb s else s) d := by
  by_cases hs : startsLimb K i = true
  · simp only [hs, ↓reduceIte]
    simp only [startsLimb, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, JPEG2000.Tier1.passKind] at hs
    obtain ⟨⟨h0, h1⟩, h2⟩ := hs
    simp only [h0, ↓reduceIte] at h1
    generalize hc : JPEG2000.Tier1.passPlane K i / 31 = c
    have hc0 : JPEG2000.Tier1.passPlane K (i - 1) / 31 = c + 1 := by
      unfold JPEG2000.Tier1.passPlane at *; omega
    rw [hc0] at R
    have hie : i - 3 * (K - 31 * c - 32) = 1 ∧ min (K - 31 * c) 32 = 32 := by
      unfold JPEG2000.Tier1.passPlane at *; omega
    obtain ⟨⟨d', H, R1, S, hH, I⟩, hb, J⟩ := R
    obtain ⟨⟨mq, fl, mags⟩, bad, hi'⟩ := s
    have hat : ∀ X Y, (gV w h b vc).coeffAt (d'.coeffs.map fresh) X Y =
        fresh ((gV w h b vc).coeffAt d'.coeffs X Y) := fun X Y => coeffAt_map _ _ fresh rfl X Y
    refine ⟨⟨{ d' with coeffs := d'.coeffs.map fresh },
      fun x y => ((gV w h b vc).coeffAt d.coeffs x y).mag, ?_, ?_, ?_, ?_⟩, hb, J⟩
    · refine ⟨R1.coder, R1.fsize, ?_, by simp [R1.csize], fun x y j hx hy hj => ?_,
        fun x y hx hy => ?_⟩
      · simp only [nextLimb, Array.size_replicate]; exact R1.msize
      · simp only [fresh_bits]; exact R1.flag x y j hx hy hj
      · simp only [nextLimb, fget_replicate, hat]; rfl
    · refine ⟨S.mq, S.cxs, S.raw, S.bad, S.size, by simp [S.size'], fun x y hx hy => ?_⟩
      have C := S.cell x y hx hy
      simp only [hat]
      exact ⟨C.sig, C.sign, C.visited, C.refined, by simp [fresh], C.neg⟩
    · intro x y hx hy
      have hm := R1.mag x y hx hy
      rw [Nat.mod_eq_of_lt (mag_lt (I.2 x y hx hy) (Nat.min_le_right _ _))] at hm
      simp only at hm
      simp only [(S.cell x y hx hy).mag, hH x y hx hy, nextLimb, limbsVal, ← hm]
      rw [show 31 * (c + 1) = 31 * c + 31 by omega, Nat.pow_add,
        show (2 : Nat) ^ 31 = 2147483648 from rfl, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add,
        ← Nat.mul_add, Nat.add_comm]
    · rw [hie.1, hie.2]
      refine ⟨by simp [I.1], fun x y hx hy => ?_⟩
      simp only [hat]
      have hv : ((gV w h b vc).coeffAt d.coeffs x y).visited = false := by
        have P := J.2 x y hx hy
        have hk : Spec.Tier1.passKind (i - 1) = .cleanup := by
          rw [show i - 1 = 3 * ((i - 1) / 3) by omega]; exact passKind_mul3 _
        simp only [Pre, h0, ↓reduceIte, Post, hk] at P
        exact P.2
      have C := S.cell x y hx hy
      refine (show IMR 32 31 _ ∧ _ = false from ⟨⟨⟨fun hs => ⟨rfl, ?_⟩, fun _ => ⟨by simp [fresh], by simp [fresh]⟩⟩,
        fun hs => ?_⟩, C.visited.symm.trans hv⟩)
      · have hs' : ((gV w h b vc).coeffAt d'.coeffs x y).sig = false := hs
        simp [fresh, hs']
      · have hs' : ((gV w h b vc).coeffAt d'.coeffs x y).sig = true := hs
        simp [fresh, hs']
  · have hs' : startsLimb K i = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    have e : JPEG2000.Tier1.passPlane K i / 31 = JPEG2000.Tier1.passPlane K (i - 1) / 31 := by
      by_cases h0 : i = 0
      · subst h0; rfl
      · simp only [startsLimb, JPEG2000.Tier1.passKind, h0, ↓reduceIte, Bool.and_eq_false_iff,
          bne_eq_false_iff_eq, beq_eq_false_iff_ne, false_or] at hs'
        unfold JPEG2000.Tier1.passPlane at *
        omega
    rw [e]; exact R

/-- `Inv` with the limb of the last pass. -/
private abbrev At (w h : Nat) (b : Band) (vc : Bool) (start : Nat) (raw : Bool) (K i : Nat) :=
  Inv w h b vc start raw K i (JPEG2000.Tier1.passPlane K (i - 1) / 31)

private theorem runPasses_inv (hm : StyleRel m md) (hvc : m.vertCausal = vc) {K : Nat} {raw : Bool} :
    ∀ n i (s : JPEG2000.Tier1.WideLimbs.State) (d : DecState), i + n ≤ 3 * K - 2 →
      (∀ q < n, Spec.Tier1.isRawPass md (i + q) = raw) → At w h b vc start raw K i s d →
      At w h b vc start raw K (i + n) (JPEG2000.Tier1.WideLimbs.runPasses m (fgeo w h b) K n s i)
        ((List.range' i n).foldl (Spec.Tier1.runPassM md (gV w h b vc) K) d)
  | 0, _, _, _, _, _, R => R
  | n + 1, i, s, d, hn, hr, R => by
    have h0 := hr 0 (by omega)
    simp only [Nat.add_zero] at h0
    have R1 := limb_inv (by omega) R
    rw [← h0] at R1
    have R2 := pass_inv hm hvc (by omega) rfl R1
    rw [h0] at R2
    rw [List.range'_succ, List.foldl_cons, show i + (n + 1) = i + 1 + n by omega]
    exact runPasses_inv hm hvc n (i + 1) _ _ (by omega)
      (fun q hq => by rw [Nat.add_assoc]; exact hr (1 + q) (by omega)) R2

private theorem runSegments_inv (hm : StyleRel m md) (hvc : m.vertCausal = vc) (data : ByteArray)
    {K : Nat} : ∀ (segs : List JPEG2000.Tier1.Seg) (i start : Nat) (raw : Bool)
      (s : JPEG2000.Tier1.WideLimbs.State) (d : DecState),
      i + (segs.map (·.passes)).sum ≤ 3 * K - 2 → Homog md (segs.map (·.passes)) i →
      At w h b vc start raw K i s d →
      ∃ start raw, At w h b vc start raw K (i + (segs.map (·.passes)).sum)
        (JPEG2000.Tier1.WideLimbs.runSegments m data (fgeo w h b) K segs i s)
        (Spec.Tier1.decodeSegments md (gV w h b vc) K (segs.map (segOf data)) i d)
  | [], _, start, raw, _, _, _, _, R => ⟨start, raw, R⟩
  | sg :: rest, i, start, raw, ⟨st, bad, hi⟩, d, hn, ⟨hh, ht⟩, R => by
    simp only [List.map_cons, List.sum_cons] at hn ⊢
    obtain ⟨⟨d', H, R1, S, hH, I⟩, hb, J⟩ := R
    have R' : At w h b vc sg.start (Spec.Tier1.isRawPass md i) K i
        ⟨JPEG2000.Tier1.startSegment m data st i sg, bad, hi⟩
        (Spec.Tier1.startSegment md d i (MQEquiv.segment data sg.start sg.stop)) :=
      ⟨⟨_, H, startSegment_rel hm data st d' i sg R1, startSegment_shift md i _ S, hH,
        by rw [startSegment_coeffs]; exact I⟩,
        hb.trans (by unfold Spec.Tier1.startSegment; split <;> rfl),
        by rw [startSegment_coeffs]; exact J⟩
    have R2 := runPasses_inv hm hvc sg.passes i _ _ (by omega) hh R'
    have := runSegments_inv hm hvc data rest (i + sg.passes) _ _ _ _ (by omega) ht R2
    rw [← Nat.add_assoc]
    exact this

/-! ## The raster -/

private theorem flatMap_ext {α β : Type} {f g : α → List β} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_ext fun a' ha => h a' (List.mem_cons_of_mem _ ha)]

private theorem pushRow_spec (cell : Nat → JPEG2000.Tier1.WidePlain.Cell) :
    ∀ k i (out : Array JPEG2000.Tier1.WidePlain.Cell),
      (JPEG2000.Tier1.WideLimbs.pushRow cell k i out).toList =
        out.toList ++ (List.range k).map fun x => cell (i + x)
  | 0, _, _ => by simp [JPEG2000.Tier1.WideLimbs.pushRow]
  | k + 1, i, out => by
    rw [JPEG2000.Tier1.WideLimbs.pushRow, pushRow_spec cell k, List.range_succ_eq_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem pushRows_spec (cell : Nat → JPEG2000.Tier1.WidePlain.Cell) (w : Nat) :
    ∀ k i (out : Array JPEG2000.Tier1.WidePlain.Cell),
      (JPEG2000.Tier1.WideLimbs.pushRows cell w k i out).toList =
        out.toList ++ (List.range k).flatMap fun y => (List.range w).map fun x => cell (i + y * (w + 2) + x)
  | 0, _, _ => by simp [JPEG2000.Tier1.WideLimbs.pushRows]
  | k + 1, i, out => by
    rw [JPEG2000.Tier1.WideLimbs.pushRows, pushRows_spec cell w k, pushRow_spec, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, Nat.zero_mul, Nat.add_zero, List.append_assoc]
    congr 2
    apply flatMap_ext
    intro y _
    apply List.map_congr_left
    intro x _
    congr 1
    rw [Nat.succ_mul]; omega

private theorem range_grid (w : Nat) : ∀ h, List.range (w * h) =
    (List.range h).flatMap fun y => (List.range w).map fun x => y * w + x
  | 0 => by simp
  | h + 1 => by
    rw [Nat.mul_succ, List.range_add, range_grid w h, List.range_succ, List.flatMap_append]
    simp [Nat.mul_comm]

private theorem raster_eq (cs : Array Coeff) (hs : cs.size = w * h)
    (cell : Nat → JPEG2000.Tier1.WidePlain.Cell)
    (hc : ∀ x y, x < w → y < h → cell (bidx w x y) = cellOf ((gV w h b vc).coeffAt cs x y)) :
    JPEG2000.Tier1.WideLimbs.pushRows cell w h (w + 3) (Array.mkEmpty (w * h)) = cs.map cellOf := by
  apply Array.toList_inj.mp
  rw [pushRows_spec, Array.toList_map]
  have e : cs.toList = (List.range (w * h)).map fun i => cs.getD i {} := by
    apply List.ext_getElem
    · simp [hs]
    · intro i h1 h2
      simp only [Array.length_toList] at h1
      simp [Array.getD, h1]
  rw [e, range_grid]
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  show [] ++ _ = _
  rw [List.nil_append]
  apply flatMap_ext
  intro y hy
  apply List.map_congr_left
  intro x hx
  simp only [List.mem_range] at hx hy
  rw [show w + 3 + y * (w + 2) + x = bidx w x y by unfold bidx; rw [Nat.succ_mul]; omega,
    hc x y hx hy, coeffAt_nat _ _ _ _ hx hy]
  rfl

private theorem refTest {raw : Bool} {s : JPEG2000.Tier1.St} {d : DecState}
    (R : RelM w h b vc start raw s d) {x y : Nat} (hx : x < w) (hy : y < h) :
    (JPEG2000.Tier1.fget s.flags (bidx w x y) &&& JPEG2000.Tier1.REF != 0) =
      ((gV w h b vc).coeffAt d.coeffs x y).refined := by
  have : (JPEG2000.Tier1.fget s.flags (bidx w x y) &&& JPEG2000.Tier1.REF != 0) =
      !(JPEG2000.Tier1.fget s.flags (bidx w x y) &&& JPEG2000.Tier1.REF == 0) := rfl
  rw [this, and_eq_zero_iff _ _ (by decide)]
  obtain ⟨-, -, -, o4⟩ := bitV_own R hx hy
  simp only [bt] at o4
  simp [List.range, List.range.loop, JPEG2000.Tier1.REF, testBit_lit, bt, o4]

private theorem noneTest {raw : Bool} {s : JPEG2000.Tier1.St} {d : DecState}
    (R : RelM w h b vc start raw s d) {x y : Nat} (hx : x < w) (hy : y < h) :
    (JPEG2000.Tier1.fget s.flags (bidx w x y) &&&
        (JPEG2000.Tier1.SIG ||| JPEG2000.Tier1.VIS ||| JPEG2000.Tier1.REF) == 0) =
      (!((gV w h b vc).coeffAt d.coeffs x y).sig && !((gV w h b vc).coeffAt d.coeffs x y).visited &&
        !((gV w h b vc).coeffAt d.coeffs x y).refined) := by
  rw [and_eq_zero_iff _ _ (by decide)]
  obtain ⟨o1, -, o3, o4⟩ := bitV_own R hx hy
  simp only [bt] at o1 o3 o4
  simp [List.range, List.range.loop, JPEG2000.Tier1.SIG, JPEG2000.Tier1.VIS, JPEG2000.Tier1.REF,
    testBit_lit, bt, o1, o3, o4, Bool.and_assoc]

private theorem cell_eq {raw : Bool} {K n : Nat} {s : JPEG2000.Tier1.WideLimbs.State} {d : DecState}
    (R : At w h b vc start raw K n s d) {x y : Nat} (hx : x < w) (hy : y < h) :
    JPEG2000.Tier1.WideLimbs.cellAt s.st.flags (s.st.mags :: s.hi)
        (2 ^ (31 * (JPEG2000.Tier1.passPlane K (n - 1) / 31))) (JPEG2000.Tier1.passPlane K (n - 1))
        (JPEG2000.Tier1.passKind (n - 1) == 0) (bidx w x y) =
      cellOf ((gV w h b vc).coeffAt d.coeffs x y) := by
  obtain ⟨⟨d', H, R1, S, hH, I⟩, -, J⟩ := R
  have C := S.cell x y hx hy
  have P := J.2 x y hx hy
  have B := pre_base P
  have hm := R1.mag x y hx hy
  rw [Nat.mod_eq_of_lt (mag_lt (I.2 x y hx hy) (Nat.min_le_right _ _))] at hm
  have hM := C.mag
  rw [hH x y hx hy, ← hm, ← Nat.mul_add, Nat.add_comm] at hM
  have t0 := noneTest R1 hx hy
  have t1 := sigTest_relM R1 hx hy
  have t2 := visTest_relM R1 hx hy
  have t2' : (JPEG2000.Tier1.fget s.st.flags (bidx w x y) &&& JPEG2000.Tier1.VIS != 0) =
      !(JPEG2000.Tier1.fget s.st.flags (bidx w x y) &&& JPEG2000.Tier1.VIS == 0) := rfl
  have t3 := refTest R1 hx hy
  have t4 := negTest_relM R1 hx hy
  rw [t2] at t2'
  rw [← C.sig, ← C.visited, ← C.refined] at t0
  rw [← C.sig] at t1
  rw [← C.visited] at t2 t2'
  rw [← C.refined] at t3
  rw [← C.sig, ← C.sign] at t4
  have neg := C.neg
  unfold JPEG2000.Tier1.WideLimbs.cellAt
  simp only [t0, t1, t2, t2', t3, t4, limbsVal, ← hM]
  generalize (gV w h b vc).coeffAt d.coeffs x y = c at *
  obtain ⟨sig, sign, mag, vis, ref, lsb⟩ := c
  cases sig
  · obtain ⟨rfl, rfl⟩ := B.1 rfl
    obtain rfl := neg rfl
    cases vis <;> cases ref <;> rfl
  · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.not_not,
      cellOf, JPEG2000.Tier1.WidePlain.Cell.mk.injEq, true_and, and_true]
    have epp : JPEG2000.Tier1.passPlane K (n - 1) = Spec.Tier1.passPlane K (n - 1) := rfl
    by_cases n0 : n = 0
    · subst n0
      simp only [Pre, ↓reduceIte] at P
      obtain rfl : lsb = K - 1 := P.2 rfl
      simp [JPEG2000.Tier1.passKind, JPEG2000.Tier1.passPlane]
    · simp only [Pre, n0, ↓reduceIte, Post] at P
      rw [epp]
      rcases passKind_cases (n - 1) with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
        simp only [k2] at P <;> simp only [k1]
      · cases vis
        · exact (show lsb = _ from P.2.2 rfl rfl).symm
        · exact (show lsb = _ from P.2.1 rfl rfl).symm
      · exact (show lsb = _ from P.2 rfl).symm
      · exact (show lsb = _ from P.1.2 rfl).symm

/-- The limb decoder returns the Annex D raster (all six fields of every coefficient) and
bad-symbol count, for every style, plane count and segment partition within `3K − 2` passes. -/
theorem decode_equiv (hm : StyleRel m md) (data : ByteArray) (w h : Nat) (b : Band) (K : Nat)
    (segs : List JPEG2000.Tier1.Seg) (n : Nat) (hn : n = (segs.map (·.passes)).sum)
    (hK : n ≤ 3 * K - 2) (part : Homog md (segs.map (·.passes)) 0) :
    let z := Spec.Tier1.decodeSegments md (gV w h b md.vertCausal) K (segs.map (segOf data)) 0
      (DecState.init (gV w h b md.vertCausal) [])
    JPEG2000.Tier1.WideLimbs.decode m data w h b K segs n =
      (z.coeffs.map cellOf, z.badSegSymbols) := by
  intro z
  have hz : ∀ X Y : Int, (gV w h b md.vertCausal).coeffAt
      (DecState.init (gV w h b md.vertCausal) []).coeffs X Y = {} := fun X Y => coeffAt_replicate _ X Y
  have hsz : (DecState.init (gV w h b md.vertCausal) []).coeffs.size = w * h := by
    simp [DecState.init, gV]
  have pre0 : ∀ K i, (i = 0) → AllPV w h b md.vertCausal (Pre K i)
      (DecState.init (gV w h b md.vertCausal) []).coeffs := by
    rintro K i rfl
    refine ⟨hsz, fun x y _ _ => ?_⟩
    rw [hz]
    exact ⟨⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩, fun h => by cases h⟩
  have R0 : At w h b md.vertCausal 0 false K 0
      ⟨⟨MQ.Dec.init data 0 0 MQ.tier1Contexts, Array.replicate ((w + 2) * (h + 2)) 0,
        Array.replicate ((w + 2) * (h + 2)) 0⟩, 0, []⟩
      (DecState.init (gV w h b md.vertCausal) []) := by
    refine ⟨⟨_, fun _ _ => 0, init_relM data w h b md.vertCausal,
      ⟨rfl, rfl, rfl, rfl, hsz, hsz, fun x y _ _ => ?_⟩, fun x y _ _ => by simp [limbsVal],
      pre0 _ _ (by omega)⟩, rfl, pre0 _ _ rfl⟩
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, by simp, fun _ => rfl⟩
  obtain ⟨start, raw, R⟩ := runSegments_inv hm hm.vertCausal data segs 0 0 false _ _
    (by rw [Nat.zero_add, ← hn]; exact hK) part R0
  rw [Nat.zero_add, ← hn] at R
  exact Prod.ext (raster_eq (vc := md.vertCausal) z.coeffs R.inv.1 _ fun x y hx hy => cell_eq R hx hy) R.bad

end JPEG2000.Spec.Tier1Wide.Limbs
