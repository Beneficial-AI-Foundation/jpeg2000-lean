import Spec.RoiMaxShift
import Spec.WideQuant
import Spec.Resources.WideArithmetic

/-!
# Every wide coefficient of a parsed stream is below `2^47`, with or without a region of interest

Plan.md §§3–5, 7 (S3); T.800 E.1 (E-1 to E-6), H.1. Task 9.18, docs/adversarial.md (A7).

A block with ROI shift `s` has up to `Mb + s ≤ 292` bit-planes. After H.1 only `Mb` of them are
left, so the shift drops out of every bound:

* `decoded_cell`: what Tier-1 guarantees about a decoded cell: at most `Mb + s` bits, and zeros
  below its last decoded plane;
* `reversible_fits`, `irreversible_fits`: a dequantised coefficient is at most `2^Mb`, and at most
  `2^(G + Rb + F)` at `F` fractional bits;
* `parsed_coefficients`: every coefficient plane of an accepted header fits `2^47`;
* `parsed_pack`: so the 64-bit 9/7 kernel accepts the plane (its entry limit is `2^56`). The kernel
  checks the range again at each level; that these checks pass too is a calculation in
  docs/adversarial.md, not a theorem.
-/

namespace JPEG2000.Spec.WideQuantBound

open JPEG2000 JPEG2000.Tier2.Geometry
open JPEG2000.Tier1
open JPEG2000.Spec.Tier1 (Coeff DecState CodeBlock)
open JPEG2000.Spec.Quant (BandQuant bandQuant)
open JPEG2000.WideQuant (prepare magnitude)
open JPEG2000.Spec.Tier1Equiv JPEG2000.Spec.Tier1EquivM
open JPEG2000.Spec.Resources.WideArithmetic (Fits RasterFits)

/-! ## Tier-1 cells -/

private theorem pre_base {K n : Nat} {c : Coeff} (h : Pre K n c) : Base K c := by
  unfold Pre at h
  split at h
  · exact h.1
  · unfold Post at h
    split at h
    · exact h.1
    · exact h.1
    · exact h.1.1

private theorem state_base (cb : CodeBlock) (b : Band) (ho : cb.orient = orientOf b)
    (val : cb.validate = .ok ()) :
    ∀ c ∈ (Spec.Tier1.decodeState cb).coeffs, Base cb.codedPlanes c := by
  let g := gV cb.width cb.height b cb.mode.vertCausal
  have hg : cb.geom = g := by simp [CodeBlock.geom, g, gV, ho]
  have H0 : AllPV cb.width cb.height b cb.mode.vertCausal (Pre cb.codedPlanes 0)
      (DecState.init g []).coeffs := by
    refine ⟨by simp [DecState.init, g, gV], fun x y _ _ => ?_⟩
    change Pre _ 0 (g.coeffAt (Array.replicate (g.width * g.height) {}) x y)
    rw [coeffAt_replicate]
    exact ⟨⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩, fun h => by cases h⟩
  have hn : cb.numPasses ≤ 3 * cb.codedPlanes - 2 := by
    have := (validate_ok_facts cb () val).1
    omega
  have inv := decodeSegments_inv cb.mode cb.codedPlanes cb.segments 0 _ (by
    simpa only [Nat.zero_add, CodeBlock.numPasses] using hn) H0
  change AllPV _ _ _ _ (Pre _ (0 + cb.numPasses))
    (Spec.Tier1.decodeSegments cb.mode g _ _ 0 (DecState.init g [])).coeffs at inv
  rw [← hg] at inv
  change AllPV _ _ _ _ (Pre _ _) (Spec.Tier1.decodeState cb).coeffs at inv
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
  have harea : i < cb.width * cb.height := inv.1 ▸ hi
  have hw : 0 < cb.width := by cases hz : cb.width <;> simp_all
  have hx := Nat.mod_lt i hw
  have hy := (Nat.div_lt_iff_lt_mul hw).mpr (Nat.mul_comm cb.width cb.height ▸ harea)
  have hit := inv.2 (i % cb.width) (i / cb.width) hx hy
  rw [coeffAt_nat _ _ _ _ hx hy] at hit
  simpa only [Spec.Tier1.Geom.idx, gV, Nat.mul_comm (i / cb.width), Nat.div_add_mod, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi, Option.getD_some] using pre_base hit

private theorem segment_cells (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band)
    (style : UInt8) (planes zbp : Nat) (strict : Bool) (cs : Array WidePlain.Cell)
    (ok : WideSegments.decodeCodeBlockSegs data segs w h b style planes zbp strict = .ok cs) :
    ∀ c ∈ cs, c.mag < 2 ^ (planes - zbp) ∧ 2 ^ c.lsbPlane ∣ c.mag := by
  rw [Tier1Wide.Segments.decodeRanges_equiv] at ok
  unfold Tier1Wide.Segments.decodeRanges at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · split at ok <;> contradiction
  simp only [Spec.Tier1.decodeCodeBlockStrict, Spec.Tier1.decodeCodeBlock, specBlockM_clamp] at ok
  let cb := specBlockM data (clampSegs segs (planes - zbp)) w h b style planes zbp
  change (if strict then Spec.Tier1.decodeCodeBlockStrictExact cb else
    Spec.Tier1.decodeCodeBlockExact cb).map _ = .ok cs at ok
  have ⟨val, hout⟩ : cb.validate = .ok () ∧ cs = (Spec.Tier1.decodeState cb).coeffs.map
      Tier1Wide.cellOf := by
    cases hv : cb.validate with
    | error e => cases strict <;> simp [Spec.Tier1.decodeCodeBlockStrictExact,
                   Spec.Tier1.decodeCodeBlockExact, hv, bind, Except.bind, Except.map] at ok
    | ok u =>
      refine ⟨rfl, ?_⟩
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, Spec.Tier1.decodeCodeBlockExact,
        Spec.Tier1.decodeCodeBlockStrictExact, hv, bind, Except.bind, pure, Except.pure] at ok
      · exact (Except.ok.inj ok).symm
      · split at ok <;> first | contradiction | exact (Except.ok.inj ok).symm
  subst cs
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Array.mem_map.mp hc
  have base := state_base cb b rfl val a ha
  change a.mag < _ ∧ 2 ^ a.lsbPlane ∣ a.mag
  cases hs : a.sig
  · rw [(base.1 hs).1]; exact ⟨Nat.two_pow_pos _, Nat.dvd_zero _⟩
  · exact ⟨(base.2 hs).1, Nat.dvd_of_mod_eq_zero (base.2 hs).2⟩

/-- A cell that Tier-1 decoded for a packet block has at most `Mb + s` magnitude bits, and only
zeros below its last decoded plane. -/
theorem decoded_cell {data : ByteArray} {p : Header.CompParams} {r : Nat} {b : Band}
    {cb : Tier2.Packet.CodeBlock} {cs : Array WidePlain.Cell}
    (ok : WideAssembly.decodeBlock data p r b cb = .ok cs) :
    ∀ c ∈ cs, c.mag < 2 ^ (Tier2.Packet.bandMb p r b + p.roiShift) ∧ 2 ^ c.lsbPlane ∣ c.mag := by
  unfold WideAssembly.decodeBlock at ok
  dsimp only at ok
  split at ok <;> try contradiction
  intro c hc
  obtain ⟨hm, hd⟩ := segment_cells _ _ _ _ _ _ _ _ _ _ ok c hc
  exact ⟨Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)), hd⟩

/-! ## Dequantised cells -/

private def coeffOf (c : WidePlain.Cell) : Coeff :=
  { sig := c.sig, sign := c.sign, mag := c.mag, lsbPlane := c.lsbPlane }

private theorem unshift_eq (Mb s : Nat) (c : WidePlain.Cell) :
    JPEG2000.WideQuant.unshift Mb s c =
      ((Quant.roiUnshift Mb s (coeffOf c)).mag, (Quant.roiUnshift Mb s (coeffOf c)).lsbPlane) := by
  unfold JPEG2000.WideQuant.unshift Quant.roiUnshift coeffOf
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> rfl

/-- `prepare` is bounded by any bound on the reconstruction of nonzero unshifted magnitudes. -/
private theorem prepare_le {q : BandQuant} {F B : Nat} {c : WidePlain.Cell}
    (hm : c.mag < 2 ^ (q.Mb + q.roiShift)) (hd : 2 ^ c.lsbPlane ∣ c.mag)
    (h : ∀ m l, m < 2 ^ q.Mb → m ≠ 0 → 2 * m + 2 ^ l < 2 ^ (q.Mb + 1) →
      (magnitude q F m l).natAbs ≤ B) : (prepare q F c).natAbs ≤ B := by
  have h1 := RoiMaxShift.roiUnshift_mag_lt q.Mb q.roiShift (coeffOf c) hm
  have h2 := RoiMaxShift.roiUnshift_dvd q.Mb q.roiShift (coeffOf c) hd
  unfold prepare
  dsimp only
  rw [unshift_eq]
  generalize Quant.roiUnshift q.Mb q.roiShift (coeffOf c) = u at h1 h2
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · rename_i h0
      have := h u.mag u.lsbPlane h1 h0 (RoiMaxShift.midpoint_lt h1 h2 h0)
      split <;> simpa only [Int.natAbs_neg] using this

/-- A reversible coefficient is at most `2^Mb` in magnitude, for every ROI shift. -/
theorem reversible_fits {q : BandQuant} {F : Nat} {c : WidePlain.Cell} (hr : q.reversible = true)
    (hm : c.mag < 2 ^ (q.Mb + q.roiShift)) (hd : 2 ^ c.lsbPlane ∣ c.mag) :
    Fits q.Mb (prepare q F c) := by
  refine prepare_le hm hd fun m l _ _ h => ?_
  rw [Nat.pow_succ] at h
  simp only [magnitude, hr, ↓reduceIte, Int.natAbs_natCast]
  omega

/-- An irreversible coefficient with `F` fractional bits is at most `2^(G + Rb + F)` in magnitude,
for every ROI shift: the step size `Δb` cancels the exponent in `Mb`. -/
theorem irreversible_fits {q : BandQuant} {F : Nat} {c : WidePlain.Cell}
    (hr : q.reversible = false) (hmu : q.mantissa < 2048)
    (hm : c.mag < 2 ^ (q.Mb + q.roiShift)) (hd : 2 ^ c.lsbPlane ∣ c.mag) :
    Fits (q.guard + q.range + F) (prepare q F c) := by
  refine prepare_le hm hd fun m l hlt h0 h => ?_
  have hMb : q.Mb + 1 = q.guard + q.exponent := by
    have : q.Mb = q.guard + q.exponent - 1 := rfl
    have : q.Mb ≠ 0 := fun e => by rw [e] at hlt; omega
    omega
  have hD : 0 < 2 ^ (q.exponent + 12) := Nat.two_pow_pos _
  have hn : (2 * m + 2 ^ l) * ((2048 + q.mantissa) * 2 ^ (q.range + F)) ≤
      2 ^ (q.guard + q.range + F) * 2 ^ (q.exponent + 12) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt h)
      (Nat.mul_le_mul_right _ (by omega : 2048 + q.mantissa ≤ 2 ^ 12))) (Nat.le_of_eq ?_)
    rw [hMb, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have e : magnitude q F m l = (((2 * m + 2 ^ l) * ((2048 + q.mantissa) * 2 ^ (q.range + F)) +
      2 ^ (q.exponent + 12) / 2) / 2 ^ (q.exponent + 12) : Nat) := by
    simp [magnitude, hr]
  rw [e, Int.natAbs_natCast]
  generalize (2 * m + 2 ^ l) * ((2048 + q.mantissa) * 2 ^ (q.range + F)) = N at hn
  generalize 2 ^ (q.exponent + 12) = D at hn hD
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hD, Nat.succ_mul]
  omega

/-- The modulus `2^Mb` of H-1, the one operand of `WideQuant.unshift` that
`Resources.WideArithmetic.QuantOperands` does not list, is within the same limit. -/
theorem modulus_le {q : BandQuant} {M P R F E U S : Nat} (hg : q.guard ≤ 7) (he : q.exponent ≤ E) :
    2 ^ q.Mb ≤ Resources.WideArithmetic.quantLimit M P R F E U S := by
  have h : 2 ^ q.Mb ≤ 2 ^ (E + 12) := Nat.pow_le_pow_right (by decide) (by
    change q.guard + q.exponent - 1 ≤ E + 12; omega)
  exact Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

/-! ## Parsed streams -/

/-- **The ROI shift cannot enlarge a coefficient plane.** For every accepted header, a wide plane
that `tileComp` assembles, from any packets and at any reduction, stays within `2^47`: seven
guard bits, and `Rb + F ≤ 40`. Before task 9.18 a shift of 255 allowed values near `2^255`. -/
theorem parsed_coefficients {L : Limits} {data : ByteArray} {h : Header.Header} {t : Nat}
    {g : Progression.Layout} {coding : Header.Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g, coding)) (i : Fin g.numComps)
    {tc : TileCompGeom} (htc : tc.params = (g.comp i).params) {src : ByteArray} {red : Nat}
    {ps : Array (Array Tier2.Packet.PrecinctOut)} {out : JPEG2000.WideQuant.Plane}
    (ok : WideAssembly.tileComp L src tc (h.siz.components.getD i default).depth.toNat
      (Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) i) red ps = .ok out) :
    RasterFits 47 out.samples.toArray := by
  refine Resources.WideArithmetic.tile_coefficients (fun r b cb cs dec c hc => ?_) ok
  obtain ⟨hm, hd⟩ := decoded_cell dec c hc
  rw [htc] at hm ⊢
  have pars := (WideHeaderBounds.parsed_component_bounds parsed layout i 0).1
  have mu := (HeaderWF.headerWF L data h parsed t g coding layout).1 i
  generalize hdep : (h.siz.components.getD i default).depth.toNat = d
  have dep : d ≤ 38 := by
    rw [← hdep, Array.getD_eq_getD_getElem?]
    cases e : h.siz.components[i.val]? with
    | none => decide
    | some z => exact (NativePlacement.parsed_depth parsed _ (Array.mem_of_getElem? e)).2
  have fr : Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) i ≤ 26 - d := by
    unfold Assemble.fracBitsOf DWT97.fracBits
    dsimp only
    split
    · rename_i hi
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with e | e | e <;> rw [e] at hdep <;> omega
    · omega
  generalize Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) i = F at fr
  have step : ((g.comp i).params.steps.getD (Quant.bandIndex r b) default).exponent.toNat ≤ 31 ∧
      ((g.comp i).params.steps.getD (Quant.bandIndex r b) default).mantissa.toNat < 2048 := by
    rw [Array.getD_eq_getD_getElem?]
    cases e : (g.comp i).params.steps[Quant.bandIndex r b]? with
    | none => decide
    | some st => exact ⟨pars.exponents _ (Array.mem_of_getElem? e), mu _ (Array.mem_of_getElem? e)⟩
  let q := bandQuant (g.comp i).params d r b
  have hguard : q.guard ≤ 7 := pars.guard
  have hrange : q.range ≤ d + 2 := by
    change d + Quant.log2Gain b ≤ d + 2
    cases b <;> simp [Quant.log2Gain]
  have hexp : q.exponent ≤ 31 := step.1
  have widen {a : Nat} {x : Int} (hx : Fits a x) (ha : a ≤ 47) : Fits 47 x :=
    Nat.le_trans hx (Nat.pow_le_pow_right (by decide) ha)
  change Fits 47 (prepare q F c)
  cases hr : q.reversible
  · exact widen (irreversible_fits hr step.2 hm hd) (by omega)
  · refine widen (reversible_fits hr hm hd) ?_
    change q.guard + q.exponent - 1 ≤ 47
    omega

/-- The 64-bit 9/7 kernel accepts every coefficient plane of an accepted header, so
`WideDWT97.synthesizeFast` never falls back to big integers at its entry check. -/
theorem parsed_pack {L : Limits} {data : ByteArray} {h : Header.Header} {t : Nat}
    {g : Progression.Layout} {coding : Header.Coding} (parsed : Header.parse L data = .ok h)
    (layout : Progression.Layout.ofHeader h t = .ok (g, coding)) (i : Fin g.numComps)
    {tc : TileCompGeom} (htc : tc.params = (g.comp i).params) {src : ByteArray} {red : Nat}
    {ps : Array (Array Tier2.Packet.PrecinctOut)} {out : JPEG2000.WideQuant.Plane}
    (ok : WideAssembly.tileComp L src tc (h.siz.components.getD i default).depth.toNat
      (Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) i) red ps = .ok out) :
    WideLift.pack (-72057594037927936) 72057594037927936 out.samples.toArray =
      some (out.samples.toArray.map WideLift.encode) := by
  have fits := parsed_coefficients parsed layout i htc ok
  unfold WideLift.pack
  refine ite_eq_left (Array.all_eq_true_iff_forall_mem.mpr fun x hx => ?_)
  have := fits x hx
  unfold Fits at this
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

end JPEG2000.Spec.WideQuantBound
