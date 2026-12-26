import JPEG2000.Tier1.WideSegmentsRef
import Spec.Tier1Wide.Limbs

/-!
# Wide segmented code-block decoding (Plan.md §§3, 4, 5.1, 6, 7; T.800 D.3–D.7)

`JPEG2000.Tier1.WideSegmentsRef` holds the reference decoder, which stores a boxed cell per
coefficient and reads eight of them for every context. Compiled code runs the limb decoder
(`JPEG2000.Tier1.WideLimbs`) instead: the compact pass kernels, with magnitudes in limbs of 31
planes (task 9.9). `decodeCodeBlockSegs_eq_limbs` proves the two equal for every argument, by
way of the Annex D simulations of both; hence the import from `Spec`.
-/

namespace JPEG2000.Tier1.WideSegments

open JPEG2000.Tier2.Geometry (Band)

/-- `decodeCodeBlockSegs` on the compact pass kernels: the same checks in the same order, then
the limb decoder. A style that decodes as plain runs as the plain style. -/
def decodeCodeBlockSegsLimbs (data : ByteArray) (segments : Array Seg) (w h : Nat) (b : Band)
    (style : UInt8) (Mb zbp : Nat) (strict : Bool := false) : Except Error (Array WidePlain.Cell) := do
  let m := if (Style.ofByte style).decodesAsPlain then {} else Style.ofByte style
  if badRange data segments then
    throw (.malformed tier1Loc "code-block data range outside the buffer")
  WidePlain.validateSize w h
  let K := Mb - zbp
  let kept := clampSegs segments K
  validatePasses m kept K
  let (cells, bad) := WideLimbs.decode m data w h b K kept.toList (segsPasses kept)
  if strict && bad != 0 then
    throw (.malformed tier1Loc "bad segmentation symbol")
  return cells

/-- What the pass checks establish about the retained segments. -/
private theorem validatePasses_cases (m : Style) (kept : Array Seg) (K : Nat) :
    (∃ e, validatePasses m kept K = .error e) ∨
    (validatePasses m kept K = .ok () ∧ segsPasses kept ≤ 3 * K - 2 ∧
      kept.toList.map (·.passes) = segmentPasses m (segsPasses kept) 0) := by
  unfold validatePasses
  by_cases c1 : 0 < segsPasses kept ∧ K > WidePlain.maxCodedPlanes
  · exact .inl ⟨_, by simp only [eq_true c1, ↓reduceIte]; rfl⟩
  by_cases c2 : 0 < segsPasses kept ∧ segsPasses kept > 3 * K - 2
  · exact .inl ⟨_, by simp only [eq_false c1, eq_true c2, ↓reduceIte]; rfl⟩
  by_cases c3 : (kept.toList.map (·.passes) != segmentPasses m (segsPasses kept) 0) = true
  · exact .inl ⟨_, by simp only [c1, c2, c3, ↓reduceIte]; rfl⟩
  · exact .inr ⟨by simp only [c1, c2, c3, ↓reduceIte]; rfl, by omega, by simpa using c3⟩

open JPEG2000.Spec in
/-- The limb decoder on a checked partition, in terms of Annex D. -/
private theorem limbs_spec {m : Style} {md : Spec.Tier1.Mode} (hm : Tier1EquivM.StyleRel m md)
    (data : ByteArray) (w h : Nat) (b : Band) (K : Nat) (kept : Array Seg)
    (hn : segsPasses kept ≤ 3 * K - 2)
    (hp : kept.toList.map (·.passes) = segmentPasses m (segsPasses kept) 0) :
    let z := Spec.Tier1.decodeSegments md (Tier1EquivM.gV w h b md.vertCausal) K
      (kept.toList.map (Tier1EquivM.segOf data)) 0
      (Spec.Tier1.DecState.init (Tier1EquivM.gV w h b md.vertCausal) [])
    WideLimbs.decode m data w h b K kept.toList (segsPasses kept) =
        (z.coeffs.map Tier1Wide.cellOf, z.badSegSymbols) ∧
      Tier1EquivM.Homog md (kept.toList.map (·.passes)) 0 := by
  have part : Tier1EquivM.Homog md (kept.toList.map (·.passes)) 0 := by
    rw [hp, Tier1EquivM.segmentPasses_eq hm]
    exact Tier1EquivM.segmentPasses_homog ..
  exact ⟨Tier1Wide.Limbs.decode_equiv hm data w h b K _ _ (Tier1EquivM.segsPasses_eq kept) hn part, part⟩

open JPEG2000.Spec in
/-- The compiler runs the limb decoder: equal for every buffer, partition, geometry, style,
plane count and D.5 policy, errors included. -/
@[csimp] theorem decodeCodeBlockSegs_eq_limbs : @decodeCodeBlockSegs = @decodeCodeBlockSegsLimbs := by
  funext data segments w h b style Mb zbp strict
  unfold decodeCodeBlockSegs decodeCodeBlockSegsLimbs
  by_cases plain : (Style.ofByte style).decodesAsPlain = true
  · simp only [plain, ↓reduceIte, WidePlain.decodeCodeBlockSegs]
    split
    · rfl
    cases WidePlain.validateSize w h with
    | error e => rfl
    | ok u =>
      simp only [bind, Except.bind]
      generalize hk : clampSegs segments (Mb - zbp) = kept
      have checks : ∀ r : Except Error (Array WidePlain.Cell),
          (validatePasses {} kept (Mb - zbp) >>= fun _ => r) =
            (if 0 < segsPasses kept ∧ Mb - zbp > WidePlain.maxCodedPlanes then
              throw (.malformed tier1Loc "coded bit-plane count exceeds the E-2 and RGN header fields")
            else if 0 < segsPasses kept ∧ segsPasses kept > 3 * (Mb - zbp) - 2 then
              throw (.malformed tier1Loc "more coding passes than 3K - 2 for K coded bit-planes")
            else if kept.toList.map (·.passes) != segmentPasses {} (segsPasses kept) 0 then
              throw (.malformed tier1Loc "codeword segments do not match the code-block style")
            else r) := by
        intro r
        unfold validatePasses
        by_cases c1 : 0 < segsPasses kept ∧ Mb - zbp > WidePlain.maxCodedPlanes
        · simp only [eq_true c1, ↓reduceIte]; rfl
        by_cases c2 : 0 < segsPasses kept ∧ segsPasses kept > 3 * (Mb - zbp) - 2
        · simp only [eq_false c1, eq_true c2, ↓reduceIte]; rfl
        by_cases c3 : (kept.toList.map (·.passes) != segmentPasses {} (segsPasses kept) 0) = true
        · simp only [eq_false c1, eq_false c2, c3, ↓reduceIte]; rfl
        · simp only [eq_false c1, eq_false c2, c3, ↓reduceIte]; rfl
      have key : ∀ r r' : Except Error (Array WidePlain.Cell),
          (segsPasses kept ≤ 3 * (Mb - zbp) - 2 →
            kept.toList.map (·.passes) = segmentPasses {} (segsPasses kept) 0 → r = r') →
          (validatePasses {} kept (Mb - zbp) >>= fun _ => r) =
            (validatePasses {} kept (Mb - zbp) >>= fun _ => r') := by
        intro r r' h
        rcases validatePasses_cases {} kept (Mb - zbp) with ⟨e, he⟩ | ⟨ho, hn, hp⟩
        · rw [he]; rfl
        · rw [h hn hp]
      refine Eq.trans ?_ ((checks _).symm.trans (key (.ok (WidePlain.runSegments data w h b (Mb - zbp)
        kept.toList 0 ⟨MQ.Dec.init data 0 0 MQ.tier1Contexts, Array.replicate (w * h) {}⟩)) _ ?_))
      · by_cases c1 : 0 < segsPasses kept ∧ Mb - zbp > WidePlain.maxCodedPlanes
        · simp only [eq_true c1, ↓reduceIte]; rfl
        by_cases c2 : 0 < segsPasses kept ∧ segsPasses kept > 3 * (Mb - zbp) - 2
        · simp only [eq_false c1, eq_true c2, ↓reduceIte]; rfl
        by_cases c3 : (kept.toList.map (·.passes) != segmentPasses {} (segsPasses kept) 0) = true
        · simp only [eq_false c1, eq_false c2, c3, ↓reduceIte]; rfl
        · simp only [eq_false c1, eq_false c2, c3, ↓reduceIte]; rfl
      · intro hn hp
        have hm : Tier1EquivM.StyleRel ({} : Style) Spec.Tier1.Mode.plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨e, -⟩ := limbs_spec hm data w h b (Mb - zbp) kept hn hp
        have r := Tier1Wide.segments_sim data w h b (Mb - zbp) kept.toList 0
          ⟨MQ.Dec.init data 0 0 MQ.tier1Contexts, Array.replicate (w * h) {}⟩
          (Spec.Tier1.DecState.init (Tier1Equiv.sgeom w h b) []) Tier1EquivM.tier1Contexts_rel
          (by simp [Spec.Tier1.DecState.init, Tier1Equiv.sgeom, Tier1Wide.cellOf])
        have bad := Tier1EquivM.decodeSegments_bad_noSeg (Tier1Equiv.sgeom w h b) Spec.Tier1.Mode.plain rfl
          (Mb - zbp) (kept.toList.map (Tier1EquivM.segOf data)) 0
          (Spec.Tier1.DecState.init (Tier1Equiv.sgeom w h b) [])
        have g : Tier1EquivM.gV w h b Spec.Tier1.Mode.plain.vertCausal = Tier1Equiv.sgeom w h b := rfl
        rw [g] at e
        rw [e, r]
        simp only [bad]
        cases strict <;> rfl
  · simp only [plain, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    cases WidePlain.validateSize w h with
    | error e => rfl
    | ok u =>
      simp only [bind, Except.bind]
      generalize clampSegs segments (Mb - zbp) = kept
      rcases validatePasses_cases (Style.ofByte style) kept (Mb - zbp) with ⟨e, he⟩ | ⟨ho, hn, hp⟩
      · rw [he]
      · rw [ho]
        have hm := Tier1EquivM.styleRel_ofByte style
        obtain ⟨e, part⟩ := limbs_spec hm data w h b (Mb - zbp) kept hn hp
        obtain ⟨c, bd⟩ := Tier1Wide.Segments.segments_sim hm data w h b (Mb - zbp) kept.toList 0
          ⟨⟨MQ.Dec.init data 0 0 MQ.tier1Contexts, Array.replicate (w * h) {}⟩, 0⟩
          (Spec.Tier1.DecState.init (Tier1EquivM.gV w h b (Spec.Tier1.Mode.ofStyle style.toNat).vertCausal) [])
          part Tier1EquivM.tier1Contexts_rel
          (by simp [Spec.Tier1.DecState.init, Tier1EquivM.gV, Tier1Wide.cellOf]) rfl
        dsimp only
        rw [e, bd, c]

end JPEG2000.Tier1.WideSegments
