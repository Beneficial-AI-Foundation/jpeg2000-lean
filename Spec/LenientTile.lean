import Spec.LenientSteps

/-!
# Lenient decoding: damaged code-blocks and tile reconstruction
(Plan.md §4 theorem S5; T.800 D.3–D.7, E.1, F.3, G.2, G.3)
-/

namespace JPEG2000.Spec.Lenient

open JPEG2000.Lenient Bytes Marker Header TilePart Tier2.Geometry Tier2.Packet
open JPEG2000.Tier1 (Seg Style clampSegs truncSegs segsPasses)

/-! ## The static Tier-1 check -/

private theorem truncSegs_passes : ∀ (a b : List Seg) (n : Nat),
    a.map (·.passes) = b.map (·.passes) →
    (truncSegs a n).map (·.passes) = (truncSegs b n).map (·.passes)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: a, y :: b, n, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := truncSegs_passes a b (n - y.passes) h.2
    simp only [truncSegs, h.1]
    split
    · rfl
    · split
      · rfl
      · simp only [List.map_cons, h.1, ih]

private theorem clamp_passes {a b : Array Seg} (K : Nat)
    (h : a.toList.map (·.passes) = b.toList.map (·.passes)) :
    (clampSegs a K).toList.map (·.passes) = (clampSegs b K).toList.map (·.passes) := by
  unfold clampSegs
  rw [Tier1EquivM.segsPasses_eq a, Tier1EquivM.segsPasses_eq b, h]
  split
  · exact h
  · exact truncSegs_passes _ _ _ h

private theorem validate_passes {a b : Array Seg} (m : Style) (K : Nat)
    (h : a.toList.map (·.passes) = b.toList.map (·.passes)) :
    Tier1.WideSegments.validatePasses m a K = Tier1.WideSegments.validatePasses m b K := by
  unfold Tier1.WideSegments.validatePasses
  rw [Tier1EquivM.segsPasses_eq a, Tier1EquivM.segsPasses_eq b, h]

private theorem input_passes (data : ByteArray) (cb : CodeBlock) :
    (Assemble.tier1Input data cb).2.toList.map (·.passes) = cb.segments.toList.map (·.passes) := by
  unfold Assemble.tier1Input
  split
  · simp only [Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro sg _; unfold Function.comp Assemble.directSeg; split <;> rfl
  · have fold (xs : List Segment) (a : ByteArray × Array Seg) :
        ((xs.foldl (Equiv.concatStep data) a).2.toList.map (·.passes)) =
          a.2.toList.map (·.passes) ++ xs.map (·.passes) := by
      induction xs generalizing a with
      | nil => simp
      | cons sg xs ih => simp [ih, Equiv.concatStep]
    rw [← Array.foldl_toList]
    change ((cb.segments.toList.foldl (Equiv.concatStep data) (ByteArray.empty, #[])).2.toList.map _) = _
    simpa only [List.map_nil, List.nil_append] using fold cb.segments.toList (ByteArray.empty, #[])

private theorem input_ranges (data : ByteArray) (cb : CodeBlock) (h : Equiv.segsIn data cb = true) :
    Tier1.badRange (Assemble.tier1Input data cb).1 (Assemble.tier1Input data cb).2 = false := by
  obtain ⟨inside, _⟩ := Equiv.tier1Input_ok data cb h
  unfold Tier1.badRange
  rw [← Array.any_toList, List.any_eq_false]
  intro sg hsg
  have := inside sg hsg
  simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

/-- `blockError` is the outcome of Tier-1 decoding of a packet block: without an error the block
decodes, and with one it fails with exactly this error. -/
theorem blockError_spec (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    match blockError data p r b cb with
    | none => ∃ cells, JPEG2000.WideAssembly.decodeBlock data p r b cb = .ok cells
    | some e => JPEG2000.WideAssembly.decodeBlock data p r b cb = .error e := by
  unfold JPEG2000.WideAssembly.decodeBlock blockError
  by_cases hr : (cb.segments.all fun s => s.ranges.all fun rg =>
      decide (rg.offset + rg.length ≤ data.size)) = true
  · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have bad := input_ranges data cb hr
    have ps := input_passes data cb
    generalize Assemble.tier1Input data cb = x at bad ps
    obtain ⟨buf, segs⟩ := x
    dsimp only at bad ps ⊢
    rw [Tier1.WideSegments.decodeCodeBlockSegs_eq_limbs]
    unfold Tier1.WideSegments.decodeCodeBlockSegsLimbs
    simp only [bad, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    generalize (if (Style.ofByte p.cbStyle).decodesAsPlain = true then {} else Style.ofByte p.cbStyle) = m
    generalize bandMb p r b + p.roiShift - (if cb.included = true then cb.zeroBitPlanes else 0) = K
    have same : Tier1.WideSegments.validatePasses m (clampSegs segs K) K =
        Tier1.WideSegments.validatePasses m (clampSegs (cb.segments.map fun s =>
          ({ start := 0, stop := 0, passes := s.passes } : Seg)) K) K :=
      validate_passes m K (clamp_passes K (by simp [ps]))
    rw [same]
    cases Tier1.WidePlain.validateSize cb.geom.rect.width cb.geom.rect.height with
    | error e => rfl
    | ok u =>
      simp only [Bind.bind, Except.bind]
      generalize Tier1.WideSegments.validatePasses m _ K = v
      cases v with
      | error e => rfl
      | ok u => exact ⟨_, rfl⟩
  · simp only [hr, Bool.not_false, ↓reduceIte]
    rfl

private theorem runs_congr {m m' : Style} (h : ∀ i, JPEG2000.Tier1.passEndsSegment m i = JPEG2000.Tier1.passEndsSegment m' i) :
    ∀ n i cur, JPEG2000.Tier1.segmentRuns m n i cur = JPEG2000.Tier1.segmentRuns m' n i cur
  | 0, _, _ => rfl
  | n + 1, i, cur => by simp only [JPEG2000.Tier1.segmentRuns, h, runs_congr h n]

private theorem plain_passes {m : Style} (h : m.decodesAsPlain = true) (n i : Nat) :
    JPEG2000.Tier1.segmentPasses {} n i = JPEG2000.Tier1.segmentPasses m n i := by
  simp only [Style.decodesAsPlain, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact runs_congr (fun i => by simp [JPEG2000.Tier1.passEndsSegment, h]) n i 0

/-- A block that the compact Tier-1 decoder accepts has no error. -/
theorem blockError_of_compact {data : ByteArray} {p : CompParams} {r : Nat} {b : Band}
    {cb : CodeBlock} {o : Tier1.CodeBlockOut}
    (hr : (cb.segments.all fun s => s.ranges.all fun rg =>
      decide (rg.offset + rg.length ≤ data.size)) = true)
    (ok : Assemble.decodeBlock data p r b cb = .ok o) : blockError data p r b cb = none := by
  unfold Assemble.decodeBlock at ok
  unfold blockError
  simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ps := input_passes data cb
  generalize Assemble.tier1Input data cb = x at ps ok
  obtain ⟨buf, segs⟩ := x
  dsimp only at ps ok
  unfold Tier1.decodeCodeBlockSegs at ok
  split at ok
  · cases ok
  unfold Tier1.decodeCodeBlockSegsExact Tier1.decodeSegsCore at ok
  dsimp only at ok
  generalize bandMb p r b + p.roiShift - (if cb.included = true then cb.zeroBitPlanes else 0) = K at ok ⊢
  have ps' := clamp_passes K (a := segs) (b := cb.segments.map fun s =>
    ({ start := 0, stop := 0, passes := s.passes } : Seg)) (by simp [ps])
  rw [validate_passes _ K ps'.symm]
  generalize clampSegs segs K = kept at ok
  cases v : Tier1.validateSegs buf kept cb.geom.rect.width cb.geom.rect.height
      (Style.ofByte p.cbStyle) K with
  | error e => rw [v] at ok; cases ok
  | ok u =>
    unfold Tier1.validateSegs at v
    dsimp only at v
    by_cases c1 : cb.geom.rect.width > 1024 ∨ cb.geom.rect.height > 1024 ∨
        cb.geom.rect.width * cb.geom.rect.height > 4096
    · rw [ite_eq_left c1] at v; cases v
    rw [ite_eq_right c1] at v
    by_cases c2 : segsPasses kept > 0 ∧ segsPasses kept > 3 * K - 2
    · rw [ite_eq_left c2] at v; cases v
    rw [ite_eq_right c2] at v
    by_cases c3 : (kept.toList.map (·.passes) != JPEG2000.Tier1.segmentPasses (Style.ofByte p.cbStyle)
        (segsPasses kept) 0) = true
    · simp only [c3, ↓reduceIte] at v; cases v
    simp only [c3] at v
    have c4 : ¬ (segsPasses kept > 0 ∧ K > 31) := by
      intro c4
      by_cases c5 : (kept.any fun sg => decide (sg.start > sg.stop) || decide (sg.stop > buf.size)) = true
      · simp only [c5, ↓reduceIte] at v; cases v
      · simp only [c4, c5, and_self, ↓reduceIte] at v; cases v
    have size : Tier1.WidePlain.validateSize cb.geom.rect.width cb.geom.rect.height = .ok () := by
      unfold Tier1.WidePlain.validateSize
      rw [ite_eq_right c1]
    have style : JPEG2000.Tier1.segmentPasses (if (Style.ofByte p.cbStyle).decodesAsPlain = true then {}
        else Style.ofByte p.cbStyle) (segsPasses kept) 0 =
        JPEG2000.Tier1.segmentPasses (Style.ofByte p.cbStyle) (segsPasses kept) 0 := by
      split
      · exact plain_passes (by assumption) _ _
      · rfl
    have d1 : ¬ (0 < segsPasses kept ∧ K > Tier1.WidePlain.maxCodedPlanes) := by
      unfold Tier1.WidePlain.maxCodedPlanes; omega
    have d2 : ¬ (0 < segsPasses kept ∧ segsPasses kept > 3 * K - 2) := c2
    have passes : Tier1.WideSegments.validatePasses (if (Style.ofByte p.cbStyle).decodesAsPlain = true
        then {} else Style.ofByte p.cbStyle) kept K = .ok () := by
      unfold Tier1.WideSegments.validatePasses
      dsimp only
      rw [style, ite_eq_right d1, ite_eq_right d2]
      simp only [c3]
      rfl
    rw [size, passes]
    rfl

/-- Tier-1 errors are never limit errors. -/
theorem blockError_soft {data : ByteArray} {p : CompParams} {r : Nat} {b : Band} {cb : CodeBlock}
    {e : Error} (h : blockError data p r b cb = some e) : e.isLimit = false := by
  unfold blockError at h
  split at h
  · cases h; rfl
  · dsimp only at h
    split at h
    · cases h
    · rename_i e' v
      cases h
      unfold Tier1.WidePlain.validateSize Tier1.WideSegments.validatePasses at v
      dsimp only at v
      repeat' split at v
      all_goals cases v
      all_goals rfl

/-! ## Limit errors of the reconstruction do not depend on the packets -/

/-- `x` does not fail with a limit error. -/
def Soft {α : Type} (x : Except Error α) : Prop := ∀ e, x = .error e → e.isLimit = false

private theorem soft_ok {α : Type} (a : α) : Soft (.ok a) := fun _ h => by cases h

private theorem soft_bind {α β : Type} {x : Except Error α} {f : α → Except Error β}
    (hx : Soft x) (hf : ∀ a, x = .ok a → Soft (f a)) : Soft (x >>= f) := by
  cases x with
  | error e => intro e' h; cases h; exact hx e rfl
  | ok a => exact hf a rfl

private theorem check_ok {L : Limits} {loc : Location} {k : LimitKind} {v : Nat}
    (h : v ≤ L.bound k) : L.check loc k v = .ok () := (Limits.check_eq_ok_iff ..).2 h

private theorem bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem visit_eq {α β : Type} (L : Limits) (nl : Nat) (ps : Array (Array PrecinctOut))
    (init : α) (dec : Nat → Band → CodeBlock → Except Error β)
    (place : α → Nat → Band → CodeBlock → β → Except Error α) :
    JPEG2000.WideAssembly.visitDecoded L nl ps init dec place =
      (JPEG2000.WideAssembly.records nl ps).foldlM
        (fun a x => dec x.1 x.2.1 x.2.2 >>= place a x.1 x.2.1 x.2.2) init := by
  rw [JPEG2000.WideAssembly.visitDecoded_eq_slide, JPEG2000.WideAssembly.visitSlide,
    Parallel.foldSlide_eq]

/-- A traversal that succeeds has decoded every record. -/
private theorem visit_decoded {α β : Type} {L : Limits} {nl : Nat} {ps : Array (Array PrecinctOut)}
    {init a : α} {dec : Nat → Band → CodeBlock → Except Error β}
    {place : α → Nat → Band → CodeBlock → β → Except Error α}
    (ok : JPEG2000.WideAssembly.visitDecoded L nl ps init dec place = .ok a) :
    ∀ x ∈ JPEG2000.WideAssembly.records nl ps, ∃ o, dec x.1 x.2.1 x.2.2 = .ok o := by
  rw [visit_eq] at ok
  generalize JPEG2000.WideAssembly.records nl ps = xs at ok
  induction xs generalizing init with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨a', h1, h2⟩ := bind_ok ok
    obtain ⟨o, h3, _⟩ := bind_ok h1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o, h3⟩
    · exact ih h2 x hx

/-- Soft steps that keep `I` make a soft traversal whose result has `I`. -/
private theorem visit_soft {α β : Type} (I : α → Prop) {L : Limits} {nl : Nat}
    {ps : Array (Array PrecinctOut)} {init : α} {dec : Nat → Band → CodeBlock → Except Error β}
    {place : α → Nat → Band → CodeBlock → β → Except Error α} (h0 : I init)
    (hd : ∀ r b cb, Soft (dec r b cb))
    (hp : ∀ a r b cb o, I a → Soft (place a r b cb o) ∧ ∀ a', place a r b cb o = .ok a' → I a') :
    Soft (JPEG2000.WideAssembly.visitDecoded L nl ps init dec place) ∧
      ∀ a, JPEG2000.WideAssembly.visitDecoded L nl ps init dec place = .ok a → I a := by
  rw [visit_eq]
  generalize JPEG2000.WideAssembly.records nl ps = xs
  induction xs generalizing init with
  | nil => exact ⟨soft_ok _, fun a h => by cases h; exact h0⟩
  | cons y ys ih =>
    rw [List.foldlM_cons]
    constructor
    · refine soft_bind (soft_bind (show Soft _ from hd _ _ _) fun o _ => (hp _ _ _ _ o h0).1) fun a ha => ?_
      obtain ⟨o, _, h2⟩ := bind_ok ha
      exact (ih ((hp _ _ _ _ o h0).2 a h2)).1
    · intro a ha
      obtain ⟨a', h1, h3⟩ := bind_ok ha
      obtain ⟨o, _, h2⟩ := bind_ok h1
      exact (ih ((hp _ _ _ _ o h0).2 a' h2)).2 a h3

/-- The limits that one component must satisfy. They depend on the header only. -/
structure Admitted (L : Limits) (tc : TileCompGeom) (reduce : Nat) : Prop where
  /-- The tile-component has the resolution. -/
  reduced : reduce ≤ tc.params.levels
  /-- Decomposition levels. -/
  levels : tc.params.levels ≤ L.maxDecompLevels
  /-- Samples at the reduced resolution. -/
  work : rectArea (Assemble.reduceRect tc.rect reduce) ≤ L.maxWorkSamples

private theorem dequant_soft {L : Limits} {dst : JPEG2000.WideQuant.Plane} {p : CompParams}
    {depth reduce r : Nat} {b : Band} {cb : Rect} {F : Nat} {cells : Array Tier1.WidePlain.Cell}
    (hw : rectArea dst.rect ≤ L.maxWorkSamples) (hl : p.levels ≤ L.maxDecompLevels) :
    Soft (JPEG2000.WideQuant.dequantBlock L dst p depth reduce r b cb F cells) ∧
      ∀ q, JPEG2000.WideQuant.dequantBlock L dst p depth reduce r b cb F cells = .ok q →
        q.rect = dst.rect := by
  unfold JPEG2000.WideQuant.dequantBlock
  rw [check_ok (k := .workSamples) hw, check_ok (k := .decompLevels) hl]
  simp only [Bind.bind, Except.bind]
  constructor
  · intro e h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)
      | (cases h; rename_i hq; cases hq; done)
      | (cases h; rename_i hq; cases hq; rfl)
  · intro q h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)
      | (cases h; rename_i hq; cases hq; done)
      | (cases h; rename_i hq; cases hq; rfl)

private theorem wide_soft {L : Limits} {data : ByteArray} {tc : TileCompGeom} {depth F reduce : Nat}
    {ps : Array (Array PrecinctOut)} (adm : Admitted L tc reduce) :
    Soft (JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps) ∧
      ∀ q, JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps = .ok q →
        q.rect = Assemble.reduceRect tc.rect reduce := by
  have hr : ¬ reduce > tc.params.levels := by have := adm.reduced; omega
  have go := fun (h0 : ¬ ((Assemble.reduceRect tc.rect reduce).x1 < (Assemble.reduceRect tc.rect reduce).x0 ∨
      (Assemble.reduceRect tc.rect reduce).y1 < (Assemble.reduceRect tc.rect reduce).y0)) =>
    visit_soft (L := L) (nl := tc.params.levels - reduce) (ps := ps)
      (init := (⟨Assemble.reduceRect tc.rect reduce,
        Vector.replicate (rectArea (Assemble.reduceRect tc.rect reduce)) 0⟩ : JPEG2000.WideQuant.Plane))
      (I := fun q => q.rect = Assemble.reduceRect tc.rect reduce)
      (dec := JPEG2000.WideAssembly.decodeBlock data tc.params)
      (place := fun dst r b cb cells =>
        JPEG2000.WideQuant.dequantBlock L dst tc.params depth reduce r b cb.geom.rect F cells) rfl
      (fun r b cb e h => by
        have := blockError_spec data tc.params r b cb
        cases he : blockError data tc.params r b cb with
        | none => rw [he] at this; obtain ⟨_, this⟩ := this; rw [this] at h; cases h
        | some e' => rw [he] at this; rw [this] at h; cases h; exact blockError_soft he)
      (fun a r b cb o ha => by
        obtain ⟨h1, h2⟩ := dequant_soft (L := L) (dst := a) (p := tc.params) (depth := depth)
          (reduce := reduce) (r := r) (b := b) (cb := cb.geom.rect) (F := F) (cells := o)
          (by rw [ha]; exact adm.work) adm.levels
        exact ⟨h1, fun a' h => (h2 a' h).trans ha⟩)
  unfold JPEG2000.WideAssembly.tileComp JPEG2000.WideQuant.zeroChecked
  dsimp only
  rw [ite_eq_right hr, check_ok (k := .decompLevels) adm.levels, check_ok (k := .workSamples) adm.work,
    check_ok (k := .workSamples) adm.work]
  by_cases h0 : ((Assemble.reduceRect tc.rect reduce).x1 < (Assemble.reduceRect tc.rect reduce).x0 ∨
      (Assemble.reduceRect tc.rect reduce).y1 < (Assemble.reduceRect tc.rect reduce).y0)
  · simp only [Bind.bind, Except.bind, h0, ↓reduceIte]
    exact ⟨fun e h => by cases h; rfl, fun q h => by cases h⟩
  · simp only [Bind.bind, Except.bind, h0, ↓reduceIte]
    exact go h0

private theorem wide_admitted {L : Limits} {data : ByteArray} {tc : TileCompGeom}
    {depth F reduce : Nat} {ps : Array (Array PrecinctOut)} {q : JPEG2000.WideQuant.Plane}
    (ok : JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps = .ok q) :
    Admitted L tc reduce := by
  unfold JPEG2000.WideAssembly.tileComp at ok
  dsimp only at ok
  by_cases hr : reduce > tc.params.levels
  · rw [ite_eq_left hr] at ok; cases ok
  rw [ite_eq_right hr] at ok
  obtain ⟨u, h1, ok⟩ := bind_ok ok
  obtain ⟨v, h2, ok⟩ := bind_ok ok
  exact ⟨by omega, (Limits.check_eq_ok_iff ..).1 h1, (Limits.check_eq_ok_iff ..).1 h2⟩

private theorem wide_blocks {L : Limits} {data : ByteArray} {tc : TileCompGeom}
    {depth F reduce : Nat} {ps : Array (Array PrecinctOut)} {q : JPEG2000.WideQuant.Plane}
    (hq : JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps = .ok q) :
    ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
      blockError data tc.params x.1 x.2.1 x.2.2 = none := by
  intro x hx
  have adm := wide_admitted hq
  unfold JPEG2000.WideAssembly.tileComp at hq
  dsimp only at hq
  rw [ite_eq_right (show ¬ reduce > tc.params.levels by have := adm.reduced; omega)] at hq
  obtain ⟨_, _, hq⟩ := bind_ok hq
  obtain ⟨_, _, hq⟩ := bind_ok hq
  obtain ⟨_, _, hq⟩ := bind_ok hq
  obtain ⟨o, ho⟩ := visit_decoded hq x hx
  have := blockError_spec data tc.params x.1 x.2.1 x.2.2
  cases he : blockError data tc.params x.1 x.2.1 x.2.2 with
  | none => rfl
  | some e => rw [he] at this; rw [this] at ho; cases ho

/-! ### Components -/

/-- Dimensions of a centred raster. -/
private def Dims (s : NativeOutput.Source) (r : Rect) : Prop := s.width = r.width ∧ s.height = r.height

/-- The parts of a reconstructed component that the colour stage checks against the limits. -/
private def Shape (tc : TileCompGeom) (reduce : Nat) : TileDispatch.Spatial → Prop
  | .rev s => tc.params.transform = .reversible53 ∧ Dims s (Assemble.reduceRect tc.rect reduce)
  | .irrev s => tc.params.transform = .irreversible97 ∧ s.rect = Assemble.reduceRect tc.rect reduce

private theorem wideSource_spec {L : Limits} {q : JPEG2000.WideQuant.Plane} {nl : Nat}
    (hl : nl ≤ L.maxDecompLevels) (hw : rectArea q.rect ≤ L.maxWorkSamples) :
    Soft (JPEG2000.ReversibleDispatch.wideSource L q nl) ∧
      ∀ s, JPEG2000.ReversibleDispatch.wideSource L q nl = .ok s → Dims s q.rect := by
  unfold JPEG2000.ReversibleDispatch.wideSource JPEG2000.WideReversible.idwt53
  rw [check_ok (k := .decompLevels) hl,
    check_ok (k := .workSamples) (v := q.rect.width * q.rect.height) hw]
  by_cases f : JPEG2000.WideReversible.Fits q.rect q.samples.toArray
  · simp only [f, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    generalize (if nl = 0 ∨ q.samples.toArray.isEmpty = true then q.samples.toArray
      else JPEG2000.WideReversible.synthesize q.samples.toArray q.rect.width q.rect nl) = xs
    by_cases hs : xs.size = q.rect.width * q.rect.height
    · simp only [hs, ↓reduceDIte]
      exact ⟨soft_ok _, fun s h => by cases h; exact ⟨rfl, rfl⟩⟩
    · simp only [hs, ↓reduceDIte]
      exact ⟨fun e h => by cases h; rfl, fun s h => by cases h⟩
  · simp only [f, ↓reduceIte, Bind.bind, Except.bind]
    exact ⟨fun e h => by cases h; rfl, fun s h => by cases h⟩

private theorem compact53_dims {p q : Plane} {r : Rect} {nl : Nat}
    (h : DWT53.idwt53Fast p r nl = some q) : Dims (.plane q) r := by
  obtain ⟨w, ht, _⟩ := DWTPlane.idwt53Fast_spec p r nl q h
  unfold DWT53.idwt53Fast at h
  split at h
  · rename_i hw; exact ⟨w.trans hw.1, ht.trans hw.2⟩
  · cases h

/-- Success of the compact reversible attempt. -/
private theorem compactPlane_spec {L : Limits} {data : ByteArray} {tc : TileCompGeom}
    {depth F reduce : Nat} {ps : Array (Array PrecinctOut)} {p : Plane}
    (h : JPEG2000.ReversibleDispatch.compactPlane? L data tc depth F reduce ps = some p) :
    Admitted L tc reduce ∧ Dims (.plane p) (Assemble.reduceRect tc.rect reduce) ∧
      ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
        ∃ o, JPEG2000.ReversibleDispatch.checkedBlock data tc.params x.1 x.2.1 x.2.2 = .ok o := by
  unfold JPEG2000.ReversibleDispatch.compactPlane? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_, g1, _, _, ⟨pl, sat⟩, hn, hp⟩ := h
  dsimp only at hp; subst hp
  have adm : reduce ≤ tc.params.levels ∧ tc.params.levels ≤ L.maxDecompLevels := by
    split at g1
    · assumption
    · cases g1
  have hn : JPEG2000.ReversibleDispatch.narrow L data tc depth F reduce ps = .ok (some p, sat) := by
    cases hx : JPEG2000.ReversibleDispatch.narrow L data tc depth F reduce ps with
    | error e => rw [hx] at hn; cases hn
    | ok v => rw [hx] at hn; cases hn; rfl
  unfold JPEG2000.ReversibleDispatch.narrow Plane.zeroChecked at hn
  dsimp only at hn
  rw [ite_eq_right (show ¬ reduce > tc.params.levels by omega)] at hn
  obtain ⟨z, hz, hn⟩ := bind_ok hn
  obtain ⟨_, hw, _⟩ := bind_ok hz
  obtain ⟨⟨pl, s⟩, hv, hn⟩ := bind_ok hn
  refine ⟨⟨adm.1, adm.2, (Limits.check_eq_ok_iff ..).1 hw⟩, ?_, visit_decoded hv⟩
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hn
  split at hn
  · exact compact53_dims hn.1
  · cases hn.1

private theorem rev_spec {L : Limits} {data : ByteArray} {tc : TileCompGeom} {depth F reduce : Nat}
    {ps : Array (Array PrecinctOut)} :
    (Admitted L tc reduce →
      Soft (JPEG2000.ReversibleDispatch.tileComp L data tc depth F reduce ps)) ∧
    ∀ s, JPEG2000.ReversibleDispatch.tileComp L data tc depth F reduce ps = .ok s →
      Admitted L tc reduce ∧ Dims s (Assemble.reduceRect tc.rect reduce) ∧
      ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
        blockError data tc.params x.1 x.2.1 x.2.2 = none := by
  unfold JPEG2000.ReversibleDispatch.tileComp
  by_cases ht : (tc.params.transform != .reversible53) = true
  · simp only [ht, ↓reduceIte]
    exact ⟨fun _ e h => by cases h; rfl, fun s h => by cases h⟩
  simp only [ht]
  cases hc : JPEG2000.ReversibleDispatch.compactPlane? L data tc depth F reduce ps with
  | some p =>
    obtain ⟨adm, dims, rec⟩ := compactPlane_spec hc
    refine ⟨fun _ => soft_ok _, fun s h => ?_⟩
    cases h
    refine ⟨adm, dims, fun x hx => ?_⟩
    obtain ⟨o, ho⟩ := rec x hx
    unfold JPEG2000.ReversibleDispatch.checkedBlock at ho
    split at ho
    · exact blockError_of_compact (by assumption) ho
    · cases ho
  | none =>
    constructor
    · intro adm
      obtain ⟨h1, h2⟩ := wide_soft (data := data) (depth := depth) (F := F) (ps := ps) adm
      refine soft_bind h1 fun q hq => (wideSource_spec ?_ ?_).1
      · have := adm.levels; omega
      · rw [h2 q hq]; exact adm.work
    · intro s h
      obtain ⟨q, hq, h⟩ := bind_ok h
      have adm := wide_admitted hq
      have rect := (wide_soft (data := data) (depth := depth) (F := F) (ps := ps) adm).2 q hq
      refine ⟨adm, ?_, wide_blocks hq⟩
      rw [← rect]
      exact (wideSource_spec (by have := adm.levels; omega) (by rw [rect]; exact adm.work)).2 s h

private theorem compactBands_spec {L : Limits} {data : ByteArray} {tc : TileCompGeom}
    {depth F reduce : Nat} {ps : Array (Array PrecinctOut)} {p : Plane}
    (h : JPEG2000.IrreversibleDispatch.compactBands L data tc depth F reduce ps = .ok p) :
    rectArea (Assemble.reduceRect tc.rect reduce) ≤ L.maxWorkSamples ∧
      ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
        blockError data tc.params x.1 x.2.1 x.2.2 = none := by
  unfold JPEG2000.IrreversibleDispatch.compactBands Plane.zeroChecked at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨z, hz, h⟩ := bind_ok h
  obtain ⟨_, hw, _⟩ := bind_ok hz
  refine ⟨(Limits.check_eq_ok_iff ..).1 hw, fun x hx => ?_⟩
  obtain ⟨o, ho⟩ := visit_decoded h x hx
  by_cases hr : (x.2.2.segments.all fun s => s.ranges.all fun rg =>
      decide (rg.offset + rg.length ≤ data.size)) = true
  · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ho
    exact blockError_of_compact hr ho
  · simp only [hr, Bool.not_false, ↓reduceIte] at ho
    cases ho

private theorem idwt97_spec {L : Limits} {q : JPEG2000.WideQuant.Plane} {nl : Nat}
    (hl : nl ≤ L.maxDecompLevels) (hw : rectArea q.rect ≤ L.maxWorkSamples) :
    Soft (JPEG2000.WideDWT97.idwt97 L q nl) ∧
      ∀ s, JPEG2000.WideDWT97.idwt97 L q nl = .ok s → s.rect = q.rect := by
  unfold JPEG2000.WideDWT97.idwt97
  rw [check_ok (k := .decompLevels) hl, check_ok (k := .workSamples) hw]
  simp only [Bind.bind, Except.bind]
  by_cases h1 : q.rect.x1 < q.rect.x0 ∨ q.rect.y1 < q.rect.y0
  · simp only [h1, ↓reduceIte]
    exact ⟨fun e h => by cases h; rfl, fun s h => by cases h⟩
  · simp only [h1, ↓reduceIte]
    split <;> exact ⟨soft_ok _, fun s h => by cases h; rfl⟩

private theorem irrev_spec {L : Limits} {data : ByteArray} {tc : TileCompGeom} {depth F reduce : Nat}
    {ps : Array (Array PrecinctOut)} :
    (Admitted L tc reduce →
      Soft (JPEG2000.IrreversibleDispatch.component L data tc depth F reduce ps)) ∧
    ∀ s, JPEG2000.IrreversibleDispatch.component L data tc depth F reduce ps = .ok s →
      Admitted L tc reduce ∧ s.rect = Assemble.reduceRect tc.rect reduce ∧
      ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
        blockError data tc.params x.1 x.2.1 x.2.2 = none := by
  unfold JPEG2000.IrreversibleDispatch.component
  dsimp only
  by_cases ht : (tc.params.transform != .irreversible97) = true
  · rw [ite_eq_left ht]
    exact ⟨fun _ e h => by cases h; rfl, fun s h => by cases h⟩
  rw [ite_eq_right ht]
  by_cases hr : reduce > tc.params.levels
  · rw [ite_eq_left hr]
    exact ⟨fun _ e h => by cases h; rfl, fun s h => by cases h⟩
  rw [ite_eq_right hr]
  by_cases hl : ¬ tc.params.levels ≤ L.maxDecompLevels
  · refine ⟨fun adm => absurd adm.levels hl, fun s h => ?_⟩
    obtain ⟨_, h1, _⟩ := bind_ok h
    exact absurd ((Limits.check_eq_ok_iff ..).1 h1) hl
  replace hl := Decidable.not_not.mp hl
  rw [check_ok (k := .decompLevels) hl]
  simp only [↓reduceIte, Bind.bind, Except.bind]
  by_cases ho : (Assemble.reduceRect tc.rect reduce).x1 < (Assemble.reduceRect tc.rect reduce).x0 ∨
      (Assemble.reduceRect tc.rect reduce).y1 < (Assemble.reduceRect tc.rect reduce).y0
  · simp only [ho, ↓reduceIte]
    exact ⟨fun _ e h => by cases h; rfl, fun s h => by cases h⟩
  simp only [ho, ↓reduceIte]
  have wide :
      (Admitted L tc reduce → Soft (do
        let bands ← JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps
        let q ← JPEG2000.WideDWT97.idwt97 L bands (tc.params.levels - reduce)
        return JPEG2000.IrreversibleDispatch.Spatial.wide ⟨q, F⟩)) ∧
      ∀ s, (do
        let bands ← JPEG2000.WideAssembly.tileComp L data tc depth F reduce ps
        let q ← JPEG2000.WideDWT97.idwt97 L bands (tc.params.levels - reduce)
        return JPEG2000.IrreversibleDispatch.Spatial.wide ⟨q, F⟩ : Except Error _) = .ok s →
        Admitted L tc reduce ∧ s.rect = Assemble.reduceRect tc.rect reduce ∧
        ∀ x ∈ JPEG2000.WideAssembly.records (tc.params.levels - reduce) ps,
          blockError data tc.params x.1 x.2.1 x.2.2 = none := by
    constructor
    · intro adm
      obtain ⟨h1, h2⟩ := wide_soft (data := data) (depth := depth) (F := F) (ps := ps) adm
      refine soft_bind h1 fun q hq => soft_bind (idwt97_spec (by omega) ?_).1 fun _ _ => soft_ok _
      rw [h2 q hq]; exact adm.work
    · intro s h
      obtain ⟨q, hq, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      have adm := wide_admitted hq
      have rect := (wide_soft (data := data) (depth := depth) (F := F) (ps := ps) adm).2 q hq
      exact ⟨adm, ((idwt97_spec (by omega) (by rw [rect]; exact adm.work)).2 z hz).trans rect,
        wide_blocks hq⟩
  unfold JPEG2000.IrreversibleDispatch.tryCompact
  cases hb : JPEG2000.IrreversibleDispatch.compactBands L data tc depth F reduce ps with
  | error e => exact wide
  | ok p =>
    dsimp only
    cases hs : JPEG2000.IrreversibleDispatch.compactSpatial p (Assemble.reduceRect tc.rect reduce)
        (tc.params.levels - reduce) F with
    | none => exact wide
    | some q =>
      refine ⟨fun _ => soft_ok _, fun s h => ?_⟩
      cases h
      obtain ⟨work, blocks⟩ := compactBands_spec hb
      refine ⟨⟨by omega, hl, work⟩, ?_, blocks⟩
      unfold JPEG2000.IrreversibleDispatch.compactSpatial at hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, _, hs⟩ := hs
      split at hs <;> cases hs
      rfl

/-- The packets of component `c` in a tile's store. -/
private def precsOf (store : Option TileCodeBlocks) (c : Nat) : Array (Array PrecinctOut) :=
  match store with
  | some t => t.comps.getD c #[]
  | none => #[]

/-- One component of `TileDispatch.tile`: its limits, its shape and its blocks. -/
private theorem component_spec {L : Limits} {h : Header} {data : ByteArray} {g : Progression.Layout}
    {coding : Coding} {store : Option TileCodeBlocks} {c : Fin g.numComps} {reduce : Nat} :
    (Admitted L (g.comp c) reduce → Soft (TileDispatch.component L h data g coding store c reduce)) ∧
    ∀ s, TileDispatch.component L h data g coding store c reduce = .ok s →
      Admitted L (g.comp c) reduce ∧ Shape (g.comp c) reduce s ∧
      ∀ x ∈ JPEG2000.WideAssembly.records ((g.comp c).params.levels - reduce) (precsOf store c),
        blockError data (g.comp c).params x.1 x.2.1 x.2.2 = none := by
  unfold TileDispatch.component
  split
  · rename_i ht
    obtain ⟨h1, h2⟩ := rev_spec (L := L) (data := data) (tc := g.comp c)
      (depth := (h.siz.components.getD c default).depth.toNat)
      (F := Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) c) (reduce := reduce)
      (ps := precsOf store c)
    have e : JPEG2000.ReversibleDispatch.component L data h.siz g coding store c reduce =
        JPEG2000.ReversibleDispatch.tileComp L data (g.comp c)
          (h.siz.components.getD c default).depth.toNat
          (Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) c) reduce (precsOf store c) := by
      cases store <;> rfl
    rw [e]
    generalize JPEG2000.ReversibleDispatch.tileComp L data (g.comp c) _ _ reduce _ = x at h1 h2
    cases x with
    | error e => exact ⟨fun a e' h => by cases h; exact h1 a _ rfl, fun s h => by cases h⟩
    | ok q =>
      refine ⟨fun _ => soft_ok _, fun s h => ?_⟩
      cases h
      obtain ⟨a, b, c⟩ := h2 q rfl
      exact ⟨a, ⟨ht, b⟩, c⟩
  · rename_i ht
    obtain ⟨h1, h2⟩ := irrev_spec (L := L) (data := data) (tc := g.comp c)
      (depth := (h.siz.components.getD c default).depth.toNat)
      (F := Assemble.fracBitsOf h.siz (coding.mctApplies h.siz) c) (reduce := reduce)
      (ps := precsOf store c)
    have e : (store.map (·.comps.getD c #[])).getD #[] = precsOf store c := by cases store <;> rfl
    rw [e]
    generalize JPEG2000.IrreversibleDispatch.component L data (g.comp c) _ _ reduce _ = x at h1 h2
    cases x with
    | error e => exact ⟨fun a e' h => by cases h; exact h1 a _ rfl, fun s h => by cases h⟩
    | ok q =>
      refine ⟨fun _ => soft_ok _, fun s h => ?_⟩
      cases h
      obtain ⟨a, b, c⟩ := h2 q rfl
      exact ⟨a, ⟨ht, b⟩, c⟩

/-! ### Colour -/

/-- `x` can fail with a limit error only if the bound `P` fails, and success implies `P`. -/
private def Gate {α : Type} (P : Prop) (x : Except Error α) : Prop :=
  (P → Soft x) ∧ ∀ a, x = .ok a → P

private theorem gate_bind {α β : Type} {P : Prop} {x : Except Error α} {f : α → Except Error β}
    (h : Gate P x) (hf : ∀ a, Soft (f a)) : Gate P (x >>= f) :=
  ⟨fun p => soft_bind (h.1 p) fun a _ => hf a, fun _ h' => by
    obtain ⟨a, ha, _⟩ := bind_ok h'; exact h.2 a ha⟩

private theorem gate_check {β : Type} {L : Limits} {loc : Location} {k : LimitKind} {v : Nat}
    {f : Unit → Except Error β} (hf : v ≤ L.bound k → Soft (f ())) :
    Gate (v ≤ L.bound k) (L.check loc k v >>= f) :=
  ⟨fun p => by rw [check_ok p]; exact hf p, fun _ h' => by
    obtain ⟨a, ha, _⟩ := bind_ok h'; exact (Limits.check_eq_ok_iff ..).1 ha⟩

private theorem colour_gate (L : Limits) (y cb cr : NativeOutput.Source) :
    Gate (y.width * y.height + cb.width * cb.height + cr.width * cr.height ≤ L.maxWorkSamples)
      (JPEG2000.ReversibleDispatch.colour L y cb cr) := by
  unfold JPEG2000.ReversibleDispatch.colour
  refine gate_check (k := .workSamples) fun _ => ?_
  dsimp only
  split
  · split
    · split
      · refine soft_bind (fun e h => ?_) fun _ _ => soft_ok _
        unfold MCT.rctInverse MCT.apply3 at h
        split at h <;> cases h
        rfl
      · exact soft_ok _
    · exact soft_ok _
  · intro e h; cases h; rfl

private theorem ict_gate (L : Limits) (y cb cr : JPEG2000.IrreversibleDispatch.Spatial) :
    Gate (rectArea y.rect + rectArea cb.rect + rectArea cr.rect ≤ L.maxWorkSamples)
      (JPEG2000.IrreversibleDispatch.ict L y cb cr) := by
  unfold JPEG2000.IrreversibleDispatch.ict
  refine gate_check (k := .workSamples) fun hw => ?_
  have r (s : JPEG2000.IrreversibleDispatch.Spatial) : s.toWide.rect = s.rect := by cases s <;> rfl
  dsimp only
  split
  · split
    · exact soft_ok _
    · refine soft_bind (fun e h => ?_) fun _ _ => soft_ok _
      unfold JPEG2000.WideICT.ictInverse at h
      rw [r, r, r, check_ok (k := .workSamples) hw] at h
      simp only [Bind.bind, Except.bind] at h
      split at h <;> cases h
      rfl
  · intro e h; cases h; rfl

/-- The work of the inverse colour transform. -/
private def mctWork (g : Progression.Layout) (reduce : Nat) : Nat :=
  let a := fun c => rectArea (Assemble.reduceRect (g.comp c).rect reduce)
  a 0 + a 1 + a 2

/-- `ps` has the reconstructed components of `g`, of any packets. -/
private def Rebuilt (g : Progression.Layout) (reduce : Nat) (ps : Array TileDispatch.Spatial) : Prop :=
  ∀ c s, ps[c]? = some s → Shape (g.comp c) reduce s

/-- The colour stage exceeds the limits for all reconstructions of a tile or for none. -/
private theorem sources_limit {L : Limits} {g : Progression.Layout} {reduce : Nat} {mct : Bool}
    {ps qs : Array TileDispatch.Spatial} (hp : Rebuilt g reduce ps) (hq : Rebuilt g reduce qs)
    {e : Error} (he : TileDispatch.sources L mct ps = .error e) (hl : e.isLimit = true)
    {out : Array NativeOutput.Source} : TileDispatch.sources L mct qs ≠ .ok out := by
  have gate (ps) (hp : Rebuilt g reduce ps) :
      Gate (mctWork g reduce ≤ L.maxWorkSamples) (TileDispatch.sources L true ps) := by
    unfold TileDispatch.sources
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i y cb cr h0 h1 h2
      have w : y.width * y.height + cb.width * cb.height + cr.width * cr.height = mctWork g reduce := by
        have a0 := (hp _ _ h0).2; have a1 := (hp _ _ h1).2; have a2 := (hp _ _ h2).2
        rw [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]; rfl
      rw [← w]
      exact gate_bind (colour_gate L y cb cr) fun _ => soft_ok _
    · rename_i y cb cr h0 h1 h2
      have w : rectArea y.rect + rectArea cb.rect + rectArea cr.rect = mctWork g reduce := by
        rw [(hp _ _ h0).2, (hp _ _ h1).2, (hp _ _ h2).2]; rfl
      rw [← w]
      refine gate_bind ?_ fun _ => soft_ok _
      exact ict_gate L y cb cr
    · exact ⟨fun _ e h => by cases h; rfl, fun a h => by cases h⟩
  cases mct with
  | false => cases he
  | true =>
    intro h
    have := (gate ps hp).1 ((gate qs hq).2 _ h) e he
    rw [hl] at this; cases this

/-! ### Tiles -/

/-- The entries of a successful `mapM` are the results of its steps. -/
theorem mapM_ok {α β : Type} {f : α → Except Error β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y
  | [], ys, h, i, y, hy => by cases h; cases hy
  | x :: xs, ys, h, i, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    cases i with
    | zero => cases hy; exact ⟨x, rfl, hb⟩
    | succ i => exact mapM_ok hbs i y hy

private theorem mapM_all {α β : Type} {f : α → Except Error β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | x :: xs, ys, h, z, hz => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨b, hb⟩
    · exact mapM_all hbs z hz

private theorem mapM_error {α β : Type} {f : α → Except Error β} {e : Error} : ∀ {xs : List α},
    xs.mapM f = .error e → ∃ x, f x = .error e
  | [], h => by cases h
  | x :: xs, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e' => rw [hx] at h; cases h; exact ⟨x, hx⟩
    | ok y =>
      rw [hx] at h
      cases hs : xs.mapM f with
      | error e' => rw [hs] at h; cases h; exact mapM_error hs
      | ok ys => rw [hs] at h; cases h

private theorem components_eq (L : Limits) (h : Header) (data : ByteArray) (g : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (reduce : Nat) :
    (g.comps.mapFinIdxM fun i _ hi => TileDispatch.component L h data g coding store ⟨i, hi⟩ reduce) =
      List.toArray <$> (List.finRange g.numComps).mapM fun c =>
        TileDispatch.component L h data g coding store c reduce :=
  Parallel.mapFinIdxM_eq g.comps g.numComps rfl fun c =>
    TileDispatch.component L h data g coding store c reduce

private theorem components_ok {L : Limits} {h : Header} {data : ByteArray} {g : Progression.Layout}
    {coding : Coding} {store : Option TileCodeBlocks} {reduce : Nat}
    {ps : Array TileDispatch.Spatial}
    (ok : (g.comps.mapFinIdxM fun i _ hi =>
      TileDispatch.component L h data g coding store ⟨i, hi⟩ reduce) = .ok ps) :
    Rebuilt g reduce ps ∧
      ∀ c, ∃ s, TileDispatch.component L h data g coding store c reduce = .ok s := by
  rw [components_eq] at ok
  cases hm : (List.finRange g.numComps).mapM fun c =>
      TileDispatch.component L h data g coding store c reduce with
  | error e => rw [hm] at ok; cases ok
  | ok ys =>
    rw [hm] at ok; cases ok
    refine ⟨fun c s hs => ?_, fun c => mapM_all hm c (List.mem_finRange c)⟩
    obtain ⟨x, hx, hc⟩ := mapM_ok hm c s (by simpa using hs)
    have : x.val = c := by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hx
      rw [← he]; simp
    subst this
    exact (component_spec.2 s hc).2.1

/-- Whether the reconstruction of a tile exceeds a limit does not depend on its packets: after a
limit error there is no packet store with which the tile decodes. -/
theorem tile_limit {L : Limits} {h : Header} {data : ByteArray} {g : Progression.Layout}
    {coding : Coding} {store : Option TileCodeBlocks} {reduce : Nat} {e : Error}
    (he : TileDispatch.tile L h data g coding store reduce = .error e) (hl : e.isLimit = true)
    (store' : Option TileCodeBlocks) (out : Array NativeOutput.Source) :
    TileDispatch.tile L h data g coding store' reduce ≠ .ok out := by
  intro ok
  unfold TileDispatch.tile at he ok
  obtain ⟨u, hu, ok⟩ := bind_ok ok
  obtain ⟨qs, hq, ok⟩ := bind_ok ok
  rw [hu] at he
  obtain ⟨hq, all⟩ := components_ok hq
  cases hm : (g.comps.mapFinIdxM fun i _ hi =>
      TileDispatch.component L h data g coding store ⟨i, hi⟩ reduce) with
  | ok ps =>
    rw [hm] at he
    exact sources_limit (components_ok hm).1 hq he hl ok
  | error e' =>
    rw [hm] at he; cases he
    rw [components_eq] at hm
    cases hs : (List.finRange g.numComps).mapM fun c =>
        TileDispatch.component L h data g coding store c reduce with
    | ok ys => rw [hs] at hm; cases hm
    | error e'' =>
      rw [hs] at hm; cases hm
      obtain ⟨c, hc⟩ := mapM_error hs
      obtain ⟨s, hs⟩ := all c
      have := component_spec.1 (component_spec.2 s hs).1 e hc
      rw [hl] at this; cases this

private theorem scan_clean {data : ByteArray} {g : Progression.Layout} {reduce t : Nat} :
    ∀ (xs : List BlockRef) (r : Report), (∀ x ∈ xs, retained g reduce x = true →
      blockError data (g.comp x.comp).params x.res x.band.band x.block = none) →
    scan data g reduce t xs r = r
  | [], _, _ => rfl
  | x :: xs, r, h => by
    unfold scan
    rw [List.foldl_cons]
    have ih := scan_clean (t := t) xs r fun y hy => h y (List.mem_cons_of_mem _ hy)
    split
    · rename_i hx
      rw [h x List.mem_cons_self hx]
      exact ih
    · exact ih

private theorem mem_zipIdx {α : Type} {xs : Array α} {x : α} {i : Nat}
    (h : (x, i) ∈ xs.toList.zipIdx) : xs[i]? = some x := by
  simpa [List.mk_mem_zipIdx_iff_getElem?] using h

/-- A tile that decodes has no damaged code-block among those it decodes. -/
theorem scan_of_ok {L : Limits} {h : Header} {data : ByteArray} {g : Progression.Layout}
    {coding : Coding} {x : TileCodeBlocks} {reduce t : Nat} {out : Array NativeOutput.Source}
    (ok : TileDispatch.tile L h data g coding (some x) reduce = .ok out) :
    scan data g reduce t x.blocks {} = {} := by
  unfold TileDispatch.tile at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨ps, hp, _⟩ := bind_ok ok
  obtain ⟨_, all⟩ := components_ok hp
  refine scan_clean _ _ fun y hy keep => ?_
  unfold TileCodeBlocks.blocks at hy
  simp only [List.mem_flatMap, List.mem_map, Prod.exists] at hy
  obtain ⟨rs, i, hi, ps, r, hr, p, hp, b, bi, hb, cb, hcb, rfl⟩ := hy
  unfold retained at keep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at keep
  obtain ⟨⟨⟨hc, hres⟩, sel⟩, ne⟩ := keep
  obtain ⟨s, hs⟩ := all ⟨i, hc⟩
  have hi := mem_zipIdx hi
  have hr := mem_zipIdx hr
  have hb := List.fst_mem_of_mem_zipIdx hb
  refine (component_spec.2 s hs).2.2 (r, b.band, cb) ?_
  unfold JPEG2000.WideAssembly.records precsOf
  have e1 : x.comps.getD i #[] = rs := by simp [Array.getD_eq_getD_getElem?, hi]
  have e2 : rs.getD r #[] = ps := by simp [Array.getD_eq_getD_getElem?, hr]
  have hr' : r < rs.size := (Array.getElem?_eq_some_iff.mp hr).1
  dsimp only
  rw [e1]
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r, by omega, p, by rw [e2]; exact hp, b, hb, List.mem_map.mpr ⟨cb, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨hcb, show (cb.numPasses != 0 && !rectEmpty cb.geom.rect) = true by
    simp only [sel, ne, Bool.and_self]⟩

/-- The lenient reconstruction of a tile extends the strict one. -/
theorem tile_agrees (L : Limits) (h : Header) (data : ByteArray) (reduce t : Nat)
    (tcb : Option TileCodeBlocks) :
    Agrees (Decode.centeredTile L h data reduce t tcb) (Lenient.tile L h data reduce t tcb) := by
  cases tcb with
  | none =>
    have e : Lenient.tile L h data reduce t none =
        (liftM (Decode.centeredTile L h data reduce t none) : LM _) := by
      funext r
      show (Decode.centeredTile L h data reduce t none >>= fun a => .ok (a, r)) = _
      cases Decode.centeredTile L h data reduce t none <;> rfl
    rw [e]; exact .lift _
  | some x =>
    cases hg : Progression.Layout.ofHeader h t with
    | error e =>
      have e1 : Decode.centeredTile L h data reduce t (some x) = .error e := by
        unfold Decode.centeredTile; rw [hg]; rfl
      have e2 (r) : Lenient.tile L h data reduce t (some x) r = .error e := by
        unfold Lenient.tile; simp only [hg]; rfl
      rw [e1]
      exact ⟨fun _ _ h => (by cases h), fun r a r' h => (by rw [e2] at h; cases h),
        fun a r r' h => (by rw [e2] at h; cases h), fun _ r _ _ => ⟨e, e2 r⟩⟩
    | ok p =>
      obtain ⟨g, coding⟩ := p
      have strict (y) : Decode.centeredTile L h data reduce t y =
          (TileDispatch.tile L h data g coding y reduce >>= fun s => .ok ⟨g, coding, s, 0⟩) := by
        unfold Decode.centeredTile; rw [hg]; rfl
      have lenient (r) : Lenient.tile L h data reduce t (some x) r =
          if (scan data g reduce t x.blocks {}).total = 0 then
            Decode.centeredTile L h data reduce t (some x) >>= fun a => .ok (a, r)
          else Decode.centeredTile L h data reduce t (some (blank data g x)) >>= fun a =>
            .ok (a, r.append (scan data g reduce t x.blocks {})) := by
        unfold Lenient.tile; simp only [hg]; rfl
      by_cases hs : (scan data g reduce t x.blocks {}).total = 0
      · have e : Lenient.tile L h data reduce t (some x) =
            (liftM (Decode.centeredTile L h data reduce t (some x)) : LM _) := by
          funext r
          rw [lenient, ite_eq_left hs]
          cases Decode.centeredTile L h data reduce t (some x) <;> rfl
        rw [e]; exact .lift _
      · have out {r a r'} (h' : Lenient.tile L h data reduce t (some x) r = .ok (a, r')) :
            (∃ s, TileDispatch.tile L h data g coding (some (blank data g x)) reduce = .ok s) ∧
              r'.total = r.total + (scan data g reduce t x.blocks {}).total := by
          rw [lenient, ite_eq_right hs, strict] at h'
          obtain ⟨b, hb, h'⟩ := bind_ok h'
          obtain ⟨s, hs, _⟩ := bind_ok hb
          cases h'
          exact ⟨⟨s, hs⟩, append_total ..⟩
        refine ⟨fun a r h' => ?_, fun r a r' h' => ?_, fun a r r' h' q => ?_, fun e r h' l => ?_⟩
        · rw [strict] at h'
          obtain ⟨s, hs', _⟩ := bind_ok h'
          exact absurd (by rw [scan_of_ok hs']) hs
        · have := (out h').2; omega
        · have := (out h').2; omega
        · cases hr : Lenient.tile L h data reduce t (some x) r with
          | error e' => exact ⟨e', rfl⟩
          | ok p =>
            obtain ⟨⟨s, hs'⟩, _⟩ := out hr
            rw [strict] at h'
            cases ht : TileDispatch.tile L h data g coding (some x) reduce with
            | ok s => rw [ht] at h'; cases h'
            | error e'' => rw [ht] at h'; cases h'; exact absurd hs' (tile_limit ht l _ _)

end JPEG2000.Spec.Lenient
