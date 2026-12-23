import Spec.Resources.AssemblyCost
import Spec.Resources.Compiled.Tier1
import Spec.Resources.Compiled.WideTier1

/-!
# Work of one code-block in the compiled decoder (Plan.md §3 rule 3, §4 S3, §6; T.800 B.10, D)

`compactMeter` and `wideMeter` run the replacement loops of the two Tier-1 decoders behind the
range check and the gather step of `Assemble.tier1Input`, and return what
`ReversibleDispatch.checkedBlock` and `WideAssembly.decodeBlock` return. Their bounds are linear
in the block's segments, ranges and passes, so they can be added up over a tile (`Census`).

One unit is a loop transition, a coded decision or reader operation of the pass meters, an array
word that is cleared or read, or a byte that is copied. The gather step counts the bytes of each
range when they are extracted, when they are appended to their segment and when the segment is
appended to the buffer. Growing the destination buffer is not counted.
-/

namespace JPEG2000.Spec.Resources.Compiled.Block

open JPEG2000 JPEG2000.Tier1 JPEG2000.Tier2.Geometry JPEG2000.Tier2.Packet JPEG2000.Header
open JPEG2000.Spec.Resources.Tier1Work
open AssemblyCost (rangeCount)

private def geo (w h : Nat) (b : Band) : Geo := ⟨w, h, w + 2, zcFor b, zcFor_size b⟩

private def start (data : ByteArray) (lo hi w h : Nat) : St :=
  let n := (w + 2) * (h + 2)
  ⟨JPEG2000.MQ.Dec.init data lo hi JPEG2000.MQ.tier1Contexts, Array.replicate n 0, Array.replicate n 0⟩

/-- Clearing the two bordered arrays and the output plane. -/
def setup (w h : Nat) : Nat := 2 * ((w + 2) * (h + 2)) + 4 * (w * h)

private def finish (g : Geo) (K n : Nat) (s : St) : CodeBlockOut × Nat :=
  let f := rowsMeter g s.flags s.mags g.h (Bytes.Plane.zero g.w g.h) 0
  (⟨f.1, s.flags, K, n⟩, f.2)

/-- The single-codeword decoder: a second validation, then `passesMeter`. -/
private def oneMeter (data : ByteArray) (w h : Nat) (b : Band) (K : Nat) (sg : Seg) :
    Except Error (CodeBlockOut × Nat) × Nat :=
  match validate data sg.start sg.stop w h K sg.passes with
  | .error e => (.error e, 5)
  | .ok _ =>
    let g := geo w h b
    let v := passesMeter g K sg.passes (start data sg.start sg.stop w h) 0
    let f := finish g K sg.passes v.1
    (.ok (f.1, 0), 5 + setup w h + v.2 + f.2)

private def compactBody (m : Style) (data : ByteArray) (w h : Nat) (b : Band) (K : Nat)
    (kept : Array Seg) : Except Error (CodeBlockOut × Nat) × Nat :=
  if m.decodesAsPlain then
    oneMeter data w h b K (match kept.toList with | [s] => s | _ => ⟨0, 0, 0⟩)
  else
    let g := geo w h b
    let v := segsMeter m g K data kept 0 (start data 0 0 w h, 0)
    let f := finish g K (segsPasses kept) v.1.1
    (.ok (f.1, v.1.2), setup w h + v.2 + f.2)

private def wideBody (m : Style) (data : ByteArray) (w h : Nat) (b : Band) (K : Nat)
    (kept : Array Seg) : Except Error (Array WidePlain.Cell) × Nat :=
  let g := geo w h b
  let v := WideTier1.limbSegsMeter m data g K kept.toList 0 ⟨start data 0 0 w h, 0, []⟩
  let n := segsPasses kept
  let p := passPlane K (n - 1)
  let r := WideTier1.rowsMeter (WideLimbs.cellAt v.1.st.flags (v.1.st.mags :: v.1.hi)
    (2 ^ (31 * (p / 31))) p (passKind (n - 1) == 0)) w h (w + 3) (Array.mkEmpty (w * h))
  -- `val_work`: a cell reads each limb at most once
  (.ok r.1, 2 * ((w + 2) * (h + 2)) + v.2 + r.2 + w * h * (v.1.hi.length + 1))

private def checked {α : Type} (pre : Except Error (Array Seg) × Nat)
    (run : Array Seg → Except Error α × Nat) : Except Error α × Nat :=
  match pre.1 with
  | .error e => (.error e, pre.2)
  | .ok kept => let v := run kept; (v.1, pre.2 + v.2)

private theorem checked_value {α : Type} (pre : Except Error (Array Seg) × Nat)
    (run : Array Seg → Except Error α × Nat) :
    (checked pre run).1 = pre.1.bind (fun kept => (run kept).1) := by
  unfold checked; cases pre.1 <;> rfl

/-- The compiled compact block decoder after gathering: checks, passes and output fill. -/
def compactCall (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) : Except Error CodeBlockOut × Nat :=
  let m := Style.ofByte style
  let v := checked (preflight false data segs w h m (Mb - zbp)) (compactBody m data w h b (Mb - zbp))
  (v.1.map (·.1), v.2)

/-- The compiled wide block decoder after gathering: checks, limb passes and the cell raster. -/
def wideCall (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) : Except Error (Array WidePlain.Cell) × Nat :=
  let m := Style.ofByte style
  checked (preflight true data segs w h m (Mb - zbp))
    (wideBody (if m.decodesAsPlain then {} else m) data w h b (Mb - zbp))

private theorem framed (data : ByteArray) (lo hi w h : Nat) (b : Band) :
    Framed (geo w h b) (start data lo hi w h) := ⟨rfl, Array.size_replicate⟩

private theorem one_value (data : ByteArray) (w h : Nat) (b : Band) (Mb zbp : Nat) (sg : Seg) :
    (oneMeter data w h b (Mb - zbp) sg).1 =
      (decodeCodeBlockExact data sg.start sg.stop w h b Mb zbp sg.passes).map (fun x => (x, 0)) := by
  unfold oneMeter decodeCodeBlockExact
  simp only [bind, Except.bind, pure, Except.pure]
  cases validate data sg.start sg.stop w h (Mb - zbp) sg.passes with
  | error e => rfl
  | ok u =>
    simp only [(passes_work (geo w h b) (Mb - zbp) sg.passes _ 0 (framed ..)).1, finish, fill_rows_work]
    rfl

/-- Without its count, `compactCall` is the permissive public block decoder. -/
theorem compact_value (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) : (compactCall data segs w h b style Mb zbp).1 =
      decodeCodeBlockSegs data segs w h b style Mb zbp := by
  unfold compactCall decodeCodeBlockSegs
  dsimp only
  rw [checked_value, compact_preflight]
  cases badRange data segs <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try rfl
  unfold decodeCodeBlockSegsExact decodeSegsCore
  simp only [bind, Except.bind, pure, Except.pure]
  cases validateSegs data (clampSegs segs (Mb - zbp)) w h (Style.ofByte style) (Mb - zbp) <;> try rfl
  generalize clampSegs segs (Mb - zbp) = kept
  simp only [Except.map]
  unfold compactBody
  cases hp : (Style.ofByte style).decodesAsPlain
  · simp only [Bool.false_eq_true, ↓reduceIte, (segs_work _ (geo w h b) _ _ _ _ (start data 0 0 w h, 0) (framed ..)).1, finish, fill_rows_work]
    rfl
  · simp only [↓reduceIte]
    cases hlist : kept.toList with
    | nil => rw [one_value]; cases decodeCodeBlockExact data 0 0 w h b Mb zbp 0 <;> rfl
    | cons sg rest =>
      cases rest with
      | nil => rw [one_value]; dsimp only; cases decodeCodeBlockExact data sg.start sg.stop w h b Mb zbp sg.passes <;> rfl
      | cons => rw [one_value]; cases decodeCodeBlockExact data 0 0 w h b Mb zbp 0 <;> rfl

private theorem limbs_value (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) :
    WideSegments.decodeCodeBlockSegsLimbs data segs w h b style Mb zbp =
      (preflight true data segs w h (Style.ofByte style) (Mb - zbp)).1.bind fun kept =>
        .ok (WideLimbs.decode (if (Style.ofByte style).decodesAsPlain then {} else Style.ofByte style)
          data w h b (Mb - zbp) kept.toList (segsPasses kept)).1 := by
  unfold WideSegments.decodeCodeBlockSegsLimbs
  rw [wide_preflight]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases badRange data segs <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] <;> try rfl
  cases WidePlain.validateSize w h <;> try rfl
  dsimp only
  cases WideSegments.validatePasses _ (clampSegs segs (Mb - zbp)) (Mb - zbp) <;> rfl

private theorem kept_le {wide : Bool} {data : ByteArray} {segs kept : Array Seg} {w h K : Nat} {m : Style}
    (ok : (preflight wide data segs w h m K).1 = .ok kept) :
    (kept.toList.map (·.passes)).sum ≤ 3 * K - 2 := by
  have := (preflight_domains ok).1
  rw [Tier1EquivM.segsPasses_eq] at this
  omega

/-- Without its count, `wideCall` is the permissive exact block decoder. -/
theorem wide_value (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) : (wideCall data segs w h b style Mb zbp).1 =
      WideSegments.decodeCodeBlockSegs data segs w h b style Mb zbp := by
  rw [WideSegments.decodeCodeBlockSegs_eq_limbs, limbs_value]
  unfold wideCall
  rw [checked_value]
  cases ok : (preflight true data segs w h (Style.ofByte style) (Mb - zbp)).1 with
  | error e => rfl
  | ok kept =>
    simp only [Except.bind, wideBody, WideTier1.raster_work]
    rw [(WideTier1.limb_work _ data (geo w h b) (Mb - zbp) kept.toList (kept_le ok) _ 0 (framed ..)
      Array.size_replicate).1]
    rfl

/-! ## Bounds -/

private theorem geometry (w h : Nat) (hw : w ≤ 1024) (hh : h ≤ 1024) (ha : w * h ≤ 4096) :
    setup w h ≤ 32776 ∧ h * (w + 1) ≤ 5120 ∧ (w + 2) * (h + 2) ≤ 8196 ∧
      passCharge w h ((w + 2) * (h + 2)) ≤ 66000 := by
  have cols : w * ((h + 3) / 4) ≤ w * h := Nat.mul_le_mul_left w (by omega)
  have border : (w + 2) * (h + 2) ≤ 8196 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have pb : passBudget w h = w * h * 6 + (w * ((h + 3) / 4)) * 8 := by
    rw [passBudget, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  have rows : h * (w + 1) = w * h + h := by rw [Nat.mul_succ, Nat.mul_comm]
  simp only [setup, passCharge, pb]
  omega

/-- Work of one compiled block decoder call on `segs` segments and `passes` passes. The constant
covers clearing, output fill or cell raster, and the limbs of 292 bit-planes. -/
def callPrice (segs passes : Nat) : Nat := 145000 + 12 * segs + 132002 * passes

private theorem compact_body (m : Style) (data : ByteArray) (w h : Nat) (b : Band) (K : Nat)
    (kept : Array Seg) (hw : w ≤ 1024) (hh : h ≤ 1024) (ha : w * h ≤ 4096) :
    (compactBody m data w h b K kept).2 ≤ 37901 + 2 * kept.size + 132000 * segsPasses kept := by
  obtain ⟨hs, hr, _, hp⟩ := geometry w h hw hh ha
  have fill (g : Geo) (K n : Nat) (s : St) : (finish g K n s).2 = g.h * (g.w + 1) := by
    simp only [finish, fill_rows_work]
  unfold compactBody
  split
  · generalize e : (match kept.toList with | [s] => s | _ => (⟨0, 0, 0⟩ : Seg)) = sg
    have le : sg.passes ≤ segsPasses kept := by
      rw [← e, Tier1EquivM.segsPasses_eq]
      split <;> simp_all
    unfold oneMeter
    cases validate data sg.start sg.stop w h K sg.passes with
    | error => dsimp only; omega
    | ok u =>
      have W := (passes_work (geo w h b) K sg.passes _ 0 (framed data sg.start sg.stop w h b)).2.1
      rw [show (start data sg.start sg.stop w h).flags.size = (w + 2) * (h + 2) from Array.size_replicate] at W
      have P := Nat.mul_le_mul hp le
      change passCharge (geo w h b).w (geo w h b).h _ * _ ≤ _ at P
      simp only [fill]
      change 5 + setup w h + _ + h * (w + 1) ≤ _
      omega
  · have W := (segs_work m (geo w h b) K data kept 0 (start data 0 0 w h, 0) (framed ..)).2.1
    rw [show (start data 0 0 w h, 0).1.flags.size = (w + 2) * (h + 2) from Array.size_replicate] at W
    have P := Nat.mul_le_mul_right (segsPasses kept) hp
    change passCharge (geo w h b).w (geo w h b).h _ * _ ≤ _ at P
    simp only [fill]
    change setup w h + _ + h * (w + 1) ≤ _
    omega

/-- **One compiled compact call.** -/
theorem compact_call_work (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) :
    (compactCall data segs w h b style Mb zbp).2 ≤ callPrice segs.size (segsPasses segs) := by
  have A := preflight_work false data segs w h (Style.ofByte style) (Mb - zbp)
  unfold compactCall checked callPrice
  dsimp only
  cases ok : (preflight false data segs w h (Style.ofByte style) (Mb - zbp)).1 with
  | error => dsimp only; omega
  | ok kept =>
    obtain ⟨rfl, hw, hh, ha, _⟩ := preflight_ok ok
    have B := compact_body (Style.ofByte style) data w h b (Mb - zbp) (clampSegs segs (Mb - zbp)) hw hh ha
    obtain ⟨P, S⟩ := clamp_shape segs (Mb - zbp)
    dsimp only
    omega

/-- **One compiled wide call.** -/
theorem wide_call_work (data : ByteArray) (segs : Array Seg) (w h : Nat) (b : Band) (style : UInt8)
    (Mb zbp : Nat) :
    (wideCall data segs w h b style Mb zbp).2 ≤ callPrice segs.size (segsPasses segs) := by
  have A := preflight_work true data segs w h (Style.ofByte style) (Mb - zbp)
  unfold wideCall checked callPrice
  dsimp only
  cases ok : (preflight true data segs w h (Style.ofByte style) (Mb - zbp)).1 with
  | error => dsimp only; omega
  | ok kept =>
    obtain ⟨P, S, KS, _, _, _⟩ := preflight_domains ok
    obtain ⟨_, hw, hh, ha, planes⟩ := preflight_ok ok
    obtain ⟨_, hr, hb, hp⟩ := geometry w h hw hh ha
    generalize (if (Style.ofByte style).decodesAsPlain then ({} : Style) else Style.ofByte style) = m
    unfold wideBody
    simp only [WideTier1.raster_work]
    generalize hv : WideTier1.limbSegsMeter m data (geo w h b) (Mb - zbp) kept.toList 0
      ⟨start data 0 0 w h, 0, []⟩ = v
    obtain ⟨_, W, H⟩ := hv ▸ WideTier1.limb_work m data (geo w h b) (Mb - zbp) kept.toList (kept_le ok)
      (start data 0 0 w h) 0 (framed ..) Array.size_replicate
    rw [← Tier1EquivM.segsPasses_eq, Array.length_toList] at W
    have Q := Nat.mul_le_mul_right (segsPasses kept) hp
    have lim : v.1.hi.length ≤ 9 ∧ v.2 ≤ kept.size + 132000 * segsPasses kept + 73773 := by
      by_cases z : segsPasses kept = 0
      · have empty : kept.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
        rw [empty] at hv
        subst v
        simp [WideTier1.limbSegsMeter]
      · have K := planes (by omega)
        simp only [↓reduceIte] at K
        have k : (Mb - zbp - 1) / 31 ≤ 9 := by omega
        have L := Nat.mul_le_mul (show (w + 2) * (h + 2) + 1 ≤ 8197 by omega) k
        change v.2 ≤ kept.size + 2 * passCharge w h ((w + 2) * (h + 2)) * segsPasses kept +
          ((w + 2) * (h + 2) + 1) * ((Mb - zbp - 1) / 31) at W
        rw [Nat.mul_assoc] at W
        exact ⟨Nat.le_trans H.1 k, by omega⟩
    have cells := Nat.mul_le_mul ha (Nat.add_le_add_right lim.1 1)
    omega

/-! ## The packet record: range check, gathering, decoding -/

/-- `Segment.bytes` on a prefix, counting ranges and the bytes extracted and appended. -/
def pieceMeter (data : ByteArray) : List TilePart.ByteRange → ByteArray → ByteArray × Nat
  | [], acc => (acc, 0)
  | r :: rs, acc =>
    let bs := r.bytes data
    let q := pieceMeter data rs (acc ++ bs)
    (q.1, 1 + 2 * bs.size + q.2)

/-- The fragmented branch of `Assemble.tier1Input`, counting segments, ranges and bytes. -/
def gatherMeter (data : ByteArray) : List Segment → ByteArray × Array Seg →
    (ByteArray × Array Seg) × Nat
  | [], acc => (acc, 0)
  | s :: ss, acc =>
    let p := pieceMeter data s.ranges.toList ByteArray.empty
    let q := gatherMeter data ss (acc.1 ++ p.1, acc.2.push
      { start := acc.1.size, stop := acc.1.size + p.1.size, passes := s.passes })
    (q.1, 1 + p.2 + p.1.size + q.2)

private theorem piece_work (data : ByteArray) (rs : List TilePart.ByteRange) (acc : ByteArray) :
    (pieceMeter data rs acc).1 = rs.foldl (fun acc r => acc ++ r.bytes data) acc ∧
    (pieceMeter data rs acc).1.size ≤ acc.size + rs.length * data.size ∧
    (pieceMeter data rs acc).2 ≤ rs.length + 2 * (rs.length * data.size) := by
  induction rs generalizing acc with
  | nil => simp [pieceMeter]
  | cons r rs ih =>
    obtain ⟨v, z, n⟩ := ih (acc ++ r.bytes data)
    have one : (r.bytes data).size ≤ data.size := by
      simp only [TilePart.ByteRange.bytes, ByteArray.size_extract]; omega
    simp only [pieceMeter, List.foldl_cons, List.length_cons, Nat.succ_mul, ByteArray.size_append] at *
    exact ⟨v, by omega, by omega⟩

private theorem gather_work (data : ByteArray) (ss : List Segment) (acc : ByteArray × Array Seg) :
    (gatherMeter data ss acc).1 = ss.foldl (fun (acc : ByteArray × Array Seg) s =>
      let bs := s.bytes data
      let off := acc.1.size
      (acc.1 ++ bs, acc.2.push { start := off, stop := off + bs.size, passes := s.passes })) acc ∧
    (gatherMeter data ss acc).2 ≤ ss.length + HeaderWork.blockRanges ss +
      3 * (HeaderWork.blockRanges ss * data.size) := by
  induction ss generalizing acc with
  | nil => simp [gatherMeter]
  | cons s ss ih =>
    obtain ⟨v, z, n⟩ := piece_work data s.ranges.toList ByteArray.empty
    have e : (pieceMeter data s.ranges.toList ByteArray.empty).1 = s.bytes data := by
      rw [v, Array.foldl_toList]; rfl
    obtain ⟨v', n'⟩ := ih (acc.1 ++ (pieceMeter data s.ranges.toList ByteArray.empty).1, acc.2.push
      { start := acc.1.size, stop := acc.1.size + (pieceMeter data s.ranges.toList ByteArray.empty).1.size,
        passes := s.passes })
    simp only [gatherMeter, List.foldl_cons]
    refine ⟨by rw [v', e], ?_⟩
    simp only [HeaderWork.blockRanges, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Array.length_toList, ByteArray.size_empty, Nat.zero_add] at *
    omega

/-- `Assemble.tier1Input` with its work: one unit per segment when the input itself is used. -/
def inputMeter (data : ByteArray) (cb : CodeBlock) : (ByteArray × Array Seg) × Nat :=
  if cb.segments.all (·.ranges.size ≤ 1) then
    ((data, cb.segments.map Assemble.directSeg), cb.segments.size)
  else gatherMeter data cb.segments.toList (ByteArray.empty, #[])

/-- The metered gather returns the input of the block decoder. It costs at most one unit per segment
and range, and three per range and input byte. -/
theorem input_work (data : ByteArray) (cb : CodeBlock) :
    (inputMeter data cb).1 = Assemble.tier1Input data cb ∧
    (inputMeter data cb).2 ≤ cb.segments.size + rangeCount cb + 3 * (rangeCount cb * data.size) := by
  unfold inputMeter Assemble.tier1Input
  split
  · exact ⟨rfl, by dsimp only; omega⟩
  · have := gather_work data cb.segments.toList (ByteArray.empty, #[])
    rw [Array.length_toList] at this
    exact ⟨this.1.trans (Array.foldl_toList ..), this.2⟩

/-- Range check and gather step of one record. The check visits each segment and each range at
most once. -/
def gatherWork (data : ByteArray) (cb : CodeBlock) : Nat :=
  cb.segments.size + rangeCount cb + (inputMeter data cb).2

private def record {α : Type} (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock)
    (call : ByteArray → Array Seg → Nat → Nat → Band → UInt8 → Nat → Nat → Except Error α × Nat) :
    Except Error α × Nat :=
  if cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
    let input := (inputMeter data cb).1
    call input.1 input.2 cb.geom.rect.width cb.geom.rect.height b p.cbStyle
      (bandMb p r b + p.roiShift) (if cb.included then cb.zeroBitPlanes else 0)
  else (.error (.malformed Tier1.tier1Loc "code-block data range outside the buffer"), 0)

/-- `ReversibleDispatch.checkedBlock`, the block step of both packed attempts, with the work of
its Tier-1 call. `gatherWork` is the rest of the step. -/
def compactMeter (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    Except Error CodeBlockOut × Nat := record data p r b cb compactCall

/-- `WideAssembly.decodeBlock`, the block step of the exact retry, with the work of its Tier-1
call. `gatherWork` is the rest of the step. -/
def wideMeter (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    Except Error (Array WidePlain.Cell) × Nat := record data p r b cb wideCall

/-- **Range check and gathering** of a record from an input of `n` bytes. -/
theorem gather_le (data : ByteArray) (cb : CodeBlock) :
    gatherWork data cb ≤ 2 * cb.segments.size + (2 + 3 * data.size) * rangeCount cb := by
  have := (input_work data cb).2
  unfold gatherWork
  rw [Nat.add_mul, Nat.mul_assoc 3, Nat.mul_comm data.size]
  omega

private theorem record_work {α : Type} (data : ByteArray) (p : CompParams) (r : Nat) (b : Band)
    (cb : CodeBlock) (call : ByteArray → Array Seg → Nat → Nat → Band → UInt8 → Nat → Nat → Except Error α × Nat)
    (h : ∀ d s w h b st m z, (call d s w h b st m z).2 ≤ callPrice s.size (segsPasses s)) :
    (record data p r b cb call).2 ≤ callPrice cb.segments.size (cb.segments.toList.map (·.passes)).sum := by
  have e : (inputMeter data cb).1.2.toList.map (·.passes) = cb.segments.toList.map (·.passes) := by
    rw [(input_work data cb).1]; exact input_passes data cb
  have sz := congrArg List.length e
  simp only [List.length_map, Array.length_toList] at sz
  unfold record
  split
  · have C := h (inputMeter data cb).1.1 (inputMeter data cb).1.2 cb.geom.rect.width cb.geom.rect.height b
      p.cbStyle (bandMb p r b + p.roiShift) (if cb.included then cb.zeroBitPlanes else 0)
    rwa [Tier1EquivM.segsPasses_eq, e, sz] at C
  · exact Nat.zero_le _

/-- **One record of a packed attempt**: the real result and the linear Tier-1 bound. -/
theorem compact_work (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    (compactMeter data p r b cb).1 = JPEG2000.ReversibleDispatch.checkedBlock data p r b cb ∧
    (compactMeter data p r b cb).2 ≤
      callPrice cb.segments.size (cb.segments.toList.map (·.passes)).sum := by
  refine ⟨?_, record_work _ _ _ _ _ _ compact_call_work⟩
  unfold compactMeter record JPEG2000.ReversibleDispatch.checkedBlock Assemble.decodeBlock
  simp only [(input_work data cb).1]
  split
  · exact compact_value ..
  · rfl

/-- **One record of the exact retry**: the real result and the linear Tier-1 bound. -/
theorem wide_work (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    (wideMeter data p r b cb).1 = JPEG2000.WideAssembly.decodeBlock data p r b cb ∧
    (wideMeter data p r b cb).2 ≤
      callPrice cb.segments.size (cb.segments.toList.map (·.passes)).sum := by
  refine ⟨?_, record_work _ _ _ _ _ _ wide_call_work⟩
  unfold wideMeter record JPEG2000.WideAssembly.decodeBlock
  simp only [(input_work data cb).1]
  split
  · rename_i ok; simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact wide_value ..
  · rename_i bad; simp only [bad, Bool.not_false, ↓reduceIte]; rfl

/-- A packed block that decodes has at most 4096 cells and 4096 rows. -/
theorem compact_area {data : ByteArray} {p : CompParams} {r : Nat} {b : Band} {cb : CodeBlock}
    {o : CodeBlockOut} (ok : (compactMeter data p r b cb).1 = .ok o) :
    rectArea cb.geom.rect ≤ 4096 ∧ cb.geom.rect.height * (cb.geom.rect.width + 1) ≤ 8192 := by
  rw [(compact_work ..).1] at ok
  unfold JPEG2000.ReversibleDispatch.checkedBlock at ok
  split at ok <;> try contradiction
  unfold Assemble.decodeBlock at ok
  obtain ⟨area, flags, border⟩ := compact_buffers _ _ _ _ _ _ _ _ false _ ok
  rw [flags] at border
  refine ⟨area, ?_⟩
  rw [Nat.mul_succ, Nat.mul_comm]
  simp only [Nat.add_mul, Nat.mul_add] at border
  omega

/-- An exact block that decodes has at most 4096 cells. -/
theorem exact_area {data : ByteArray} {p : CompParams} {r : Nat} {b : Band} {cb : CodeBlock}
    {o : Array WidePlain.Cell} (ok : (wideMeter data p r b cb).1 = .ok o) :
    rectArea cb.geom.rect ≤ 4096 := by
  rw [(wide_work ..).1] at ok
  unfold JPEG2000.WideAssembly.decodeBlock at ok
  dsimp only at ok
  split at ok <;> try contradiction
  exact wide_area _ _ _ _ _ _ _ _ _ _ ok

end JPEG2000.Spec.Resources.Compiled.Block
