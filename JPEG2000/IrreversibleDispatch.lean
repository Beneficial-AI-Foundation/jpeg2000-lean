import JPEG2000.WideAssembly
import JPEG2000.WideDWT97
import JPEG2000.WideICT
import JPEG2000.NativeOutput

/-!
# Checked irreversible reconstruction (Plan.md §§4, 5.1, 5.4, 7; T.800 B, D, E, F.3, G.3)

Each component tries the compact coefficient and lifting kernels on its retained packets.
A precision failure restarts that component from its packets. The ICT consumes the resulting
unclamped spatial planes and rounds each complete decimal matrix row once at their common scale.
-/

namespace JPEG2000.IrreversibleDispatch

open Bytes Header Tier2.Geometry Tier2.Packet

/-- A centred tile-component retained at its working precision, before G.1. -/
inductive Spatial where
  /-- A successful checked narrow kernel, retaining the component-grid origin. -/
  | compact (rect : Rect) (bits : Nat) (p : Plane) (hw : p.width = rect.width)
      (hh : p.height = rect.height)
  /-- An arbitrary-magnitude plane at the same binary scale as its coefficients. -/
  | wide (p : WideICT.Component)

/-- Component-grid rectangle, including its origin. -/
def Spatial.rect : Spatial → Rect
  | .compact r .. => r
  | .wide p => p.rect

/-- Number of fractional bits actually used during reconstruction. -/
def Spatial.bits : Spatial → Nat
  | .compact _ f .. => f
  | .wide p => p.fracBits

/-- Borrow either backing directly for native output. -/
def Spatial.source : Spatial → NativeOutput.Source
  | .compact _ _ p .. => .plane p
  | .wide p => .exact p.rect.width p.rect.height p.samples.get

/-- Promote only the compact peers of a wide ICT. -/
def Spatial.toWide : Spatial → WideICT.Component
  | .wide p => p
  | .compact r f p hw hh =>
    ⟨⟨r, Vector.ofFn fun i => (p.get i.val (by rw [hw, hh]; exact i.isLt)).toInt⟩, f⟩

/-- Checked compact coefficient traversal. Stop on the first overflowing dequantisation
or refused Tier-1 precision. Fragmented codewords are validated before gathering. -/
def compactBands (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (ps : Array (Array PrecinctOut)) : Except Error Plane := do
  L.check Assemble.loc .decompLevels (max reduce tc.params.levels)
  let r := Assemble.reduceRect tc.rect reduce
  let nl := tc.params.levels - reduce
  let p ← Plane.zeroChecked L Assemble.loc r.width r.height
  let prepare := fun res b (cb : CodeBlock) => do
    if !cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
      throw (.malformed Tier1.tier1Loc "code-block data range outside the buffer")
    Assemble.decodeBlock data tc.params res b cb
  WideAssembly.visitDecoded L nl ps p prepare fun dst res b cb block => do
    let q := Spec.Quant.bandQuant tc.params depth res b
    let (out, ok) ← Quant.dequantBlock dst r nl res b cb.geom.rect q F block
    if ok then return out
    throw (.unsupported Assemble.loc "dequantised coefficient exceeds compact precision")

/-- Attempt only the checked 9/7 implementation. Its failure discards the entire compact
attempt, so a saturated spatial sample can never become an ICT input. -/
def compactSpatial (p : Plane) (r : Rect) (nl F : Nat) : Option Spatial := do
  let q ← DWT97.idwt97Fast p r nl
  if h : q.width = r.width ∧ q.height = r.height then
    return .compact r F q h.1 h.2
  none

/-- Attempt the packet and lifting stages together, leaving definitive packet validation and
error reporting to wide assembly whenever the packed attempt fails. -/
def tryCompact (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (ps : Array (Array PrecinctOut)) : Except Error (Option Spatial) :=
  match compactBands L data tc depth F reduce ps with
  | .error _ => .ok none
  | .ok p => .ok (compactSpatial p (Assemble.reduceRect tc.rect reduce) (tc.params.levels - reduce) F)

/-- Reconstruct one irreversible component from the tile's actual packet store. Setting
`allowCompact` to false selects the arbitrary-magnitude kernels from the outset. -/
def component (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (ps : Array (Array PrecinctOut)) (allowCompact : Bool := true) : Except Error Spatial := do
  if tc.params.transform != .irreversible97 then
    throw (.unsupported Assemble.loc "irreversible reconstruction requires the 9/7 transform")
  if reduce > tc.params.levels then
    throw (.unsupported Assemble.loc "resolution reduction exceeds tile-component levels")
  L.check Assemble.loc .decompLevels tc.params.levels
  let r := Assemble.reduceRect tc.rect reduce
  if r.x1 < r.x0 ∨ r.y1 < r.y0 then throw (.malformed Assemble.loc "inverted component rectangle")
  let nl := tc.params.levels - reduce
  let attempt ← (if allowCompact then tryCompact L data tc depth F reduce ps else pure none)
  if let some q := attempt then return q
  let bands ← WideAssembly.tileComp L data tc depth F reduce ps
  let q ← WideDWT97.idwt97 L bands nl
  return .wide ⟨q, F⟩

/-- Fill a compact plane backwards, stopping before any out-of-range row result is stored. -/
def packRows {N : Nat} (f : Nat → Int) (n : Nat) (hn : n ≤ N) (p : DWT53.Buf N) :
    Option (DWT53.Buf N) :=
  match n with
  | 0 => some p
  | k + 1 =>
    let z := f k
    let v := z.toInt32
    if v.toInt = z then packRows f k (Nat.le_of_lt hn) (p.set k v hn) else none

/-- Materialise an ICT channel only when all its rounded fixed-point values fit Int32. -/
def pack (r : Rect) (F : Nat) (f : Nat → Int) : Option Spatial := do
  let q ← packRows f (rectArea r) (Nat.le_refl _) ⟨Plane.zero r.width r.height, rfl⟩
  if h : q.val.width = r.width ∧ q.val.height = r.height then
    return .compact r F q.val h.1 h.2
  none

/-- Fixed-point input for a decimal ICT row, indexed in the local raster. -/
@[inline] def Spatial.fixed (p : Spatial) (j : Nat) : Int :=
  (p.source.get? j).getD 0

/-- Evaluate the decimal G.3 rows directly on three compact rasters. -/
def compactICT (y cb cr : Spatial) : Option (Spatial × Spatial × Spatial) := do
  let .compact .. := y | none
  let .compact .. := cb | none
  let .compact .. := cr | none
  let r ← pack y.rect y.bits fun i => WideICT.red (y.fixed i) (cr.fixed i)
  let g ← pack cb.rect y.bits fun i => WideICT.green (y.fixed i) (cb.fixed i) (cr.fixed i)
  let b ← pack cr.rect y.bits fun i => WideICT.blue (y.fixed i) (cb.fixed i)
  return (r,g,b)

/-! ### Fixed-width compact ICT (task 8.2e)

`compactICT` is the definition the C8/C9 proofs unfold: it evaluates each decimal row in
arbitrary-precision `Int` and reads every input through `NativeOutput.Source.get?`. On the
DCI and Kodak benchmarks the row numerators exceed the small-integer range, so every sample
allocated GMP integers. `compactICTFast` makes one fused pass over the three compact rasters
with direct `Plane.get` reads (bounds proved from the equal component areas) and the `Int64`
rows `WideICT.red64`/`green64`/`blue64`. `compactICT_eq_fast` proves the two equal on every
input, including the `none` (Int32 overflow) outcome, and `@[csimp]` swaps it into compiled
code. Unequal component areas, never produced by `ict`, fall back to the reference. -/

/-- One fused backwards pass over three compact rasters: cell `k < n` of each output receives
the rounded red, green or blue row of the inputs' cell `k`; `none` as soon as one rounded row
leaves the `Int32` range. -/
def ictRows {A B C : Nat} (y cb cr : Plane) (n : Nat) (hy : n ≤ y.width * y.height)
    (hb : n ≤ cb.width * cb.height) (hc : n ≤ cr.width * cr.height)
    (ha : n ≤ A) (hb' : n ≤ B) (hc' : n ≤ C)
    (pr : DWT53.Buf A) (pg : DWT53.Buf B) (pb : DWT53.Buf C) :
    Option (DWT53.Buf A × DWT53.Buf B × DWT53.Buf C) :=
  match n with
  | 0 => some (pr, pg, pb)
  | k + 1 =>
    let a := y.get k (by omega)
    let b := cb.get k (by omega)
    let c := cr.get k (by omega)
    let zr := WideICT.red64 a c
    let zg := WideICT.green64 a b c
    let zb := WideICT.blue64 a b
    let vr := zr.toInt32
    let vg := zg.toInt32
    let vb := zb.toInt32
    if vr.toInt64 == zr && vg.toInt64 == zg && vb.toInt64 == zb then
      ictRows y cb cr k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (pr.set k vr (by omega)) (pg.set k vg (by omega)) (pb.set k vb (by omega))
    else none

/-- The compact channel of a filled buffer, exactly as `pack` builds it. -/
@[inline] def finish {N : Nat} (r : Rect) (F : Nat) (q : DWT53.Buf N) : Option Spatial :=
  if h : q.val.width = r.width ∧ q.val.height = r.height then
    some (.compact r F q.val h.1 h.2)
  else none

/-- `compactICT` with `Int64` rows and direct plane reads (equal by `compactICT_eq_fast`). -/
def compactICTFast (y cb cr : Spatial) : Option (Spatial × Spatial × Spatial) :=
  match y, cb, cr with
  | .compact ry fy py hwy hhy, .compact rb _ pb hwb hhb, .compact rc _ pc hwc hhc =>
    if h : rectArea rb = rectArea ry ∧ rectArea rc = rectArea ry then
      match ictRows (A := rectArea ry) (B := rectArea rb) (C := rectArea rc) py pb pc
          (rectArea ry) (by rw [hwy, hhy]; exact Nat.le_refl _)
          (by rw [hwb, hhb]; exact Nat.le_of_eq h.1.symm)
          (by rw [hwc, hhc]; exact Nat.le_of_eq h.2.symm)
          (Nat.le_refl _) (Nat.le_of_eq h.1.symm) (Nat.le_of_eq h.2.symm)
          ⟨Plane.zero ry.width ry.height, rfl⟩ ⟨Plane.zero rb.width rb.height, rfl⟩
          ⟨Plane.zero rc.width rc.height, rfl⟩ with
      | none => none
      | some (qr, qg, qb) => do
        let r ← finish ry fy qr
        let g ← finish rb fy qg
        let b ← finish rc fy qb
        return (r, g, b)
    else compactICT y cb cr
  | _, _, _ => none

/-- `packRows` only depends on its count, not on the bound's proof term. -/
private theorem packRows_congr {N : Nat} (f : Nat → Int) {n m : Nat} (e : n = m) (hn : n ≤ N)
    (hm : m ≤ N) (p : DWT53.Buf N) : packRows f n hn p = packRows f m hm p := by
  subst e; rfl

/-- `pack` is `packRows` followed by `finish`. -/
private theorem pack_eq (r : Rect) (F : Nat) (f : Nat → Int) :
    pack r F f = (packRows f (rectArea r) (Nat.le_refl _) ⟨Plane.zero r.width r.height, rfl⟩).bind
      (finish r F) := by
  unfold pack finish
  cases packRows f (rectArea r) (Nat.le_refl _) ⟨Plane.zero r.width r.height, rfl⟩ <;> rfl

/-- A rounded `Int64` row stored through `Int.toInt32` is the same `Int32` and passes the same
range test. -/
private theorem narrow_eq (z : Int64) :
    z.toInt.toInt32 = z.toInt32 ∧ ((z.toInt32.toInt = z.toInt) ↔ (z.toInt32.toInt64 == z) = true) := by
  have e : z.toInt.toInt32 = z.toInt32 := by
    apply Int32.toInt_inj.mp; simp
  refine ⟨e, ?_⟩
  rw [beq_iff_eq, ← Int64.toInt_inj, Int32.toInt_toInt64]

/-- The fused pass is the three sequential `packRows` fills (`none` if any of them fails),
whenever each row function agrees with its `Int64` row on the cells visited. -/
private theorem ictRows_eq {A B C : Nat} (y cb cr : Plane) (fr fg fb : Nat → Int) (n : Nat)
    (hy : n ≤ y.width * y.height) (hb : n ≤ cb.width * cb.height) (hc : n ≤ cr.width * cr.height)
    (ha : n ≤ A) (hb' : n ≤ B) (hc' : n ≤ C)
    (er : ∀ i (h1 : i < y.width * y.height) (h3 : i < cr.width * cr.height), i < n →
      fr i = (WideICT.red64 (y.get i h1) (cr.get i h3)).toInt)
    (eg : ∀ i (h1 : i < y.width * y.height) (h2 : i < cb.width * cb.height)
      (h3 : i < cr.width * cr.height), i < n →
      fg i = (WideICT.green64 (y.get i h1) (cb.get i h2) (cr.get i h3)).toInt)
    (eb : ∀ i (h1 : i < y.width * y.height) (h2 : i < cb.width * cb.height), i < n →
      fb i = (WideICT.blue64 (y.get i h1) (cb.get i h2)).toInt)
    (pr : DWT53.Buf A) (pg : DWT53.Buf B) (pb : DWT53.Buf C) :
    ictRows y cb cr n hy hb hc ha hb' hc' pr pg pb =
      (packRows fr n ha pr).bind fun a => (packRows fg n hb' pg).bind fun b =>
        (packRows fb n hc' pb).bind fun c => some (a, b, c) := by
  induction n generalizing pr pg pb with
  | zero => rfl
  | succ k ih =>
    unfold ictRows packRows
    dsimp only
    rw [er k (by omega) (by omega) (by omega), eg k (by omega) (by omega) (by omega) (by omega),
      eb k (by omega) (by omega) (by omega)]
    have ih' := fun pr pg pb => ih (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i h1 h3 hi => er i h1 h3 (by omega)) (fun i h1 h2 h3 hi => eg i h1 h2 h3 (by omega))
      (fun i h1 h2 hi => eb i h1 h2 (by omega)) pr pg pb
    generalize WideICT.red64 (y.get k _) (cr.get k _) = zr
    generalize WideICT.green64 (y.get k _) (cb.get k _) (cr.get k _) = zg
    generalize WideICT.blue64 (y.get k _) (cb.get k _) = zb
    obtain ⟨r1, r2⟩ := narrow_eq zr
    obtain ⟨g1, g2⟩ := narrow_eq zg
    obtain ⟨b1, b2⟩ := narrow_eq zb
    simp only [r1, g1, b1]
    generalize zr.toInt32 = vr at r2 ⊢
    generalize zg.toInt32 = vg at g2 ⊢
    generalize zb.toInt32 = vb at b2 ⊢
    by_cases hr : (vr.toInt64 == zr) = true
    · by_cases hg : (vg.toInt64 == zg) = true
      · by_cases hb2 : (vb.toInt64 == zb) = true
        · simp only [hr, hg, hb2, eq_true (r2.mpr hr), eq_true (g2.mpr hg), eq_true (b2.mpr hb2),
            Bool.and_self, ↓reduceIte]
          exact ih' _ _ _
        · simp only [hr, hg, hb2, eq_true (r2.mpr hr), eq_true (g2.mpr hg), eq_false (mt b2.mp hb2),
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
          cases packRows fr k _ _ <;> cases packRows fg k _ _ <;> rfl
      · simp only [hr, hg, eq_true (r2.mpr hr), eq_false (mt g2.mp hg), Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
        cases packRows fr k _ _ <;> rfl
    · simp only [hr, eq_false (mt r2.mp hr), Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.bind_none]

/-- A compact spatial plane's fixed-point read is the direct cell read. -/
private theorem compact_fixed_get (r : Rect) (F : Nat) (q : Plane) (hw : q.width = r.width)
    (hh : q.height = r.height) (i : Nat) (h : i < q.width * q.height) :
    (Spatial.compact r F q hw hh).fixed i = (q.get i h).toInt := by
  show ((NativeOutput.Source.plane q).get? i).getD 0 = _
  unfold NativeOutput.Source.get?
  rw [dite_eq_left_of_eq_true (eq_true (show i < (NativeOutput.Source.plane q).width *
    (NativeOutput.Source.plane q).height from h)), Option.getD_some, NativeOutput.Source.read.eq_1]

/-- The fixed-width compact ICT equals `compactICT` on every input, overflow included. -/
@[csimp] theorem compactICT_eq_fast : @compactICT = @compactICTFast := by
  funext y cb cr
  cases y with
  | wide => rfl
  | compact ry fy py hwy hhy =>
  cases cb with
  | wide => rfl
  | compact rb fb pb hwb hhb =>
  cases cr with
  | wide => rfl
  | compact rc fc pc hwc hhc =>
  simp only [compactICTFast]
  by_cases h : rectArea rb = rectArea ry ∧ rectArea rc = rectArea ry
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    rw [ictRows_eq (A := rectArea ry) (B := rectArea rb) (C := rectArea rc) py pb pc
      (fun i => WideICT.red ((Spatial.compact ry fy py hwy hhy).fixed i)
        ((Spatial.compact rc fc pc hwc hhc).fixed i))
      (fun i => WideICT.green ((Spatial.compact ry fy py hwy hhy).fixed i)
        ((Spatial.compact rb fb pb hwb hhb).fixed i) ((Spatial.compact rc fc pc hwc hhc).fixed i))
      (fun i => WideICT.blue ((Spatial.compact ry fy py hwy hhy).fixed i)
        ((Spatial.compact rb fb pb hwb hhb).fixed i))]
    rotate_left
    · intro i h1 h3 _
      simp only [compact_fixed_get _ _ _ _ _ i h1, compact_fixed_get _ _ _ _ _ i h3,
        WideICT.red64_toInt]
    · intro i h1 h2 h3 _
      simp only [compact_fixed_get _ _ _ _ _ i h1, compact_fixed_get _ _ _ _ _ i h2,
        compact_fixed_get _ _ _ _ _ i h3, WideICT.green64_toInt]
    · intro i h1 h2 _
      simp only [compact_fixed_get _ _ _ _ _ i h1, compact_fixed_get _ _ _ _ _ i h2,
        WideICT.blue64_toInt]
    unfold compactICT
    simp only [pack_eq, Spatial.rect, Spatial.bits]
    rw [packRows_congr _ h.1 (Nat.le_refl _) (Nat.le_of_eq h.1.symm),
      packRows_congr _ h.2 (Nat.le_refl _) (Nat.le_of_eq h.2.symm)]
    generalize packRows _ (rectArea ry) _ _ = R
    generalize packRows _ (rectArea ry) _ _ = G
    generalize packRows _ (rectArea ry) _ _ = Bl
    cases R with
    | none => rfl
    | some a =>
      cases G with
      | none =>
        show ((finish ry fy a).bind fun r => (none : Option Spatial).bind fun g => _) = none
        cases finish ry fy a <;> rfl
      | some b =>
        cases Bl with
        | none =>
          show ((finish ry fy a).bind fun r => (finish rb fy b).bind fun g =>
            (none : Option Spatial).bind fun bl => _) = none
          cases finish ry fy a <;> cases finish rb fy b <;> rfl
        | some c => rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Dispatch the ICT after verifying its three grids and scales. On overflow, the wide
matrix reads the retained pre-colour inputs of all three participating components. -/
def ict (L : Limits) (y cb cr : Spatial) : Except Error (Spatial × Spatial × Spatial) := do
  L.check (.at .mct) .workSamples (rectArea y.rect + rectArea cb.rect + rectArea cr.rect)
  if WideReversible.SameShape y.rect cb.rect cr.rect ∧ WideICT.Ordered y.rect ∧
      WideICT.Ordered cb.rect ∧ WideICT.Ordered cr.rect ∧ cb.bits = y.bits ∧ cr.bits = y.bits then
    match compactICT y cb cr with
    | some out => return out
    | none =>
      let (r,g,b) ← WideICT.ictInverse L y.toWide cb.toWide cr.toWide
      return (.wide r, .wide g, .wide b)
  else throw (.malformed (.at .mct) "incompatible ICT component grids or fractional bits")

/-- Prepare post-MCT sources for a tile. Channels after the first three pass through at
their own precision, as do all channels when there is no MCT. -/
def sources (L : Limits) (mct : Bool) (ps : Array Spatial) : Except Error (Array NativeOutput.Source) := do
  if !mct then return ps.map Spatial.source
  let some y := ps[0]? | throw (.malformed (.at .mct) "missing ICT luma")
  let some cb := ps[1]? | throw (.malformed (.at .mct) "missing ICT blue chroma")
  let some cr := ps[2]? | throw (.malformed (.at .mct) "missing ICT red chroma")
  let (r,g,b) ← ict L y cb cr
  return (((ps.map Spatial.source).setIfInBounds 0 r.source).setIfInBounds 1 g.source).setIfInBounds 2 b.source

/-- Irreversible tile-loop entry point, using each component's reduced level count and
the binary precision expected by `NativeOutput.writeTile`. For a tile with mixed wavelet
kernels the caller can dispatch each component separately before the colour stage. -/
def tile (L : Limits) (data : ByteArray) (siz : Marker.SIZ) (g : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (reduce : Nat) (allowCompact : Bool := true) :
    Except Error (Array NativeOutput.Source) := do
  L.check Assemble.loc .decompLevels reduce
  let mct := coding.mctApplies siz
  L.check Assemble.loc .workSamples (g.comps.foldl (fun n tc =>
    n + rectArea (Assemble.reduceRect tc.rect reduce)) 0)
  let ps ← g.comps.mapFinIdxM fun c tc _ =>
    component L data tc (siz.components.getD c default).depth.toNat
      (Assemble.fracBitsOf siz mct c) reduce ((store.map (·.comps.getD c #[])).getD #[]) allowCompact
  sources L mct ps

end JPEG2000.IrreversibleDispatch
