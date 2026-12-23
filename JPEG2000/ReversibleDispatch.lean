import JPEG2000.NativeOutput
import JPEG2000.WideAssembly
import JPEG2000.WideReversible
import JPEG2000.WideLift53
import JPEG2000.WideICT

/-!
# Reversible tile reconstruction (Plan.md §§4, 5.1, 5.4, 7; T.800 Annexes B, D, E, F, G)

Keep the ordinary packed raster when coefficient reconstruction and lifting both succeed at
its precision. On a precision miss, reconstruct from the original packet ranges. Compiled code then
lifts and transforms colours in 64-bit cells where the samples fit (`wideSourceFast`, `viewsFast`,
task 9.19).
-/

namespace JPEG2000.ReversibleDispatch

open Bytes Header Tier2.Geometry Tier2.Packet NativeOutput

/-- Validate original ranges before compact Tier-1 gathers the pieces and checks the
actual block's coded-plane count. -/
def checkedBlock (data : ByteArray) (p : CompParams) (r : Nat) (b : Band) (cb : CodeBlock) :
    Except Error Tier1.CodeBlockOut :=
  if cb.segments.all (fun s => s.ranges.all (fun rg => rg.offset + rg.length ≤ data.size)) then
    Assemble.decodeBlock data p r b cb
  else .error (.malformed Tier1.tier1Loc "code-block data range outside the buffer")

/-- Run the packed coefficient loop and checked lifting. Either dequantisation saturation
or lifting overflow requests a wider reconstruction. -/
def narrow (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (precs : Array (Array PrecinctOut)) : Except Error (Option Plane × Nat) := do
  let p := tc.params
  if reduce > p.levels then
    throw (.unsupported Assemble.loc
      s!"resolution reduction {reduce} exceeds the {p.levels} decomposition levels of a tile-component")
  let nl := p.levels - reduce
  let rect := Assemble.reduceRect tc.rect reduce
  let plane ← Plane.zeroChecked L Assemble.loc rect.width rect.height
  let (pl, sat) ← WideAssembly.visitDecoded L nl precs (plane, 0) (checkedBlock data p)
      fun (dst, sat) r b cb o => do
    let q := Spec.Quant.bandQuant p depth r b
    let (pl, ok) ← Quant.dequantBlock dst rect nl r b cb.geom.rect q F o
    return (pl, if ok then sat else sat+1)
  return (if sat = 0 then DWT53.idwt53Fast pl rect nl else none, sat)

/-- Borrow the wide spatial array on its reduced rectangle. -/
def wideSource (L : Limits) (p : WideQuant.Plane) (nl : Nat) : Except Error Source := do
  let q ← WideReversible.idwt53 L p.rect nl p.samples.toArray
  if h : q.size = p.rect.width * p.rect.height then
    return .exact p.rect.width p.rect.height (fun i => q[i.val]'(by rw [h]; exact i.isLt))
  else throw (.malformed DWT53.loc "invalid spatial raster size")

/-! ### Fixed-width wide lifting (task 9.19)

`wideSourceFast` runs the lifting of `wideSource` in the 64-bit cells of `WideLift53`, and the
source it returns converts a cell when it is read. Outside the range of the cells it calls the
reference. `wideSource_eq_fast` proves the two equal on every input, errors included. -/

/-- `wideSource` in 64-bit cells where they suffice (equal by `wideSource_eq_fast`). -/
def wideSourceFast (L : Limits) (p : WideQuant.Plane) (nl : Nat) : Except Error Source := do
  L.check DWT53.loc .decompLevels nl
  L.check DWT53.loc .workSamples (p.rect.width * p.rect.height)
  if p.rect.x0 ≤ p.rect.x1 ∧ p.rect.y0 ≤ p.rect.y1 ∧ nl ≠ 0 then
    match WideLift53.synth53 p.samples.toArray p.rect.width p.rect nl with
    | some a => return .exact p.rect.width p.rect.height (fun i => WideLift.decode (a.getD i.val 0))
    | none => wideSource L p nl
  else wideSource L p nl

/-- The compiled decoder runs `wideSourceFast`; proofs about `wideSource` are unchanged. -/
@[csimp] theorem wideSource_eq_fast : @wideSource = @wideSourceFast := by
  funext L p nl
  unfold wideSourceFast
  by_cases ord : p.rect.x0 ≤ p.rect.x1 ∧ p.rect.y0 ≤ p.rect.y1 ∧ nl ≠ 0
  · rw [ite_eq_left ord]
    split
    · rename_i a ha
      have S := WideLift53.synth53_spec ha
      have fit : WideReversible.Fits p.rect p.samples.toArray :=
        ⟨ord.1, ord.2.1, p.samples.size_toArray⟩
      unfold wideSource WideReversible.idwt53
      cases L.check DWT53.loc .decompLevels nl with
      | error => rfl
      | ok =>
      cases L.check DWT53.loc .workSamples (p.rect.width * p.rect.height) with
      | error => rfl
      | ok =>
      have he : p.samples.toArray.isEmpty = true → p.rect.width * p.rect.height = 0 := fun h => by
        rw [← fit.2.2, Array.isEmpty_iff.mp h]; rfl
      have size : (if nl = 0 ∨ p.samples.toArray.isEmpty then p.samples.toArray else
          WideReversible.synthesize p.samples.toArray p.rect.width p.rect nl).size =
          p.rect.width * p.rect.height := by
        split
        · exact fit.2.2
        · exact WideLift53.synthesize_size ..
      simp only [bind, Except.bind, pure, Except.pure, fit, ↓reduceIte, size, ↓reduceDIte]
      congr 2
      funext i
      have hi := i.isLt
      rw [S.2 i.val hi, ← Array.getElem_eq_getD (h := by rw [WideLift53.synthesize_size]; exact hi)]
      congr 1
      rw [ite_eq_right]
      rintro (h | h)
      · exact ord.2.2 h
      · have := he h; omega
    · unfold wideSource WideReversible.idwt53
      cases L.check DWT53.loc .decompLevels nl <;>
        cases L.check DWT53.loc .workSamples (p.rect.width * p.rect.height) <;> rfl
  · rw [ite_eq_right ord]
    unfold wideSource WideReversible.idwt53
    cases L.check DWT53.loc .decompLevels nl <;>
      cases L.check DWT53.loc .workSamples (p.rect.width * p.rect.height) <;> rfl

/-- Admit the compact attempt at an ordered reduced rectangle and within the level budget.
Otherwise leave error reporting to wide assembly, which validates the original inputs in order. -/
def compactPlane? (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (precs : Array (Array PrecinctOut)) : Option Plane := do
  guard (reduce ≤ tc.params.levels && tc.params.levels ≤ L.maxDecompLevels)
  let r := Assemble.reduceRect tc.rect reduce
  guard (r.x0 ≤ r.x1 && r.y0 ≤ r.y1)
  let (p, _) ← (narrow L data tc depth F reduce precs).toOption
  p

/-- Reconstruct a reversible component before G.1. A failed compact attempt goes back
to the original packet store so wide Tier-1 and dequantisation retain their validation. -/
def tileComp (L : Limits) (data : ByteArray) (tc : TileCompGeom) (depth F reduce : Nat)
    (precs : Array (Array PrecinctOut)) : Except Error Source := do
  if tc.params.transform != .reversible53 then
    throw (.malformed Assemble.loc "expected a reversible tile-component")
  match compactPlane? L data tc depth F reduce precs with
  | some p => return .plane p
  | none =>
    let p ← WideAssembly.tileComp L data tc depth F reduce precs
    wideSource L p (tc.params.levels - reduce)

/-- Parsed-layout entry point for the tile loop. A missing tile supplies zero bands. -/
def component (L : Limits) (data : ByteArray) (siz : Marker.SIZ) (g : Progression.Layout)
    (coding : Coding) (store : Option TileCodeBlocks) (c : Fin g.numComps) (reduce : Nat) :
    Except Error Source :=
  let precs := match store with
    | some tile => tile.comps.getD c #[]
    | none => #[]
  tileComp L data (g.comp c) (siz.components.getD c default).depth.toNat
    (Assemble.fracBitsOf siz (coding.mctApplies siz) c) reduce precs

/-- G-6/G-7 at a common row-major position in the three centred spatial sources. -/
@[inline] def rgbAt (y cb cr : Source) (i : Nat) : Int × Int × Int :=
  Spec.MCT.rctInv ((y.get? i).getD 0, (cb.get? i).getD 0, (cr.get? i).getD 0)

/-- Test a reconstructed colour triple against the packed cell interval. -/
def fitsRGB (rgb : Int × Int × Int) : Bool :=
  let fits := fun z : Int => decide (-2147483648 ≤ z ∧ z ≤ 2147483647)
  fits rgb.1 && fits rgb.2.1 && fits rgb.2.2

/-- Scan compact spatial planes for RGB overflow before the in-place transform. -/
def colourFits (y cb cr : Source) : Nat → Bool
  | 0 => true
  | n + 1 => fitsRGB (rgbAt y cb cr n) && colourFits y cb cr n

/-! ### Fixed-width eligibility scan (task 8.2j)

`colourFits` is the definition the C7/C9 proofs unfold: it reads each cell through
`Source.get?` and evaluates G-6/G-7 in `Int`. On three packed planes the compiled scan
`fitsCells` keeps one `USize` byte offset and evaluates the same rows in `Int64`
(`MCT.rctFits`). `colourFits_eq_fast` proves both answers equal, so an overflowing triple still
selects the exact views. -/

/-- Whether every triple from byte offset `o` to the common end `e` passes `MCT.rctFits`. -/
def fitsCells (e : USize) (a b c : ByteArray) (o : USize) (hz : e.toNat < USize.size)
    (ha : e.toNat ≤ a.size) (hb : e.toNat ≤ b.size) (hc : e.toNat ≤ c.size)
    (za : a.size < USize.size) (zb : b.size < USize.size) (zc : c.size < USize.size)
    (h4 : e.toNat % 4 = 0) (o4 : o.toNat % 4 = 0) : Bool :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ e.toNat := by have := USize.lt_iff_toNat_lt.mp lt; omega
    if MCT.rctFits (loadCell a o (Nat.le_trans h ha) za) (loadCell b o (Nat.le_trans h hb) zb)
        (loadCell c o (Nat.le_trans h hc) zc) then
      fitsCells e a b c (o + 4) hz ha hb hc za zb zc h4 (by rw [offset_next h hz]; omega)
    else false
  else true
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hz]; omega

/-- The first `n` cells of three packed planes, scanned by `fitsCells` when each plane has less
than 4 GiB and at least `n` cells. -/
def colourFitsFast (y cb cr : Source) (n : Nat) : Bool :=
  match y, cb, cr with
  | .plane a, .plane b, .plane c =>
    if h : (a.data.size ≤ 4294967295 ∧ b.data.size ≤ 4294967295 ∧ c.data.size ≤ 4294967295) ∧
        4 * n ≤ a.data.size ∧ 4 * n ≤ b.data.size ∧ 4 * n ≤ c.data.size then
      have e : (4 * n).toUSize.toNat = 4 * n :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 (addressable h.1.1))
      fitsCells (4 * n).toUSize a.data b.data c.data 0 (USize.toNat_lt_size _)
        (Nat.le_trans (Nat.le_of_eq e) h.2.1) (Nat.le_trans (Nat.le_of_eq e) h.2.2.1)
        (Nat.le_trans (Nat.le_of_eq e) h.2.2.2)
        (addressable h.1.1) (addressable h.1.2.1) (addressable h.1.2.2) (by omega) (by simp)
    else colourFits (.plane a) (.plane b) (.plane c) n
  | y, cb, cr => colourFits y cb cr n

/-- A bounded scan holds exactly when each of its cells fits. -/
private theorem colourFits_iff (y cb cr : Source) (n : Nat) :
    colourFits y cb cr n = true ↔ ∀ j, j < n → fitsRGB (rgbAt y cb cr j) = true := by
  induction n with
  | zero => simp [colourFits]
  | succ n ih =>
    rw [colourFits, Bool.and_eq_true, ih]
    constructor
    · intro ⟨last, rest⟩ j hj
      by_cases e : j = n
      · exact e ▸ last
      · exact rest j (by omega)
    · exact fun h => ⟨h n (by omega), fun j hj => h j (by omega)⟩

/-- `MCT.rctFits` is `fitsRGB` on the exact inverse RCT. -/
private theorem rctFits_rgb (y0 y1 y2 : Int32) :
    fitsRGB (Spec.MCT.rctInv (y0.toInt, y1.toInt, y2.toInt)) = MCT.rctFits y0 y1 y2 :=
  (MCT.rctFits_eq y0 y1 y2).symm

/-- The `Int64` test at a cell of three packed planes is the exact test. -/
private theorem rctFits_cell (a b c : Plane) (i : Nat) (ha : i < a.width * a.height)
    (hb : i < b.width * b.height) (hc : i < c.width * c.height) :
    MCT.rctFits (a.get i ha) (b.get i hb) (c.get i hc) =
      fitsRGB (rgbAt (.plane a) (.plane b) (.plane c) i) := by
  have read (p : Plane) (h : i < p.width * p.height) :
      (Source.plane p).get? i = some (p.get i h).toInt := by
    unfold Source.get?
    rw [dite_eq_left_of_eq_true (eq_true (show i < (Source.plane p).width *
      (Source.plane p).height from h)), Source.read.eq_1]
  have e : rgbAt (.plane a) (.plane b) (.plane c) i =
      Spec.MCT.rctInv ((a.get i ha).toInt, (b.get i hb).toInt, (c.get i hc).toInt) := by
    unfold rgbAt
    rw [read a ha, read b hb, read c hc, Option.getD_some, Option.getD_some, Option.getD_some]
  rw [e, rctFits_rgb]

/-- `fitsCells` from cell `i` tests every later cell. -/
private theorem fitsCells_iff (a b c : Plane) (n i : Nat) (e o : USize) (he : e.toNat = 4 * n)
    (ho : o.toNat = 4 * i) (hz ha hb hc za zb zc h4 o4) :
    fitsCells e a.data b.data c.data o hz ha hb hc za zb zc h4 o4 = true ↔
      ∀ j, i ≤ j → j < n → fitsRGB (rgbAt (.plane a) (.plane b) (.plane c) j) = true := by
  unfold fitsCells
  have sa := a.size_eq; have sb := b.size_eq; have sc := c.size_eq
  by_cases hi : i < n
  · have lt : o < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have h : o.toNat + 4 ≤ e.toNat := by omega
    rw [dite_eq_left_of_eq_true (eq_true lt)]
    dsimp only
    rw [load_eq_get a i (by omega) o ho,
      load_eq_get b i (by omega) o ho, load_eq_get c i (by omega) o ho, rctFits_cell]
    by_cases hf : fitsRGB (rgbAt (.plane a) (.plane b) (.plane c) i) = true
    · rw [ite_eq_left hf, fitsCells_iff a b c n (i + 1) e (o + 4) he
        (by rw [offset_next h hz]; omega)]
      constructor
      · intro r j h1 h2
        by_cases ej : i = j
        · exact ej ▸ hf
        · exact r j (by omega) h2
      · exact fun r j h1 h2 => r j (by omega) h2
    · rw [ite_eq_right hf]
      exact ⟨fun h => (Bool.false_ne_true h).elim, fun r => (hf (r i (Nat.le_refl _) hi)).elim⟩
  · have lt : ¬ o < e := fun c => by have := USize.lt_iff_toNat_lt.mp c; omega
    rw [dite_eq_right_of_eq_false (eq_false lt)]
    exact ⟨fun _ j h1 h2 => by omega, fun _ => rfl⟩
termination_by n - i

/-- The compiled dispatcher runs `colourFitsFast`; every proof about `colourFits` applies
unchanged, the refusal of an overflowing triple included. -/
@[csimp] theorem colourFits_eq_fast : @colourFits = @colourFitsFast := by
  funext y cb cr n
  unfold colourFitsFast
  split
  · split
    · rename_i h
      rw [Bool.eq_iff_iff, colourFits_iff, fitsCells_iff _ _ _ n 0 _ _
        (USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 (addressable h.1.1))) (by simp)]
      exact ⟨fun r j _ hj => r j hj, fun r j hj => r j (Nat.zero_le _) hj⟩
    · rfl
  · rfl

/-- Borrow the spatial rasters through three centred RGB accessors. -/
def views (y cb cr : Source) : Source × Source × Source :=
  let atIdx := rgbAt y cb cr
  (.exact y.width y.height (fun i => (atIdx i).1),
   .exact cb.width cb.height (fun i => (atIdx i).2.1),
   .exact cr.width cr.height (fun i => (atIdx i).2.2))

/-! ### Fixed-width wide colour (task 9.19)

A read of `views` evaluates G-6/G-7 for all three colours, so writing the image evaluates them
three times per pixel, in arbitrary precision. `viewsFast` evaluates them once per pixel in 64-bit
cells, when every sample lies in `[-2^59, 2^59]`. -/

/-- Checked read of a centred cell, zero outside the raster (`cellAt_eq`). -/
@[inline] def cellAt (s : Source) (i : Nat) : Int :=
  match s with
  | .plane p => if h : i < p.width * p.height then (p.get i h).toInt else 0
  | .exact w h f => if hi : i < w * h then f ⟨i, hi⟩ else 0

private theorem cellAt_eq (s : Source) (i : Nat) : cellAt s i = (s.get? i).getD 0 := by
  unfold Source.get?
  cases s with
  | plane p =>
    by_cases h : i < p.width * p.height
    · rw [dite_eq_left_of_eq_true (eq_true (show i < (Source.plane p).width *
        (Source.plane p).height from h)), Option.getD_some, Source.read.eq_1]
      exact dite_eq_left_of_eq_true (eq_true h)
    · rw [dite_eq_right_of_eq_false (eq_false (show ¬ i < (Source.plane p).width *
        (Source.plane p).height from h)), Option.getD_none]
      exact dite_eq_right_of_eq_false (eq_false h)
  | exact w hh f =>
    by_cases h : i < w * hh
    · rw [dite_eq_left_of_eq_true (eq_true (show i < (Source.exact w hh f).width *
        (Source.exact w hh f).height from h)), Option.getD_some, Source.read.eq_2]
      exact dite_eq_left_of_eq_true (eq_true h)
    · rw [dite_eq_right_of_eq_false (eq_false (show ¬ i < (Source.exact w hh f).width *
        (Source.exact w hh f).height from h)), Option.getD_none]
      exact dite_eq_right_of_eq_false (eq_false h)

/-- Appends the cells of the colours at positions `i, i + 1, …` (`n` of them); `none` when a sample
lies outside `[lo, hi]`. -/
def colourCells (lo hi : Int) (y cb cr : Source) : Nat → Nat → Array Nat → Array Nat → Array Nat →
    Option (Array Nat × Array Nat × Array Nat)
  | 0, _, r, g, b => some (r, g, b)
  | n + 1, i, r, g, b =>
    let p := cellAt y i
    let q := cellAt cb i
    let s := cellAt cr i
    if WideICT.within lo hi p && WideICT.within lo hi q && WideICT.within lo hi s then
      let q := WideWord.toWord q + 4611686018427387904
      let s := WideWord.toWord s + 4611686018427387904
      let v := WideWord.toWord p + 6917529027641081856 - (q + s) / 4
      colourCells lo hi y cb cr n (i + 1) (r.push (s + v - 4611686018427387904).toNat)
        (g.push v.toNat) (b.push (q + v - 4611686018427387904).toNat)
    else none

/-- `views` on materialised 64-bit cells where they suffice (equal by `views_eq_fast`). -/
def viewsFast (y cb cr : Source) : Source × Source × Source :=
  let n := y.width * y.height
  if cb.width * cb.height = n ∧ cr.width * cr.height = n then
    match colourCells (-576460752303423488) 576460752303423488 y cb cr n 0 (Array.mkEmpty n)
        (Array.mkEmpty n) (Array.mkEmpty n) with
    | some (r, g, b) =>
      (.exact y.width y.height (fun i => WideLift.decode (r.getD i 0)),
       .exact cb.width cb.height (fun i => WideLift.decode (g.getD i 0)),
       .exact cr.width cr.height (fun i => WideLift.decode (b.getD i 0)))
    | none => views y cb cr
  else views y cb cr

/-- `a` holds the samples `f 0, f 1, …` in its cells, up to its size `n`. -/
private def Filled (a : Array Nat) (n : Nat) (f : Nat → Int) : Prop :=
  a.size = n ∧ ∀ i, i < n → WideLift.decode (a.getD i 0) = f i

private theorem Filled.push {a : Array Nat} {n v : Nat} {f : Nat → Int} (h : Filled a n f)
    (e : WideLift.decode v = f n) : Filled (a.push v) (n + 1) f := by
  refine ⟨by rw [Array.size_push, h.1], fun i hi => ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, h.1]
  by_cases c : i = n
  · rw [ite_eq_left c, c]; exact e
  · rw [ite_eq_right c, ← Array.getD_eq_getD_getElem?]; exact h.2 i (by omega)

private theorem rct_words {p q s : Int} (hp : -576460752303423488 ≤ p ∧ p ≤ 576460752303423488)
    (hq : -576460752303423488 ≤ q ∧ q ≤ 576460752303423488)
    (hs : -576460752303423488 ≤ s ∧ s ≤ 576460752303423488) :
    let q' := WideWord.toWord q + 4611686018427387904
    let s' := WideWord.toWord s + 4611686018427387904
    let v := WideWord.toWord p + 6917529027641081856 - (q' + s') / 4
    WideLift.decode (s' + v - 4611686018427387904).toNat = s + (p - (s + q) / 4) ∧
    WideLift.decode v.toNat = p - (s + q) / 4 ∧
    WideLift.decode (q' + v - 4611686018427387904).toNat = q + (p - (s + q) / 4) := by
  have tp := WideWord.toWord_toNat p
  have tq := WideWord.toWord_toNat q
  have ts := WideWord.toWord_toNat s
  dsimp only
  have eq : ((WideWord.toWord q + 4611686018427387904).toNat : Int) = q + 4611686018427387904 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have es : ((WideWord.toWord s + 4611686018427387904).toNat : Int) = s + 4611686018427387904 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  generalize WideWord.toWord q + 4611686018427387904 = Q at eq ⊢
  generalize WideWord.toWord s + 4611686018427387904 = S at es ⊢
  have ev : ((WideWord.toWord p + 6917529027641081856 - (Q + S) / 4).toNat : Int) =
      p - (s + q) / 4 + 4611686018427387904 := by
    simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  generalize WideWord.toWord p + 6917529027641081856 - (Q + S) / 4 = V at ev ⊢
  refine ⟨WideLift.decode_eq ?_ ?_, WideLift.decode_eq ev ?_, WideLift.decode_eq ?_ ?_⟩
  all_goals first
    | (unfold WideLift.Mag; omega)
    | (unfold WideLift.Holds
       simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
       omega)

private theorem colourCells_spec {lo hi : Int} (hlo : -576460752303423488 ≤ lo)
    (hhi : hi ≤ 576460752303423488) (y cb cr : Source) : ∀ (n i : Nat) (r g b : Array Nat)
    (o : Array Nat × Array Nat × Array Nat), colourCells lo hi y cb cr n i r g b = some o →
    Filled r i (fun j => (rgbAt y cb cr j).1) → Filled g i (fun j => (rgbAt y cb cr j).2.1) →
    Filled b i (fun j => (rgbAt y cb cr j).2.2) →
    Filled o.1 (i + n) (fun j => (rgbAt y cb cr j).1) ∧
    Filled o.2.1 (i + n) (fun j => (rgbAt y cb cr j).2.1) ∧
    Filled o.2.2 (i + n) (fun j => (rgbAt y cb cr j).2.2) := by
  intro n
  induction n with
  | zero =>
    intro i r g b o h hr hg hb
    simp only [colourCells, Option.some.injEq] at h
    subst h
    exact ⟨hr, hg, hb⟩
  | succ n ih =>
    intro i r g b o h hr hg hb
    unfold colourCells at h
    dsimp only at h
    split at h
    · rename_i c
      simp only [WideICT.within, Bool.and_eq_true, decide_eq_true_eq] at c
      have w := rct_words (p := cellAt y i) (q := cellAt cb i) (s := cellAt cr i)
        (by omega) (by omega) (by omega)
      dsimp only at w
      simp only [cellAt_eq] at w h
      rw [show i + (n + 1) = i + 1 + n by omega]
      exact ih _ _ _ _ _ h (hr.push w.1) (hg.push w.2.1) (hb.push w.2.2)
    · exact absurd h (by simp)

/-- The compiled decoder runs `viewsFast`; proofs about `views` are unchanged. -/
@[csimp] theorem views_eq_fast : @views = @viewsFast := by
  funext y cb cr
  unfold viewsFast
  dsimp only
  split
  · rename_i hn
    split
    · rename_i r g b h
      have empty (f : Nat → Int) : Filled (Array.mkEmpty (y.width * y.height)) 0 f :=
        ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      obtain ⟨hr, hg, hb⟩ := colourCells_spec (by decide) (by decide) y cb cr _ _ _ _ _ _ h
        (empty _) (empty _) (empty _)
      unfold views
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> congr 1 <;> funext i
      · exact (hr.2 i (by have := i.isLt; omega)).symm
      · exact (hg.2 i (by have := i.isLt; omega)).symm
      · exact (hb.2 i (by have := i.isLt; omega)).symm
    · rfl
  · rfl

/-- Reconstruct centred RGB for the native writer. Equal shapes pair local positions at
the respective component origins. Exact views need no additional colour rasters. -/
def colour (L : Limits) (y cb cr : Source) : Except Error (Source × Source × Source) := do
  L.check (.at .mct) .workSamples
    (y.width * y.height + cb.width * cb.height + cr.width * cr.height)
  if cb.width = y.width ∧ cb.height = y.height ∧ cr.width = y.width ∧ cr.height = y.height then
    match y, cb, cr with
    | .plane a, .plane b, .plane c =>
      if colourFits (.plane a) (.plane b) (.plane c) (a.width * a.height) then
        let (r, g, blue) ← MCT.rctInverse a b c
        return (.plane r, .plane g, .plane blue)
      else return views (.plane a) (.plane b) (.plane c)
    | a, b, c => return views a b c
  else throw (.malformed (.at .mct)
    s!"component transform on planes {y.width}×{y.height}, {cb.width}×{cb.height}, {cr.width}×{cr.height}")

end JPEG2000.ReversibleDispatch
