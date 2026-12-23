import JPEG2000.NativeOutput
import JPEG2000.WideAssembly
import JPEG2000.WideReversible

/-!
# Reversible tile reconstruction (Plan.md §§4, 5.1, 5.4, 7; T.800 Annexes B, D, E, F, G)

Keep the ordinary packed raster when coefficient reconstruction and lifting both succeed at
its precision. On a precision miss, reconstruct from the original packet ranges.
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
