import JPEG2000.Quant

/-!
# Work of the compiled dequantiser and zero fill (Plan.md §3 rule 3, §4 S3, §6; T.800 Annex E, H.1)

`dequantBlockFast` (task 8.2f) runs each row of a code-block at machine-word offsets, updating
the component plane it is given; `pushZerosFast` appends slices of one shared 4096-byte block of
zeros. The meters repeat both with counters. A visit of the row loop loads one coefficient and at
most one flag word, evaluates the kernel at most once and stores one cell.
-/

namespace JPEG2000.Spec.Resources.Compiled

open JPEG2000 JPEG2000.Bytes JPEG2000.Quant
open JPEG2000.Header (Rect)
open JPEG2000.Tier2.Geometry (Band bandRect bandLevel)
open JPEG2000.Spec.Quant (BandQuant)

/-! ## Dequantisation -/

/-- `rowCells`, counting the cells. -/
def quantCellsMeter (f : Int32 → Nat → Int32 × Bool) (p0 p1 : Nat) (src : ByteArray)
    (flags : Array UInt32) (e : USize) (hsz : src.size < USize.size) (hfz : flags.size < USize.size)
    (he : e.toNat ≤ src.size) (e4 : e.toNat % 4 = 0) (dst : ByteArray) (s g d : USize) (ok : Bool)
    (hdz : dst.size < USize.size) (s4 : s.toNat % 4 = 0)
    (hg : 4 * g.toNat + (e.toNat - s.toNat) ≤ 4 * flags.size)
    (hd : d.toNat + (e.toNat - s.toNat) ≤ dst.size) : (ByteArray × Bool) × Nat :=
  if lt : s < e then
    have ls := USize.lt_iff_toNat_lt.mp lt
    have hs : s.toNat + 4 ≤ src.size := by omega
    have hd' : d.toNat + 4 ≤ dst.size := by omega
    have hg' : g.toNat < flags.size := by omega
    have ns : (s + 4).toNat = s.toNat + 4 := offset_next hs hsz
    have nd : (d + 4).toNat = d.toNat + 4 := offset_next hd' hdz
    have ng : (g + 1).toNat = g.toNat + 1 := index_next hg' hfz
    let v := loadCell src s hs hsz
    if v.toUInt32 = 0 then
      have z := size_storeCell dst d v hd' hdz
      let q := quantCellsMeter f p0 p1 src flags e hsz hfz he e4 (storeCell dst d v hd' hdz) (s + 4)
        (g + 1) (d + 4) ok (z ▸ hdz) (by omega) (by omega) (by omega)
      (q.1, q.2 + 1)
    else
      let r := f v (lsbOf p0 p1 (flags.uget g hg'))
      have z := size_storeCell dst d r.1 hd' hdz
      let q := quantCellsMeter f p0 p1 src flags e hsz hfz he e4 (storeCell dst d r.1 hd' hdz) (s + 4)
        (g + 1) (d + 4) (ok && r.2) (z ▸ hdz) (by omega) (by omega) (by omega)
      (q.1, q.2 + 1)
  else ((dst, ok), 0)
termination_by e.toNat - s.toNat
decreasing_by all_goals (rw [ns]; omega)

/-- **The compiled dequantisation of a row** visits each coefficient once and returns the bytes
and overflow flag of `rowCells`. -/
theorem rowCells_work (f : Int32 → Nat → Int32 × Bool) (p0 p1 : Nat) (src : ByteArray)
    (flags : Array UInt32) (e : USize) (hsz : src.size < USize.size) (hfz : flags.size < USize.size)
    (he : e.toNat ≤ src.size) (e4 : e.toNat % 4 = 0) (dst : ByteArray) (s g d : USize) (ok : Bool)
    (hdz : dst.size < USize.size) (s4 : s.toNat % 4 = 0)
    (hg : 4 * g.toNat + (e.toNat - s.toNat) ≤ 4 * flags.size)
    (hd : d.toNat + (e.toNat - s.toNat) ≤ dst.size) :
    quantCellsMeter f p0 p1 src flags e hsz hfz he e4 dst s g d ok hdz s4 hg hd =
      (rowCells f p0 p1 src flags e hsz hfz he e4 dst s g d ok hdz s4 hg hd,
        (e.toNat - s.toNat) / 4) := by
  fun_induction quantCellsMeter with
  | case1 dst s g d ok hdz s4 hg hd lt ls hs hd' hg' ns nd ng v hv z q ih =>
    rw [rowCells, dite_eq_left_of_eq_true (eq_true lt)]
    dsimp only
    rw [ite_eq_left hv]
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢; omega
  | case2 dst s g d ok hdz s4 hg hd lt ls hs hd' hg' ns nd ng v hv r z q ih =>
    rw [rowCells, dite_eq_left_of_eq_true (eq_true lt)]
    dsimp only
    rw [ite_eq_right hv]
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢; omega
  | case3 dst s g d ok hdz s4 hg hd lt =>
    rw [rowCells, dite_eq_right_of_eq_false (eq_false lt)]
    have : ¬ s.toNat < e.toNat := fun c => lt (USize.lt_iff_toNat_lt.mpr c)
    exact Prod.ext rfl (by dsimp only; omega)

private theorem row_offsets {o : Tier1.CodeBlockOut} {y j : Nat} {p : Plane} (h : RowFits o y j p) :
    (4 * (y * o.plane.width)).toUSize.toNat = 4 * (y * o.plane.width) ∧
    (4 * ((y + 1) * o.plane.width)).toUSize.toNat = 4 * (y * o.plane.width) + 4 * o.plane.width ∧
    ((y + 1) * (o.plane.width + 2) + 1).toUSize.toNat = (y + 1) * (o.plane.width + 2) + 1 ∧
    (4 * j).toUSize.toNat = 4 * j ∧
    4 * (y * o.plane.width) + 4 * o.plane.width ≤ o.plane.data.size := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : (y + 1) * o.plane.width = y * o.plane.width + o.plane.width := Nat.succ_mul ..
  refine ⟨USize.toNat_ofNat_of_lt' (addressable (by omega)), ?_,
    USize.toNat_ofNat_of_lt' (addressable (by omega)),
    USize.toNat_ofNat_of_lt' (addressable (by omega)), by omega⟩
  exact (USize.toNat_ofNat_of_lt' (addressable (by omega))).trans (by omega)

/-- `rowFast` with its cell visits; a row that does not fit is charged its width, one visit for
each step of `blockRow`. -/
def quantRowMeter (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (p0 p1 : Nat)
    (y j : Nat) (p : Plane) (ok : Bool) : (Plane × Bool) × Nat :=
  if h : RowFits o y j p then
    match p, h with
    | ⟨w, ht, dst, e⟩, h =>
      let m := quantCellsMeter f p0 p1 o.plane.data o.flags (4 * ((y + 1) * o.plane.width)).toUSize
        (addressable h.1) (addressable h.2.1) (by have := row_offsets h; omega)
        (by have := row_offsets h; omega) dst (4 * (y * o.plane.width)).toUSize
        ((y + 1) * (o.plane.width + 2) + 1).toUSize (4 * j).toUSize ok (addressable h.2.2.1)
        (by have := row_offsets h; omega) (by have := row_offsets h; have := h.2.2.2.2.1; omega)
        (by have := row_offsets h; have : 4 * (j + o.plane.width) ≤ dst.size := h.2.2.2.2.2; omega)
      ((⟨w, ht, m.1.1, by rw [show m = _ from rowCells_work ..]; exact (size_rowCells ..).trans e⟩,
        m.1.2), m.2)
  else (blockRow f o y o.plane.width 0 j p ok, o.plane.width)

private theorem quantRow_work (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (p0 p1 : Nat)
    (y j : Nat) (p : Plane) (ok : Bool) :
    quantRowMeter f o p0 p1 y j p ok = (rowFast f o p0 p1 y j p ok, o.plane.width) := by
  obtain ⟨w, ht, dst, e⟩ := p
  unfold quantRowMeter rowFast
  split
  · rename_i h
    have := row_offsets h
    dsimp only
    refine Prod.ext (Prod.ext (Plane.ext_data rfl rfl ?_) ?_) ?_
    · dsimp only; rw [rowCells_work]
    · dsimp only; rw [rowCells_work]
    · dsimp only; rw [rowCells_work]; dsimp only; omega
  · rfl

/-- `rowsFast` with its row and cell visits. -/
def quantRowsMeter (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut) (p0 p1 : Nat)
    (px py : Nat) : Nat → Nat → Plane → Bool → (Plane × Bool) × Nat
  | 0, _, p, ok => ((p, ok), 0)
  | k + 1, y, p, ok =>
    let r := quantRowMeter f o p0 p1 y ((py + y) * p.width + px) p ok
    let q := quantRowsMeter f o p0 p1 px py k (y + 1) r.1.1 r.1.2
    (q.1, r.2 + q.2 + 1)

private theorem quantRows_work (f : Int32 → Nat → Int32 × Bool) (o : Tier1.CodeBlockOut)
    (p0 p1 px py : Nat) : ∀ (k y : Nat) (p : Plane) (ok : Bool),
    quantRowsMeter f o p0 p1 px py k y p ok =
      (rowsFast f o p0 p1 px py k y p ok, k * (o.plane.width + 1))
  | 0, _, _, _ => by simp only [quantRowsMeter, rowsFast, Nat.zero_mul]
  | k + 1, y, p, ok => by
    simp only [quantRowsMeter, rowsFast, quantRow_work, quantRows_work f o p0 p1 px py k]
    refine Prod.ext rfl ?_
    dsimp only
    rw [Nat.succ_mul]; omega

/-- `dequantBlockFast` with the visits of its row loops. -/
def dequantMeter (dst : Plane) (tc : Rect) (nl r : Nat) (b : Band) (cb : Rect) (q : BandQuant)
    (F : Nat) (o : Tier1.CodeBlockOut) : Except Error ((Plane × Bool) × Nat) := do
  if dst.width ≠ tc.x1 - tc.x0 ∨ dst.height ≠ tc.y1 - tc.y0 then
    throw (.malformed loc "dequantisation: plane size differs from the tile-component")
  if r > nl then throw (.malformed loc s!"dequantisation: resolution {r} > NL = {nl}")
  let band := bandRect tc (bandLevel nl r) b
  if o.plane.width ≠ cb.x1 - cb.x0 ∨ o.plane.height ≠ cb.y1 - cb.y0 then
    throw (.malformed loc "dequantisation: code-block plane size differs from its rectangle")
  if cb.x0 < band.x0 ∨ cb.y0 < band.y0 ∨ band.x1 < cb.x1 ∨ band.y1 < cb.y1 then
    throw (.malformed loc "dequantisation: code-block outside its band")
  let (ox, oy) := bandOrigin tc nl r b
  let px := ox + (cb.x0 - band.x0)
  let py := oy + (cb.y0 - band.y0)
  let s := q.roiShift
  let mb := q.Mb
  if q.reversible then
    if s = 0 then
      return quantRowsMeter revPlain o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true
    return quantRowsMeter (revCoeff mb s) o (lastPlane o) (missedPlane o) px py o.plane.height 0 dst true
  else
    let k := irrevConsts q F
    if s = 0 then
      return quantRowsMeter (irrevPlain k) o (lastPlane o) (missedPlane o) px py o.plane.height 0
        dst true
    return quantRowsMeter (irrevCoeff k mb s) o (lastPlane o) (missedPlane o) px py o.plane.height 0
      dst true

/-- **The compiled dequantiser** has the outcome of `dequantBlock`, errors included, and a
successful call on a `w × h` code-block makes exactly `h · (w + 1)` row and cell visits. The
loops only update the destination plane; no other buffer is created. -/
theorem dequant_work (dst : Plane) (tc : Rect) (nl r : Nat) (b : Band) (cb : Rect) (q : BandQuant)
    (F : Nat) (o : Tier1.CodeBlockOut) :
    dequantMeter dst tc nl r b cb q F o =
      (dequantBlock dst tc nl r b cb q F o).map
        (fun out => (out, o.plane.height * (o.plane.width + 1))) := by
  rw [dequantBlock_eq_fast]
  unfold dequantMeter dequantBlockFast
  simp only [quantRows_work]
  by_cases h1 : dst.width ≠ tc.x1 - tc.x0 ∨ dst.height ≠ tc.y1 - tc.y0
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : r > nl
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : o.plane.width ≠ cb.x1 - cb.x0 ∨ o.plane.height ≠ cb.y1 - cb.y0
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : cb.x0 < (bandRect tc (bandLevel nl r) b).x0 ∨ cb.y0 < (bandRect tc (bandLevel nl r) b).y0 ∨
      (bandRect tc (bandLevel nl r) b).x1 < cb.x1 ∨ (bandRect tc (bandLevel nl r) b).y1 < cb.y1
  · rw [ite_eq_left h4, ite_eq_left h4]; rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : q.reversible = true
  · rw [ite_eq_left h5, ite_eq_left h5]
    by_cases h6 : q.roiShift = 0
    · rw [ite_eq_left h6, ite_eq_left h6]; rfl
    · rw [ite_eq_right h6, ite_eq_right h6]; rfl
  · rw [ite_eq_right h5, ite_eq_right h5]
    by_cases h6 : q.roiShift = 0
    · rw [ite_eq_left h6, ite_eq_left h6]; rfl
    · rw [ite_eq_right h6, ite_eq_right h6]; rfl

/-! ## Zero fill -/

/-- `pushZeroBlocks`, counting the slice copies. -/
def zeroBlocksMeter (acc : ByteArray) : Nat → ByteArray × Nat
  | 0 => (acc, 0)
  | n + 1 =>
    let q := zeroBlocksMeter (zeroBlock.copySlice 0 acc acc.size zeroBlockSize false) n
    (q.1, q.2 + 1)

/-- `pushZerosFast` with its slice copies, the last partial one included. -/
def zeroFillMeter (acc : ByteArray) (n : Nat) : ByteArray × Nat :=
  let q := zeroBlocksMeter acc (n / zeroBlockSize)
  (zeroBlock.copySlice 0 q.1 q.1.size (n % zeroBlockSize) false, q.2 + 1)

/-- **The compiled zero fill** returns the bytes of `pushZeros` after `⌊n/4096⌋ + 1` slice
copies, and grows the buffer by exactly `n` bytes, so the copies move `n` bytes in all. The
block they read is one 4096-byte constant shared by the whole program. -/
theorem zero_fill_work (acc : ByteArray) (n : Nat) :
    (zeroFillMeter acc n).1 = pushZeros acc n ∧ (zeroFillMeter acc n).2 = n / 4096 + 1 ∧
      (zeroFillMeter acc n).1.size = acc.size + n ∧ zeroBlock.size = 4096 := by
  have blocks : ∀ (k : Nat) (a : ByteArray), zeroBlocksMeter a k = (pushZeroBlocks a k, k) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro a
      unfold zeroBlocksMeter pushZeroBlocks
      generalize zeroBlock.copySlice 0 a a.size zeroBlockSize false = b
      rw [ih]
  have e : (zeroFillMeter acc n).1 = pushZeros acc n := by
    rw [pushZeros_eq_fast]; simp only [zeroFillMeter, pushZerosFast, blocks]
  refine ⟨e, ?_, by rw [e, size_pushZeros], ?_⟩
  · unfold zeroFillMeter; dsimp only; rw [blocks]; unfold zeroBlockSize; exact Eq.refl _
  · unfold zeroBlock
    refine (size_pushZeros _ _).trans ?_
    unfold zeroBlockSize
    exact Nat.zero_add _

end JPEG2000.Spec.Resources.Compiled
