import Spec.Resources.TileColorLoops

/-!
# Work of the compiled colour loops (Plan.md §3 rule 3, §4 S3, §6; T.800 G.1–G.3)

`TileColorLoops` meters `map1`, `map3`, `colourFits` and the three `packRows` fills of the
compact ICT. The compiled decoder runs `map1Fast`, `map3Fast`, `colourFitsFast` (tasks 8.2f and
8.2j) and `compactICTFast` (8.2e) instead. The meters here repeat those loops with a counter and
keep their choice of branch; a plane of 4 GiB or more takes the reference loop and its charge.

One visit reads and writes at most three cells at one offset. The loops update the planes they
are given. Only the ICT allocates: its three output planes, before the first cell is tested.
-/

namespace JPEG2000.Spec.Resources.Compiled

open JPEG2000 JPEG2000.Bytes JPEG2000.MCT JPEG2000.NativeOutput
open JPEG2000.DWT53 (Buf)
open JPEG2000.Header (Rect)
open JPEG2000.Tier2.Geometry (rectArea)
open JPEG2000.ReversibleDispatch (fitsRGB rgbAt fitsCells colourFits colourFitsFast colourFits_eq_fast)
open JPEG2000.IrreversibleDispatch (Spatial ictRows compactICT compactICTFast compactICT_eq_fast finish)
open JPEG2000.Spec.Resources.TileColorPlacement (scan colourFits_work)

private theorem word_done {o e : USize} (h : ¬ o < e) : ¬ o.toNat < e.toNat :=
  fun c => h (USize.lt_iff_toNat_lt.mpr c)

/-! ## In-place maps -/

/-- `map1Cells`, counting the cells. -/
def map1CellsMeter (f : Int32 → Int32) (e : USize) (a : ByteArray) (o : USize)
    (hz : a.size < USize.size) (he : e.toNat = a.size) (h4 : a.size % 4 = 0)
    (o4 : o.toNat % 4 = 0) : ByteArray × Nat :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ a.size := by have := USize.lt_iff_toNat_lt.mp lt; omega
    have hs := size_storeCell a o (f (loadCell a o h hz)) h hz
    let q := map1CellsMeter f e (storeCell a o (f (loadCell a o h hz)) h hz) (o + 4)
      (hs ▸ hz) (hs ▸ he) (hs ▸ h4) (by rw [offset_next h hz]; omega)
    (q.1, q.2 + 1)
  else (a, 0)
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hz]; omega

/-- **The compiled in-place map** of G.1 over a plane visits each cell from offset `o` to the end
once and returns the bytes of `map1Cells`. -/
theorem map1Cells_work (f : Int32 → Int32) (e : USize) (a : ByteArray) (o : USize)
    (hz : a.size < USize.size) (he : e.toNat = a.size) (h4 : a.size % 4 = 0)
    (o4 : o.toNat % 4 = 0) :
    map1CellsMeter f e a o hz he h4 o4 =
      (map1Cells f e a o hz he h4 o4, (e.toNat - o.toNat) / 4) := by
  fun_induction map1CellsMeter with
  | case1 a o hz he h4 o4 lt h hs q ih =>
    rw [map1Cells, dite_eq_left_of_eq_true (eq_true lt)]
    rw [offset_next h hz] at ih
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢; omega
  | case2 a o hz he h4 o4 lt =>
    rw [map1Cells, dite_eq_right_of_eq_false (eq_false lt)]
    have := word_done lt
    exact Prod.ext rfl (by dsimp only; omega)

/-- Cell visits of `map1Fast` from cell `i`. -/
def map1Visits {N : Nat} (f : Int32 → Int32) (b : Buf N) (i : Nat) : Nat :=
  if h : b.1.data.size ≤ 4294967295 ∧ i ≤ N then
    have hz := addressable h.1
    have hs : b.1.data.size = 4 * N := by rw [b.1.size_eq, b.2]
    have hi : (4 * i).toUSize.toNat = 4 * i :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hz)
    (map1CellsMeter f b.1.data.size.toUSize b.1.data (4 * i).toUSize hz
      (USize.toNat_ofNat_of_lt' hz) (by omega) (by omega)).2
  else (TileColorPlacement.map1Meter f b i).2

/-- The compiled `map1` visits exactly the cells of the metered reference loop. -/
theorem map1_visits {N : Nat} (f : Int32 → Int32) (b : Buf N) (i : Nat) :
    map1Visits f b i = N - i ∧ map1Visits f b i = (TileColorPlacement.map1Meter f b i).2 := by
  have R : (TileColorPlacement.map1Meter f b i).2 = N - i := by rw [TileColorPlacement.map1_work]
  have H : map1Visits f b i = N - i := by
    unfold map1Visits
    split
    · rename_i h
      have hz := addressable h.1
      have hs : b.1.data.size = 4 * N := by rw [b.1.size_eq, b.2]
      have hi : (4 * i).toUSize.toNat = 4 * i :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hz)
      have he : b.1.data.size.toUSize.toNat = b.1.data.size := USize.toNat_ofNat_of_lt' hz
      dsimp only
      rw [map1Cells_work]
      dsimp only
      omega
    · exact R
  exact ⟨H, H.trans R.symm⟩

/-- `map3Cells`, counting the cell triples. -/
def map3CellsMeter (f : Int32 → Int32 → Int32 → Int32 × Int32 × Int32) (e : USize)
    (a b c : ByteArray) (o : USize) (hz : a.size < USize.size) (he : e.toNat = a.size)
    (hb : b.size = a.size) (hc : c.size = a.size) (h4 : a.size % 4 = 0) (o4 : o.toNat % 4 = 0) :
    (ByteArray × ByteArray × ByteArray) × Nat :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ a.size := by have := USize.lt_iff_toNat_lt.mp lt; omega
    let v := f (loadCell a o h hz) (loadCell b o (hb ▸ h) (hb ▸ hz)) (loadCell c o (hc ▸ h) (hc ▸ hz))
    have sa := size_storeCell a o v.1 h hz
    have sb := size_storeCell b o v.2.1 (hb ▸ h) (hb ▸ hz)
    have sc := size_storeCell c o v.2.2 (hc ▸ h) (hc ▸ hz)
    let q := map3CellsMeter f e (storeCell a o v.1 h hz) (storeCell b o v.2.1 (hb ▸ h) (hb ▸ hz))
      (storeCell c o v.2.2 (hc ▸ h) (hc ▸ hz)) (o + 4)
      (sa ▸ hz) (sa ▸ he) (by rw [sa, sb, hb]) (by rw [sa, sc, hc]) (sa ▸ h4)
      (by rw [offset_next h hz]; omega)
    (q.1, q.2 + 1)
  else ((a, b, c), 0)
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hz]; omega

/-- **The compiled colour map** visits each cell triple from offset `o` to the end once and
returns the bytes of `map3Cells`. -/
theorem map3Cells_work (f : Int32 → Int32 → Int32 → Int32 × Int32 × Int32) (e : USize)
    (a b c : ByteArray) (o : USize) (hz : a.size < USize.size) (he : e.toNat = a.size)
    (hb : b.size = a.size) (hc : c.size = a.size) (h4 : a.size % 4 = 0) (o4 : o.toNat % 4 = 0) :
    map3CellsMeter f e a b c o hz he hb hc h4 o4 =
      (map3Cells f e a b c o hz he hb hc h4 o4, (e.toNat - o.toNat) / 4) := by
  fun_induction map3CellsMeter with
  | case1 a b c o hz he hb hc h4 o4 lt h v sa sb sc q ih =>
    rw [map3Cells, dite_eq_left_of_eq_true (eq_true lt)]
    rw [offset_next h hz] at ih
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    dsimp only at i2 ⊢; omega
  | case2 a b c o hz he hb hc h4 o4 lt =>
    rw [map3Cells, dite_eq_right_of_eq_false (eq_false lt)]
    have := word_done lt
    exact Prod.ext rfl (by dsimp only; omega)

/-- Cell visits of `map3Fast` from cell `i`. -/
def map3Visits {N : Nat} (f : Int32 → Int32 → Int32 → Int32 × Int32 × Int32) (a b c : Buf N)
    (i : Nat) : Nat :=
  if h : a.1.data.size ≤ 4294967295 ∧ i ≤ N then
    have hz := addressable h.1
    have size (x : Buf N) : x.1.data.size = 4 * N := by rw [x.1.size_eq, x.2]
    have hs := size a
    have hi : (4 * i).toUSize.toNat = 4 * i :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hz)
    (map3CellsMeter f a.1.data.size.toUSize a.1.data b.1.data c.1.data (4 * i).toUSize hz
      (USize.toNat_ofNat_of_lt' hz) ((size b).trans hs.symm) ((size c).trans hs.symm)
      (by omega) (by omega)).2
  else (TileColorPlacement.map3Meter f a b c i).2

/-- The compiled `map3` visits exactly the cells of the metered reference loop. -/
theorem map3_visits {N : Nat} (f : Int32 → Int32 → Int32 → Int32 × Int32 × Int32)
    (a b c : Buf N) (i : Nat) :
    map3Visits f a b c i = N - i ∧
      map3Visits f a b c i = (TileColorPlacement.map3Meter f a b c i).2 := by
  have R : (TileColorPlacement.map3Meter f a b c i).2 = N - i := by rw [TileColorPlacement.map3_work]
  have H : map3Visits f a b c i = N - i := by
    unfold map3Visits
    split
    · rename_i h
      have hz := addressable h.1
      have hs : a.1.data.size = 4 * N := by rw [a.1.size_eq, a.2]
      have hi : (4 * i).toUSize.toNat = 4 * i :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hz)
      have he : a.1.data.size.toUSize.toNat = a.1.data.size := USize.toNat_ofNat_of_lt' hz
      dsimp only
      rw [map3Cells_work]
      dsimp only
      omega
    · exact R
  exact ⟨H, H.trans R.symm⟩

/-! ## Reversible eligibility scan -/

/-- `fitsCells`, counting the triples tested, the failing one included. -/
def fitsMeter (e : USize) (a b c : ByteArray) (o : USize) (hz : e.toNat < USize.size)
    (ha : e.toNat ≤ a.size) (hb : e.toNat ≤ b.size) (hc : e.toNat ≤ c.size)
    (za : a.size < USize.size) (zb : b.size < USize.size) (zc : c.size < USize.size)
    (h4 : e.toNat % 4 = 0) (o4 : o.toNat % 4 = 0) : Bool × Nat :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ e.toNat := by have := USize.lt_iff_toNat_lt.mp lt; omega
    if MCT.rctFits (loadCell a o (Nat.le_trans h ha) za) (loadCell b o (Nat.le_trans h hb) zb)
        (loadCell c o (Nat.le_trans h hc) zc) then
      let q := fitsMeter e a b c (o + 4) hz ha hb hc za zb zc h4 (by rw [offset_next h hz]; omega)
      (q.1, q.2 + 1)
    else (false, 1)
  else (true, 0)
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hz]; omega

/-- **The compiled eligibility scan** returns the answer of `fitsCells`. It tests every triple
when they all fit, and otherwise stops at the first one that does not. -/
theorem fitsCells_work (e : USize) (a b c : ByteArray) (o : USize) (hz ha hb hc za zb zc h4 o4) :
    let m := fitsMeter e a b c o hz ha hb hc za zb zc h4 o4
    m.1 = fitsCells e a b c o hz ha hb hc za zb zc h4 o4 ∧ 4 * m.2 ≤ e.toNat - o.toNat ∧
      (m.1 = true → 4 * m.2 = e.toNat - o.toNat) := by
  fun_induction fitsMeter with
  | case1 o o4 lt h ok q ih =>
    rw [fitsCells, dite_eq_left_of_eq_true (eq_true lt), ite_eq_left ok]
    rw [offset_next h hz] at ih
    obtain ⟨i1, i2, i3⟩ := ih
    change 4 * q.2 ≤ _ at i2
    change q.1 = true → 4 * q.2 = _ at i3
    refine ⟨i1, ?_, fun t => ?_⟩
    · dsimp only; omega
    · have := i3 t; dsimp only; omega
  | case2 o o4 lt h ok =>
    rw [fitsCells, dite_eq_left_of_eq_true (eq_true lt), ite_eq_right ok]
    exact ⟨rfl, by dsimp only; omega, fun t => absurd t (by decide)⟩
  | case3 o o4 lt =>
    rw [fitsCells, dite_eq_right_of_eq_false (eq_false lt)]
    have := word_done lt
    exact ⟨rfl, by dsimp only; omega, fun _ => by dsimp only; omega⟩

/-- `colourFitsFast` with the number of triples it tests. -/
def colourFitsMeter (y cb cr : Source) (n : Nat) : Bool × Nat :=
  match y, cb, cr with
  | .plane a, .plane b, .plane c =>
    if h : (a.data.size ≤ 4294967295 ∧ b.data.size ≤ 4294967295 ∧ c.data.size ≤ 4294967295) ∧
        4 * n ≤ a.data.size ∧ 4 * n ≤ b.data.size ∧ 4 * n ≤ c.data.size then
      have e : (4 * n).toUSize.toNat = 4 * n :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 (addressable h.1.1))
      fitsMeter (4 * n).toUSize a.data b.data c.data 0 (USize.toNat_lt_size _)
        (Nat.le_trans (Nat.le_of_eq e) h.2.1) (Nat.le_trans (Nat.le_of_eq e) h.2.2.1)
        (Nat.le_trans (Nat.le_of_eq e) h.2.2.2)
        (addressable h.1.1) (addressable h.1.2.1) (addressable h.1.2.2) (by omega) (by simp)
    else scan (fun i => fitsRGB (rgbAt (.plane a) (.plane b) (.plane c) i)) n
  | y, cb, cr => scan (fun i => fitsRGB (rgbAt y cb cr i)) n

/-- **The compiled overflow scan** gives the answer of `colourFits` after at most `n` triples
(three reads each). When every triple fits it tests all `n`, as the reference scan does. On an
overflow the two can stop at different triples: this scan goes forwards, the reference
backwards. -/
theorem colourFits_fast_work (y cb cr : Source) (n : Nat) :
    let m := colourFitsMeter y cb cr n
    m.1 = colourFits y cb cr n ∧ 3 * m.2 ≤ 3 * n := by
  unfold colourFitsMeter
  split
  · split
    · rename_i h
      have e : (4 * n).toUSize.toNat = 4 * n :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 (addressable h.1.1))
      obtain ⟨v, b, _⟩ := fitsCells_work (4 * n).toUSize _ _ _ 0 (USize.toNat_lt_size _)
        (Nat.le_trans (Nat.le_of_eq e) h.2.1) (Nat.le_trans (Nat.le_of_eq e) h.2.2.1)
        (Nat.le_trans (Nat.le_of_eq e) h.2.2.2)
        (addressable h.1.1) (addressable h.1.2.1) (addressable h.1.2.2) (by omega) (by simp)
      refine ⟨?_, by dsimp only; omega⟩
      rw [colourFits_eq_fast]
      simp only [colourFitsFast]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact v
    · exact colourFits_work ..
  · exact colourFits_work ..

/-! ## Irreversible transform -/

/-- `ictRows`, counting the pixels, the overflowing one included. -/
def ictMeter {A B C : Nat} (y cb cr : Plane) (n : Nat) (hy : n ≤ y.width * y.height)
    (hb : n ≤ cb.width * cb.height) (hc : n ≤ cr.width * cr.height)
    (ha : n ≤ A) (hb' : n ≤ B) (hc' : n ≤ C) (pr : Buf A) (pg : Buf B) (pb : Buf C) :
    Option (Buf A × Buf B × Buf C) × Nat :=
  match n with
  | 0 => (some (pr, pg, pb), 0)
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
      let q := ictMeter y cb cr k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (pr.set k vr (by omega)) (pg.set k vg (by omega)) (pb.set k vb (by omega))
      (q.1, q.2 + 1)
    else (none, 1)

/-- The fused ICT pass visits each pixel at most once, and all of them on success. -/
theorem ictRows_work {A B C : Nat} (y cb cr : Plane) (n : Nat) (hy hb hc ha hb' hc')
    (pr : Buf A) (pg : Buf B) (pb : Buf C) :
    (ictMeter y cb cr n hy hb hc ha hb' hc' pr pg pb).1 =
        ictRows y cb cr n hy hb hc ha hb' hc' pr pg pb ∧
      (ictMeter y cb cr n hy hb hc ha hb' hc' pr pg pb).2 ≤ n ∧
      ((ictMeter y cb cr n hy hb hc ha hb' hc' pr pg pb).1.isSome →
        (ictMeter y cb cr n hy hb hc ha hb' hc' pr pg pb).2 = n) := by
  fun_induction ictMeter with
  | case1 => exact ⟨rfl, Nat.le_refl _, fun _ => rfl⟩
  | case2 pr pg pb k hy hb hc ha hb' hc' a b c zr zg zb vr vg vb ok q ih =>
    rw [ictRows]
    exact ⟨ih.1.trans (ite_eq_left ok).symm, Nat.succ_le_succ ih.2.1,
      fun t => congrArg (· + 1) (ih.2.2 t)⟩
  | case3 pr pg pb k hy hb hc ha hb' hc' a b c zr zg zb vr vg vb ok =>
    rw [ictRows]
    exact ⟨(ite_eq_right ok).symm, Nat.succ_le_succ (Nat.zero_le _), fun t => by simp at t⟩

/-- Pixel visits and bytes allocated by a compact ICT attempt. -/
structure IctCost where
  /-- Pixels evaluated (three rows each). -/
  visits : Nat
  /-- Bytes of the output planes allocated, kept or not. -/
  bytes : Nat

/-- `compactICTFast` with its cost. The branch for unequal areas, which `ict` never takes, is
charged the three reference fills. -/
def compactICTMeter (y cb cr : Spatial) : Option (Spatial × Spatial × Spatial) × IctCost :=
  match y, cb, cr with
  | .compact ry fy py hwy hhy, .compact rb fb pb hwb hhb, .compact rc fc pc hwc hhc =>
    let zr := Plane.zero ry.width ry.height
    let zg := Plane.zero rb.width rb.height
    let zb := Plane.zero rc.width rc.height
    let bytes := zr.data.size + zg.data.size + zb.data.size
    if h : rectArea rb = rectArea ry ∧ rectArea rc = rectArea ry then
      let m := ictMeter (A := rectArea ry) (B := rectArea rb) (C := rectArea rc) py pb pc
          (rectArea ry) (by rw [hwy, hhy]; exact Nat.le_refl _)
          (by rw [hwb, hhb]; exact Nat.le_of_eq h.1.symm)
          (by rw [hwc, hhc]; exact Nat.le_of_eq h.2.symm)
          (Nat.le_refl _) (Nat.le_of_eq h.1.symm) (Nat.le_of_eq h.2.symm)
          ⟨zr, rfl⟩ ⟨zg, rfl⟩ ⟨zb, rfl⟩
      (match m.1 with
        | none => none
        | some (qr, qg, qb) => do
          let r ← finish ry fy qr
          let g ← finish rb fy qg
          let b ← finish rc fy qb
          return (r, g, b), ⟨m.2, bytes⟩)
    else (compactICT (.compact ry fy py hwy hhy) (.compact rb fb pb hwb hhb)
        (.compact rc fc pc hwc hhc), ⟨rectArea ry + rectArea rb + rectArea rc, bytes⟩)
  | _, _, _ => (none, ⟨0, 0⟩)

/-- **The compiled compact ICT** returns the outcome of `compactICT`, the overflow refusal
included. It evaluates at most as many pixels as the three component areas together, and exactly
allocates its three output planes, four bytes per cell. With equal areas (the case `ict` admits)
the visits are at most one area. -/
theorem compactICT_fast_work (y cb cr : Spatial) :
    let m := compactICTMeter y cb cr
    let area := rectArea y.rect + rectArea cb.rect + rectArea cr.rect
    m.1 = compactICT y cb cr ∧ m.2.visits ≤ area ∧ m.2.bytes ≤ 4 * area ∧
      (rectArea cb.rect = rectArea y.rect ∧ rectArea cr.rect = rectArea y.rect →
        m.2.visits ≤ rectArea y.rect) := by
  have z (r : Rect) : (Plane.zero r.width r.height).data.size = 4 * rectArea r := Plane.size_eq _
  rw [compactICT_eq_fast]
  cases y with
  | wide => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | compact ry fy py hwy hhy =>
  cases cb with
  | wide => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | compact rb fb pb hwb hhb =>
  cases cr with
  | wide => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | compact rc fc pc hwc hhc =>
  simp only [compactICTMeter, compactICTFast, Spatial.rect, z]
  by_cases h : rectArea rb = rectArea ry ∧ rectArea rc = rectArea ry
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    obtain ⟨v, b, _⟩ := ictRows_work (A := rectArea ry) (B := rectArea rb) (C := rectArea rc) py pb pc
      (rectArea ry) (by rw [hwy, hhy]; exact Nat.le_refl _)
      (by rw [hwb, hhb]; exact Nat.le_of_eq h.1.symm)
      (by rw [hwc, hhc]; exact Nat.le_of_eq h.2.symm)
      (Nat.le_refl _) (Nat.le_of_eq h.1.symm) (Nat.le_of_eq h.2.symm)
      ⟨Plane.zero ry.width ry.height, rfl⟩ ⟨Plane.zero rb.width rb.height, rfl⟩
      ⟨Plane.zero rc.width rc.height, rfl⟩
    refine ⟨?_, ?_, ?_, fun _ => b⟩
    · dsimp only
      rw [v]
      generalize ictRows _ _ _ _ _ _ _ _ _ _ _ _ _ = R
      cases R <;> rfl
    · dsimp only; omega
    · dsimp only; omega
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨rfl, Nat.le_refl _, by dsimp only; omega, fun e => absurd e h⟩

end JPEG2000.Spec.Resources.Compiled
