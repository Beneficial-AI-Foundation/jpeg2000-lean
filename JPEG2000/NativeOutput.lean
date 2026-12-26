import JPEG2000.Assemble
import JPEG2000.WideOutput

/-!
# Native component output (Plan.md §§4, 5.1, 5.4, 7; T.800 B.2, B-12, B-14, G.1)

Allocate the reduced component images together. After inverse MCT, write each tile on
its own component grids. The SIZ format selects exactly one backing buffer. Centred
inputs may be ordinary reconstructed planes or exact integers at a common binary scale.
-/

namespace JPEG2000.NativeOutput

open Bytes Header Marker

/-- A post-MCT tile-component, before G.1. The integer accessor can borrow a
wider reconstruction buffer without converting it to a second sample plane. -/
inductive Source where
  /-- Ordinary 32-bit integer or fixed-point cells from tile reconstruction. -/
  | plane (p : Plane)
  /-- Exact centred samples at the component's chosen binary scale. -/
  | exact (w h : Nat) (read : Fin (w * h) → Int)

/-- Width of the reconstructed tile-component. -/
def Source.width : Source → Nat
  | .plane p => p.width
  | .exact w _ _ => w

/-- Height of the reconstructed tile-component. -/
def Source.height : Source → Nat
  | .plane p => p.height
  | .exact _ h _ => h

/-- Read a centred source cell at full precision. -/
def Source.read : (s : Source) → Fin (s.width * s.height) → Int
  | .plane p, i => (p.get i.val i.isLt).toInt
  | .exact _ _ f, i => f i

/-- Checked, row-major observation before DC reconstruction. -/
def Source.get? (s : Source) (i : Nat) : Option Int :=
  if h : i < s.width * s.height then some (s.read ⟨i, h⟩) else none

/-- Physical output storage, selected once from the SIZ sample interval. -/
inductive Storage where
  /-- Four physical bytes per native sample. -/
  | narrow (p : Plane)
  /-- Eight physical bytes per native sample. -/
  | wide (p : WidePlane)

/-- The native interval fits a signed 32-bit cell. -/
def compact (c : Component) : Bool :=
  Spec.MCT.sampleMin c.signed c.depth.toNat ≥ -2147483648 &&
  Spec.MCT.sampleMax c.signed c.depth.toNat ≤ 2147483647

/-- Check backing dimensions and format against image-grid metadata. -/
def Storage.matches (r : Rect) (c : Component) : Storage → Bool
  | .narrow p => p.width == r.width && p.height == r.height && compact c
  | .wide p => p.width == r.width && p.height == r.height &&
      p.range.signed == c.signed && p.range.depth == c.depth.toNat && !compact c

/-- A reduced component image with its original SIZ descriptor and a single backing buffer. -/
structure OutputComponent where
  /-- Image rectangle on this component's reduced grid. -/
  rect : Rect
  /-- Original signedness, precision and horizontal/vertical separation. -/
  format : Component
  /-- The SIZ precision is admitted by Part 1. -/
  precision : 1 ≤ format.depth.toNat ∧ format.depth.toNat ≤ 38
  /-- The compact or wide native plane. -/
  storage : Storage
  /-- The backing has precisely the declared shape and sample representation. -/
  valid : storage.matches rect format

/-- Exact integer sample access on the reduced component grid, in row-major order. -/
def OutputComponent.get? (d : OutputComponent) (i : Nat) : Option Int :=
  match d.storage with
  | .narrow p => (p.get? i).map Int32.toInt
  | .wide p => p.get? i

/-- Physical geometry and format for every component, in SIZ order. -/
def layout (s : SIZ) (reduce : Nat) : Array (Rect × Component) :=
  s.components.map fun c => (Assemble.reduceRect (compRect (imageRect s) c) reduce, c)

/-- Total sample cells across reduced component grids. -/
def cells (rs : Array (Rect × Component)) : Nat :=
  rs.foldl (fun n (r, _) => n + r.width * r.height) 0

/-- Declared output bytes across all components (each uses its own precision). -/
def decodedBytes (rs : Array (Rect × Component)) : Nat :=
  rs.foldl (fun n (r, c) => n + r.width * r.height * bytesPerSample c.depth.toNat) 0

/-- Allocate one zero backing after the aggregate limit checks. -/
def allocOne (r : Rect) (c : Component) : Except Error OutputComponent :=
  if hd : 1 ≤ c.depth.toNat ∧ c.depth.toNat ≤ 38 then
    if hc : compact c then
      .ok ⟨r, c, hd, .narrow (Plane.zero r.width r.height), by simp [Storage.matches, Plane.zero, hc]⟩
    else
      .ok ⟨r, c, hd, .wide (WidePlane.zero r.width r.height c.depth.toNat c.signed hd), by
        simp [Storage.matches, WidePlane.zero, hc]⟩
  else .error (.malformed (.at .decode) "native sample precision outside 1 to 38")

/-- Check reduction and both aggregate budgets before allocating any plane. -/
def allocOutput (L : Limits) (s : SIZ) (reduce : Nat) : Except Error (Array OutputComponent) := do
  L.check (.at .decode) .decompLevels reduce
  let rs := layout s reduce
  L.check (.at .decode) .workSamples (cells rs)
  L.check (.at .decode) .decodedBytes (decodedBytes rs)
  rs.mapFinIdxM fun _ (r, c) _ => allocOne r c

/-- Fill the first `n` cells of a temporary compact tile after exact reconstruction. -/
def fill {N : Nat} (f : Fin N → Int32) (n : Nat) (hn : n ≤ N) (b : DWT53.Buf N) :
    DWT53.Buf N :=
  match n with
  | 0 => b
  | k + 1 => fill f k (Nat.le_of_lt hn) (b.set k (f ⟨k, hn⟩) hn)

/-- Reconstruct exact centred input into a tile whose final interval fits compact storage. -/
def exactTile (src : Source) (r : NativeSampleRange)
    (_fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F : Nat) : Plane :=
  let kernel := WideOutput.prepare r F
  let f := fun i => Int32.ofInt (kernel.sample (src.read i)).val
  (fill f _ (Nat.le_refl _) ⟨Plane.zero src.width src.height, rfl⟩).1

/-- Use the ordinary fixed-width G.1 kernel when its checked preconditions hold. -/
def narrowTile (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F : Nat) : Plane :=
  match src with
  | .plane p =>
    match MCT.DcShift.make r.signed r.depth F with
    | .ok dc => if F = 0 then MCT.dcShiftClampRev dc p else MCT.dcShiftClampIrrev dc p
    | .error _ => exactTile (.plane p) r fits F
  | .exact .. => exactTile src r fits F

/-- Package a backing only when its shape and sample representation match the metadata. -/
def finish (r : Rect) (c : Component) (hd : 1 ≤ c.depth.toNat ∧ c.depth.toNat ≤ 38)
    (b : Storage) : Except Error OutputComponent :=
  if h : b.matches r c then .ok ⟨r, c, hd, b, h⟩
  else .error (.malformed (.at .decode) "native component backing disagrees with grid or format")

/-- The absolute tile rectangle is ordered, contained and exactly the shape of its source. -/
def fitsTile (d r : Rect) (src : Source) : Bool :=
  d.x0 ≤ r.x0 && r.x0 ≤ r.x1 && r.x1 ≤ d.x1 &&
  d.y0 ≤ r.y0 && r.y0 ≤ r.y1 && r.y1 ≤ d.y1 &&
  src.width == r.width && src.height == r.height

/-- Write one reconstructed component at its absolute reduced tile rectangle.
Reject inconsistent extents and offsets before allocating or reading any tile cell. -/
def writeComponent (L : Limits) (dst : OutputComponent) (r : Rect) (F : Nat) (src : Source) :
    Except Error OutputComponent := do
  let d := dst.rect
  if !fitsTile d r src then
    throw (.malformed (.at .decode) "tile-component shape or offset outside the reduced image")
  let ox := r.x0 - d.x0
  let oy := r.y0 - d.y0
  match hs : dst.storage with
  | .wide p =>
    let q ← WideOutput.blit L (.at .decode) p src.width src.height ox oy F src.read
    finish d dst.format dst.precision (.wide q)
  | .narrow p =>
    L.check (.at .decode) .workSamples (d.width * d.height)
    L.check (.at .decode) .decodedBytes (d.width * d.height * bytesPerSample dst.format.depth.toNat)
    let c := dst.format
    let range : NativeSampleRange := ⟨_, c.signed, dst.precision, _, _, rfl, rfl⟩
    have fits : -2147483648 ≤ range.lo ∧ range.hi ≤ 2147483647 := by
      have hv := dst.valid
      simp only [hs, Storage.matches, Bool.and_eq_true] at hv
      simpa [compact] using hv.2
    let q ← Assemble.blit p (narrowTile src range fits F) ox oy
    finish d c dst.precision (.narrow q)

/-! ### G.1 fused with placement (task 8.2l)

`writeComponent` shifts and clamps a whole tile-component plane, then copies its rows into the
output. The tile sources are still held by the caller, so the shift cannot run in place and
allocates one more plane per component. The compiled `writeComponentFast` reads the
reconstructed plane and stores each shifted sample directly at its output cell, without a
temporary plane; `writeComponent_eq_fast` proves the two equal (`@[csimp]`). -/

/-- `Assemble.blitRow` with `f` applied to each cell: the reference for `mapRowFast`. -/
def mapRow (f : Int32 → Int32) (src : Plane) : Nat → Nat → Nat → Plane → Plane
  | 0, _, _, dst => dst
  | k + 1, si, di, dst =>
    let dst :=
      if h1 : si < src.width * src.height then
        if h2 : di < dst.width * dst.height then dst.set di (f (src.get si h1)) h2 else dst
      else dst
    mapRow f src k (si + 1) (di + 1) dst

/-- Applies `f` in place to the cells of `d` from byte offset `o` to `e`. -/
@[specialize] def mapRun (f : Int32 → Int32) (e : USize) (d : ByteArray) (o : USize)
    (hd : d.size < USize.size)
    (inv : ∃ k, e.toNat = o.toNat + 4 * k ∧ e.toNat ≤ d.size) : ByteArray :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ d.size := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨k, _, _⟩ := inv; omega
    have hs := size_storeCell d o (f (loadCell d o h hd)) h hd
    mapRun f e (storeCell d o (f (loadCell d o h hd)) h hd) (o + 4) (hs ▸ hd) (by
        have := USize.lt_iff_toNat_lt.mp lt
        obtain ⟨k, _, _⟩ := inv
        exact ⟨k - 1, by rw [offset_next h hd]; omega, by rw [hs]; omega⟩)
  else d
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hd]; omega

/-- A cell's byte offset as a machine word. -/
private theorem wordOffset {n i : Nat} (h : 4 * i ≤ n) (hz : n ≤ 4294967295) :
    (4 * i).toUSize.toNat = 4 * i :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h (addressable hz))

/-- Reference loop of `mapRun`: `f` applied to the `k` cells from index `i`. -/
def mapCells (f : Int32 → Int32) : Nat → Nat → Plane → Plane
  | 0, _, p => p
  | k + 1, i, p =>
    mapCells f k (i + 1) (if h : i < p.width * p.height then p.set i (f (p.get i h)) h else p)

private theorem set_size (p : Plane) (i : Nat) (v : Int32) (h : i < p.width * p.height) :
    (p.set i v h).data.size = p.data.size := by rw [Plane.size_eq, Plane.size_eq]; rfl

/-- `mapRun` computes the bytes of `mapCells`. -/
private theorem mapRun_eq (f : Int32 → Int32) (e : USize) : ∀ (k i : Nat) (p : Plane) (o : USize)
    (hd : p.data.size < USize.size) (inv : ∃ k, e.toNat = o.toNat + 4 * k ∧ e.toNat ≤ p.data.size),
    o.toNat = 4 * i → e.toNat = 4 * (i + k) →
    mapRun f e p.data o hd inv = (mapCells f k i p).data
  | 0, i, p, o, hd, inv, ho, he => by
    have lt : ¬ o < e := fun c => by have := USize.lt_iff_toNat_lt.mp c; omega
    unfold mapRun
    simp only [lt, ↓reduceDIte, mapCells]
  | k + 1, i, p, o, hd, inv, ho, he => by
    have lt : o < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have hs := p.size_eq
    have h : o.toNat + 4 ≤ p.data.size := by obtain ⟨_, _, _⟩ := inv; omega
    have hi : i < p.width * p.height := by omega
    unfold mapRun
    simp only [lt, ↓reduceDIte, mapCells, hi]
    rw [← mapRun_eq f e k (i + 1) (p.set i (f (p.get i hi)) hi) (o + 4)
      (by rw [set_size]; exact hd)
      ⟨k, by rw [offset_next h hd]; omega, by rw [set_size]; obtain ⟨_, _, h⟩ := inv; exact h⟩
      (by rw [offset_next h hd]; omega) (by omega)]
    congr 1
    rw [load_eq_get p i hi o ho h hd, store_eq_set p i _ hi o ho h hd]

/-- Writes to different cells commute. -/
private theorem set_comm (p : Plane) (i j : Nat) (v w : Int32) (hi : i < p.width * p.height)
    (hj : j < p.width * p.height) (ne : i ≠ j) :
    (p.set i v hi).set j w hj = (p.set j w hj).set i v hi := by
  refine Plane.ext_data rfl rfl (ByteArray.ext (Array.ext (by simp [Plane.set, ByteArray.set]) ?_))
  intro n h1 h2
  simp only [Plane.set, ByteArray.set, Array.getElem_set]
  repeat' split
  all_goals first | rfl | omega

/-- A second write to a cell replaces the first. -/
private theorem set_set (p : Plane) (i : Nat) (v w : Int32) (hi : i < p.width * p.height) :
    (p.set i v hi).set i w hi = p.set i w hi := by
  refine Plane.ext_data rfl rfl (ByteArray.ext (Array.ext (by simp [Plane.set, ByteArray.set]) ?_))
  intro n h1 h2
  simp only [Plane.set, ByteArray.set, Array.getElem_set]
  repeat' split
  all_goals first | rfl | omega

private theorem blitRow_dims (src : Plane) : ∀ (k si di : Nat) (d : Plane),
    (Assemble.blitRow src k si di d).width = d.width ∧
    (Assemble.blitRow src k si di d).height = d.height
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, si, di, d => by
    simp only [Assemble.blitRow]
    obtain ⟨h1, h2⟩ := blitRow_dims src k (si + 1) (di + 1)
      (if h1 : si < src.width * src.height then
        if h2 : di < d.width * d.height then d.set di (src.get si h1) h2 else d else d)
    rw [h1, h2]
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem mapCells_dims (f : Int32 → Int32) : ∀ (k i : Nat) (p : Plane),
    (mapCells f k i p).width = p.width ∧ (mapCells f k i p).height = p.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, i, p => by
    simp only [mapCells]
    obtain ⟨h1, h2⟩ := mapCells_dims f k (i + 1)
      (if h : i < p.width * p.height then p.set i (f (p.get i h)) h else p)
    rw [h1, h2]
    split <;> exact ⟨rfl, rfl⟩

/-- A row copy commutes with a write before its run. -/
private theorem blitRow_set (src : Plane) : ∀ (k si di : Nat) (d : Plane) (j : Nat) (v : Int32)
    (hj : j < d.width * d.height) (hj' : j < (Assemble.blitRow src k si di d).width *
      (Assemble.blitRow src k si di d).height), j < di →
    Assemble.blitRow src k si di (d.set j v hj) = (Assemble.blitRow src k si di d).set j v hj'
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k + 1, si, di, d, j, v, hj, hj', lt => by
    simp only [Assemble.blitRow] at hj' ⊢
    by_cases h1 : si < src.width * src.height
    · by_cases h2 : di < d.width * d.height
      · have h2' : di < (d.set j v hj).width * (d.set j v hj).height := h2
        simp only [h1, h2, h2', ↓reduceDIte] at hj' ⊢
        rw [set_comm d j di v _ hj h2 (by omega)]
        exact blitRow_set src k (si + 1) (di + 1) (d.set di (src.get si h1) h2) j v hj (by rw [(blitRow_dims ..).1, (blitRow_dims ..).2]; exact hj) (by omega)
      · have h2' : ¬ di < (d.set j v hj).width * (d.set j v hj).height := h2
        simp only [h1, h2, h2', ↓reduceDIte] at hj' ⊢
        exact blitRow_set src k (si + 1) (di + 1) _ j v hj (by rw [(blitRow_dims ..).1, (blitRow_dims ..).2]; exact hj) (by omega)
    · simp only [h1, ↓reduceDIte] at hj' ⊢
      exact blitRow_set src k (si + 1) (di + 1) _ j v hj (by rw [(blitRow_dims ..).1, (blitRow_dims ..).2]; exact hj) (by omega)

/-- One step of `mapCells` on a cell just written. -/
private theorem step_set (f : Int32 → Int32) (p q : Plane) (i : Nat) (v : Int32)
    (h : i < q.width * q.height) (e : p = q.set i v h) :
    (if h : i < p.width * p.height then p.set i (f (p.get i h)) h else p) = q.set i (f v) h := by
  subst e
  have h' : i < (q.set i v h).width * (q.set i v h).height := h
  simp only [h', ↓reduceDIte]
  rw [Plane.get_set_self, set_set]

/-- Copying a run and then applying `f` to it is `mapRow`. -/
private theorem mapCells_blitRow (f : Int32 → Int32) (src : Plane) : ∀ (k si di : Nat) (d : Plane),
    si + k ≤ src.width * src.height → di + k ≤ d.width * d.height →
    mapCells f k di (Assemble.blitRow src k si di d) = mapRow f src k si di d
  | 0, _, _, _, _, _ => rfl
  | k + 1, si, di, d, hs, hd => by
    have h1 : si < src.width * src.height := by omega
    have h2 : di < d.width * d.height := by omega
    have h3 : di < (Assemble.blitRow src k (si + 1) (di + 1) d).width *
        (Assemble.blitRow src k (si + 1) (di + 1) d).height := by
      rw [(blitRow_dims ..).1, (blitRow_dims ..).2]; exact h2
    have e : Assemble.blitRow src (k + 1) si di d =
        (Assemble.blitRow src k (si + 1) (di + 1) d).set di (src.get si h1) h3 := by
      simp only [Assemble.blitRow, h1, h2, ↓reduceDIte]
      exact blitRow_set src k (si + 1) (di + 1) d di _ h2 h3 (by omega)
    simp only [mapRow, h1, h2, ↓reduceDIte]
    rw [← mapCells_blitRow f src k (si + 1) (di + 1) (d.set di (f (src.get si h1)) h2) (by omega)
      (by change di + 1 + k ≤ d.width * d.height; omega),
      blitRow_set src k (si + 1) (di + 1) d di _ h2 h3 (by omega)]
    exact congrArg (mapCells f k (di + 1)) (step_set f _ _ di _ h3 e)

/-- `mapRow` copies from the plane that `f` was mapped over. -/
private theorem mapRow_eq (f : Int32 → Int32) (src src' : Plane) (hw : src'.width = src.width)
    (hh : src'.height = src.height)
    (hv : ∀ i (h : i < src.width * src.height) (h' : i < src'.width * src'.height),
      src'.get i h' = f (src.get i h)) : ∀ (k si di : Nat) (d : Plane),
    mapRow f src k si di d = Assemble.blitRow src' k si di d
  | 0, _, _, _ => rfl
  | k + 1, si, di, d => by
    simp only [mapRow, Assemble.blitRow]
    rw [mapRow_eq f src src' hw hh hv k]
    congr 1
    by_cases h1 : si < src.width * src.height
    · have h1' : si < src'.width * src'.height := by rw [hw, hh]; exact h1
      simp only [h1, h1', ↓reduceDIte, hv si h1 h1']
    · have h1' : ¬ si < src'.width * src'.height := by rw [hw, hh]; exact h1
      simp only [h1, h1', ↓reduceDIte]

/-- `mapCells` through `mapRun`, for a run inside a plane of less than 4 GiB. -/
@[specialize] def mapSpan (f : Int32 → Int32) (k i : Nat) (p : Plane)
    (h : i + k ≤ p.width * p.height ∧ p.data.size ≤ 4294967295) : Plane :=
  match p, h with
  | ⟨w, ht, d, e⟩, h =>
    have h1 : i + k ≤ w * ht := h.1
    have hz : d.size ≤ 4294967295 := h.2
    have e1 := wordOffset (n := d.size) (i := i + k) (by omega) hz
    have e2 := wordOffset (n := d.size) (i := i) (by omega) hz
    ⟨w, ht, mapRun f (4 * (i + k)).toUSize d (4 * i).toUSize (addressable hz)
      ⟨k, by omega, by omega⟩, by
        rw [mapRun_eq f _ k i ⟨w, ht, d, e⟩ _ _ _ e2 e1, Plane.size_eq, (mapCells_dims ..).1,
          (mapCells_dims ..).2]⟩

private theorem mapSpan_eq (f : Int32 → Int32) (k i : Nat) (p : Plane)
    (h : i + k ≤ p.width * p.height ∧ p.data.size ≤ 4294967295) :
    mapSpan f k i p h = mapCells f k i p := by
  obtain ⟨w, ht, d, e⟩ := p
  have h1 : i + k ≤ w * ht := h.1
  have hz : d.size ≤ 4294967295 := h.2
  exact Plane.ext_data (mapCells_dims f k i ⟨w, ht, d, e⟩).1.symm
    (mapCells_dims f k i ⟨w, ht, d, e⟩).2.symm
    (mapRun_eq f _ k i ⟨w, ht, d, e⟩ _ _ _ (wordOffset (n := d.size) (by omega) hz)
      (wordOffset (n := d.size) (by omega) hz))

/-- `mapRow` as a row copy (`Assemble.blitRow`, one byte-slice copy) followed by `mapSpan` on
the copied run, when the run lies inside both planes. -/
@[specialize] def mapRowFast (f : Int32 → Int32) (src : Plane) (k si di : Nat) (dst : Plane) : Plane :=
  if h : si + k ≤ src.width * src.height ∧ di + k ≤ dst.width * dst.height ∧
      dst.width * dst.height ≤ 1073741823 then
    mapSpan f k di (Assemble.blitRow src k si di dst) (by
      rw [Plane.size_eq, (blitRow_dims ..).1, (blitRow_dims ..).2]; omega)
  else mapRow f src k si di dst

/-- `mapRowFast` computes `mapRow`. -/
theorem mapRowFast_eq (f : Int32 → Int32) (src : Plane) (k si di : Nat) (dst : Plane) :
    mapRowFast f src k si di dst = mapRow f src k si di dst := by
  unfold mapRowFast
  split
  · rename_i h
    rw [mapSpan_eq, mapCells_blitRow f src k si di dst h.1 h.2.1]
  · rfl

/-- `Assemble.blitRows` with `f` applied to each cell. -/
@[specialize] def mapRows (f : Int32 → Int32) (src : Plane) (ox oy : Nat) : Nat → Nat → Plane → Plane
  | 0, _, dst => dst
  | k + 1, y, dst =>
    let di := (oy + y) * dst.width + ox
    mapRows f src ox oy k (y + 1) (mapRowFast f src src.width (y * src.width) di dst)

/-- `Assemble.blit` of `f` mapped over `src`; refuses exactly when `Assemble.blit` does. -/
@[specialize] def blitMap (f : Int32 → Int32) (dst src : Plane) (ox oy : Nat) : Except Error Plane :=
  if ox + src.width ≤ dst.width ∧ oy + src.height ≤ dst.height then
    .ok (mapRows f src ox oy src.height 0 dst)
  else Assemble.blit dst src ox oy

/-- Shift, clamp and place a compact component (`Assemble.blit` of `narrowTile`). -/
def placeNarrow (p : Plane) (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F ox oy : Nat) : Except Error Plane :=
  match src with
  | .plane s =>
    match MCT.DcShift.make r.signed r.depth F with
    | .ok ⟨signed, depth, F', off, lo, hi, half, sh⟩ =>
      if F = 0 then
        blitMap (fun x => MCT.DcShift.rev ⟨signed, depth, F', off, lo, hi, half, sh⟩ x) p s ox oy
      else
        blitMap (fun x => MCT.DcShift.irrev ⟨signed, depth, F', off, lo, hi, half, sh⟩ x) p s ox oy
    | .error _ => Assemble.blit p (exactTile (.plane s) r fits F) ox oy
  | .exact w h f => Assemble.blit p (exactTile (.exact w h f) r fits F) ox oy

/-- `writeComponent` with compact components placed by `placeNarrow`. -/
def writeComponentFast (L : Limits) (dst : OutputComponent) (r : Rect) (F : Nat) (src : Source) :
    Except Error OutputComponent := do
  let d := dst.rect
  if !fitsTile d r src then
    throw (.malformed (.at .decode) "tile-component shape or offset outside the reduced image")
  let ox := r.x0 - d.x0
  let oy := r.y0 - d.y0
  match hs : dst.storage with
  | .wide p =>
    let q ← WideOutput.blit L (.at .decode) p src.width src.height ox oy F src.read
    finish d dst.format dst.precision (.wide q)
  | .narrow p =>
    L.check (.at .decode) .workSamples (d.width * d.height)
    L.check (.at .decode) .decodedBytes (d.width * d.height * bytesPerSample dst.format.depth.toNat)
    let c := dst.format
    let range : NativeSampleRange := ⟨_, c.signed, dst.precision, _, _, rfl, rfl⟩
    have fits : -2147483648 ≤ range.lo ∧ range.hi ≤ 2147483647 := by
      have hv := dst.valid
      simp only [hs, Storage.matches, Bool.and_eq_true] at hv
      simpa [compact] using hv.2
    let q ← placeNarrow p src range fits F ox oy
    finish d c dst.precision (.narrow q)

private theorem map1_dims {N : Nat} (f : Int32 → Int32) (b : DWT53.Buf N) (i : Nat) :
    (MCT.map1 f b i).1.width = b.1.width ∧ (MCT.map1 f b i).1.height = b.1.height := by
  unfold MCT.map1
  split
  · exact map1_dims f _ (i + 1)
  · exact ⟨rfl, rfl⟩
termination_by N - i

/-- `blitMap f` places the plane that `f` was mapped over. -/
private theorem blitMap_eq (f : Int32 → Int32) (dst src : Plane) (ox oy : Nat) :
    blitMap f dst src ox oy =
      Assemble.blit dst (MCT.map1 f (N := src.width * src.height) ⟨src, rfl⟩ 0).1 ox oy := by
  obtain ⟨hw, hh⟩ := map1_dims f (N := src.width * src.height) ⟨src, rfl⟩ 0
  have hv (i : Nat) (h : i < src.width * src.height)
      (h' : i < (MCT.map1 f (N := src.width * src.height) ⟨src, rfl⟩ 0).1.width *
        (MCT.map1 f (N := src.width * src.height) ⟨src, rfl⟩ 0).1.height) :
      (MCT.map1 f (N := src.width * src.height) ⟨src, rfl⟩ 0).1.get i h' = f (src.get i h) := by
    have g := MCT.map1_get f (N := src.width * src.height) ⟨src, rfl⟩ 0 i h
    simp only [Nat.not_lt_zero, ↓reduceIte] at g
    exact g
  generalize (MCT.map1 f (N := src.width * src.height) ⟨src, rfl⟩ 0).1 = m at hw hh hv
  simp only at hw hh
  have rows : ∀ (k y : Nat) (d : Plane), mapRows f src ox oy k y d = Assemble.blitRows m ox oy k y d := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro y d
      simp only [mapRows, Assemble.blitRows]
      rw [mapRowFast_eq, mapRow_eq f src m hw hh hv, ih, hw]
  unfold blitMap Assemble.blit
  rw [hw, hh, rows]
  split
  · rfl
  · rfl

/-- `placeNarrow` places the tile that `narrowTile` reconstructs. -/
theorem placeNarrow_eq (p : Plane) (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F ox oy : Nat) :
    placeNarrow p src r fits F ox oy = Assemble.blit p (narrowTile src r fits F) ox oy := by
  cases src with
  | exact => rfl
  | plane s =>
    simp only [placeNarrow, narrowTile]
    cases MCT.DcShift.make r.signed r.depth F with
    | error => rfl
    | ok dc =>
      simp only
      split <;> exact blitMap_eq _ p s ox oy

/-- The compiled decoder runs `writeComponentFast`; proofs about `writeComponent` are unchanged. -/
@[csimp] theorem writeComponent_eq_fast : @writeComponent = @writeComponentFast := by
  funext L dst r F src
  unfold writeComponent writeComponentFast
  simp only [placeNarrow_eq]

/-- Write all post-MCT planes of one tile. Use the layout and coding already obtained
from `Progression.Layout.ofHeader`; the ICT uses the shared scale of the first three
components. Reconstruction at a different fixed-point scale supplies the actual number
of fractional bits per irreversible component. Reversible inputs always have scale one.
The indexed traversal consumes each destination backing in place. -/
def writeTile (L : Limits) (s : SIZ) (reduce : Nat) (g : Progression.Layout) (coding : Coding)
    (dst : Array OutputComponent) (planes : Array Source)
    (irrevBits : Nat → Nat := Assemble.fracBitsOf s (coding.mctApplies s)) :
    Except Error (Array OutputComponent) := do
  L.check (.at .decode) .decompLevels reduce
  if h : dst.size = s.components.size ∧ dst.size = g.numComps ∧ dst.size = planes.size then
    dst.mapFinIdxM fun i d hi => do
      let tc := g.comp i
      let c := s.components[i]'(h.1 ▸ hi)
      if d.format != c || d.rect != Assemble.reduceRect (compRect (imageRect s) c) reduce then
        throw (.malformed (.at .decode) "output component disagrees with SIZ or reduction")
      if reduce > tc.params.levels then
        throw (.unsupported (.at .decode) "resolution reduction exceeds tile-component levels")
      let F := if tc.params.transform == .reversible53 then 0 else irrevBits i
      writeComponent L d (Assemble.reduceRect tc.rect reduce) F (planes[i]'(h.2.2 ▸ hi))
  else throw (.malformed (.at .decode) "tile and output component counts disagree")

end JPEG2000.NativeOutput
