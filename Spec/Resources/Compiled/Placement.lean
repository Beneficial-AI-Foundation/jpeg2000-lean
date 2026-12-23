import JPEG2000.NativeOutput
import JPEG2000.Image

/-!
# Work of the compiled placement and packing loops (Plan.md §3 rule 3, §4 S3, §6; T.800 G.1)

Placement (task 8.2l): `writeComponentFast` copies each tile row to the output as a byte slice
and shifts and clamps it there, so a compact component needs no temporary plane. Packing:
`interleaveFast` fills the zeroed output buffer by byte columns, 1024 pixels at a time.

The meters repeat these loops with a counter. A visit is one cell loaded or stored by a loop, a
slice copy is charged per cell although it is one `memmove`, and each row, block and column adds
one unit. Inputs outside the machine-word ranges take the reference loop and are charged for it.
-/

namespace JPEG2000.Spec.Resources.Compiled

open JPEG2000 JPEG2000.Bytes JPEG2000.NativeOutput

/-! ## Placement -/

/-- `mapRun`, counting the cells. -/
def runCellsMeter (f : Int32 → Int32) (e : USize) (d : ByteArray) (o : USize)
    (hd : d.size < USize.size)
    (inv : ∃ k, e.toNat = o.toNat + 4 * k ∧ e.toNat ≤ d.size) : ByteArray × Nat :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ d.size := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨k, _, _⟩ := inv; omega
    have hs := size_storeCell d o (f (loadCell d o h hd)) h hd
    let q := runCellsMeter f e (storeCell d o (f (loadCell d o h hd)) h hd) (o + 4) (hs ▸ hd) (by
        have := USize.lt_iff_toNat_lt.mp lt
        obtain ⟨k, _, _⟩ := inv
        exact ⟨k - 1, by rw [offset_next h hd]; omega, by rw [hs]; omega⟩)
    (q.1, q.2 + 1)
  else (d, 0)
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h hd]; omega

/-- **The in-place shift of a placed row** visits each of its cells once and returns the bytes of
`mapRun`. -/
theorem mapRun_work (f : Int32 → Int32) (e : USize) (d : ByteArray) (o : USize)
    (hd : d.size < USize.size) (inv : ∃ k, e.toNat = o.toNat + 4 * k ∧ e.toNat ≤ d.size) :
    runCellsMeter f e d o hd inv = (mapRun f e d o hd inv, (e.toNat - o.toNat) / 4) := by
  fun_induction runCellsMeter with
  | case1 d o hd inv lt h hs q ih =>
    rw [mapRun, dite_eq_left_of_eq_true (eq_true lt)]
    rw [offset_next h hd] at ih
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    have := USize.lt_iff_toNat_lt.mp lt
    obtain ⟨k, _, _⟩ := inv
    dsimp only at i2 ⊢; omega
  | case2 d o hd inv lt =>
    rw [mapRun, dite_eq_right_of_eq_false (eq_false lt)]
    have : ¬ o.toNat < e.toNat := fun c => lt (USize.lt_iff_toNat_lt.mpr c)
    exact Prod.ext rfl (by dsimp only; omega)

/-- Cells `mapSpan` visits. -/
def spanVisits (f : Int32 → Int32) (k i : Nat) (p : Plane)
    (h : i + k ≤ p.width * p.height ∧ p.data.size ≤ 4294967295) : Nat :=
  have hs := p.size_eq
  have word (n : Nat) (hn : 4 * n ≤ p.data.size) : (4 * n).toUSize.toNat = 4 * n :=
    USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hn (addressable h.2))
  have e1 := word (i + k) (by omega)
  have e2 := word i (by omega)
  (runCellsMeter f (4 * (i + k)).toUSize p.data (4 * i).toUSize (addressable h.2)
    ⟨k, by omega, by omega⟩).2

private theorem span_visits (f : Int32 → Int32) (k i : Nat) (p : Plane)
    (h : i + k ≤ p.width * p.height ∧ p.data.size ≤ 4294967295) : spanVisits f k i p h = k := by
  have hs := p.size_eq
  have word (n : Nat) (hn : 4 * n ≤ p.data.size) : (4 * n).toUSize.toNat = 4 * n :=
    USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hn (addressable h.2))
  have e1 := word (i + k) (by omega)
  have e2 := word i (by omega)
  unfold spanVisits
  dsimp only
  rw [mapRun_work]
  dsimp only
  omega

private theorem copy_dims (src : Plane) (k si di : Nat) (d : Plane) :
    (Assemble.blitRow src k si di d).width = d.width ∧
      (Assemble.blitRow src k si di d).height = d.height := by
  rw [Assemble.blitRow_eq_fast]
  unfold Assemble.blitRowFast
  split
  · exact ⟨rfl, rfl⟩
  · induction k generalizing si di d with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [Assemble.blitRow]
      have step (e : Plane) (hw : e.width = d.width) (hh : e.height = d.height) :
          (Assemble.blitRow src k (si + 1) (di + 1) e).width = d.width ∧
            (Assemble.blitRow src k (si + 1) (di + 1) e).height = d.height := by
        obtain ⟨a, b⟩ := ih (si + 1) (di + 1) e (by rw [hw, hh]; omega)
        exact ⟨a.trans hw, b.trans hh⟩
      split
      · split <;> exact step _ rfl rfl
      · exact step _ rfl rfl

/-- `mapRowFast` with its cell visits: the slice copy, then the map over the copied run. -/
def placeRowMeter (f : Int32 → Int32) (src : Plane) (k si di : Nat) (dst : Plane) : Plane × Nat :=
  if h : si + k ≤ src.width * src.height ∧ di + k ≤ dst.width * dst.height ∧
      dst.width * dst.height ≤ 1073741823 then
    have hs : di + k ≤ (Assemble.blitRow src k si di dst).width *
        (Assemble.blitRow src k si di dst).height ∧
        (Assemble.blitRow src k si di dst).data.size ≤ 4294967295 := by
      rw [Plane.size_eq, (copy_dims ..).1, (copy_dims ..).2]; omega
    (mapSpan f k di (Assemble.blitRow src k si di dst) hs,
      k + spanVisits f k di (Assemble.blitRow src k si di dst) hs)
  else (mapRow f src k si di dst, k)

private theorem placeRow_work (f : Int32 → Int32) (src : Plane) (k si di : Nat) (dst : Plane) :
    (placeRowMeter f src k si di dst).1 = mapRowFast f src k si di dst ∧
      (placeRowMeter f src k si di dst).2 ≤ 2 * k := by
  unfold placeRowMeter mapRowFast
  split
  · exact ⟨rfl, by dsimp only; rw [span_visits]; omega⟩
  · exact ⟨rfl, by dsimp only; omega⟩

/-- `mapRows` with its row and cell visits. -/
def placeRowsMeter (f : Int32 → Int32) (src : Plane) (ox oy : Nat) : Nat → Nat → Plane → Plane × Nat
  | 0, _, dst => (dst, 0)
  | k + 1, y, dst =>
    let r := placeRowMeter f src src.width (y * src.width) ((oy + y) * dst.width + ox) dst
    let q := placeRowsMeter f src ox oy k (y + 1) r.1
    (q.1, r.2 + q.2 + 1)

private theorem placeRows_work (f : Int32 → Int32) (src : Plane) (ox oy k y : Nat) (dst : Plane) :
    (placeRowsMeter f src ox oy k y dst).1 = mapRows f src ox oy k y dst ∧
      (placeRowsMeter f src ox oy k y dst).2 ≤ k * (1 + 2 * src.width) := by
  induction k generalizing y dst with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨e, b⟩ := placeRow_work f src src.width (y * src.width) ((oy + y) * dst.width + ox) dst
    obtain ⟨e', b'⟩ := ih (y + 1) (placeRowMeter f src src.width (y * src.width)
      ((oy + y) * dst.width + ox) dst).1
    refine ⟨?_, ?_⟩
    · simp only [placeRowsMeter, mapRows]; rw [e', e]
    · simp only [placeRowsMeter]; rw [Nat.succ_mul]; omega

/-- Cell visits and temporary bytes of one compact placement. -/
structure PlaceCost where
  /-- Cells and rows visited. -/
  visits : Nat
  /-- Bytes of temporary planes. -/
  bytes : Nat

/-- `blitMap` with its cost; a refused rectangle visits nothing. -/
def mapPlaceMeter (f : Int32 → Int32) (dst src : Plane) (ox oy : Nat) : Except Error Plane × PlaceCost :=
  if ox + src.width ≤ dst.width ∧ oy + src.height ≤ dst.height then
    let q := placeRowsMeter f src ox oy src.height 0 dst
    (.ok q.1, ⟨q.2, 0⟩)
  else (Assemble.blit dst src ox oy, ⟨0, 0⟩)

private theorem mapPlace_work (f : Int32 → Int32) (dst src : Plane) (ox oy : Nat) :
    (mapPlaceMeter f dst src ox oy).1 = blitMap f dst src ox oy ∧
      (mapPlaceMeter f dst src ox oy).2.visits ≤ src.height * (1 + 2 * src.width) ∧
      (mapPlaceMeter f dst src ox oy).2.bytes = 0 := by
  unfold mapPlaceMeter blitMap
  split
  · obtain ⟨e, b⟩ := placeRows_work f src ox oy src.height 0 dst
    exact ⟨congrArg Except.ok e, b, rfl⟩
  · exact ⟨rfl, Nat.zero_le _, rfl⟩

/-- Cost of the branch that first materialises the exact tile: one fill visit per cell, then a
row copy, with the tile as temporary storage. -/
private def exactCost (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F : Nat) : PlaceCost :=
  ⟨src.width * src.height + src.height * (1 + src.width), (exactTile src r fits F).data.size⟩

/-- `placeNarrow` with its cost. -/
def placeMeter (p : Plane) (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F ox oy : Nat) :
    Except Error Plane × PlaceCost :=
  match src with
  | .plane s =>
    match MCT.DcShift.make r.signed r.depth F with
    | .ok dc =>
      if F = 0 then mapPlaceMeter (fun x => MCT.DcShift.rev dc x) p s ox oy
      else mapPlaceMeter (fun x => MCT.DcShift.irrev dc x) p s ox oy
    | .error _ => (Assemble.blit p (exactTile (.plane s) r fits F) ox oy, exactCost (.plane s) r fits F)
  | .exact w h f =>
    (Assemble.blit p (exactTile (.exact w h f) r fits F) ox oy, exactCost (.exact w h f) r fits F)

private theorem fill_dims {N : Nat} (f : Fin N → Int32) (n : Nat) (hn : n ≤ N) (b : DWT53.Buf N) :
    (fill f n hn b).1.data.size = 4 * N := by
  rw [Plane.size_eq, (fill f n hn b).2]

/-- **The compiled placement of a compact component** returns the outcome of `placeNarrow`, the
only loop `writeComponentFast` changes. For a `w × h` tile component it makes at most
`h · (1 + 2w)` visits. A packed source with fixed-width G.1 parameters needs no temporary plane;
any other source materialises one, four bytes per cell. -/
theorem place_work (p : Plane) (src : Source) (r : NativeSampleRange)
    (fits : -2147483648 ≤ r.lo ∧ r.hi ≤ 2147483647) (F ox oy : Nat) :
    let m := placeMeter p src r fits F ox oy
    m.1 = placeNarrow p src r fits F ox oy ∧
      m.2.visits ≤ src.height * (1 + 2 * src.width) ∧
      m.2.bytes ≤ 4 * (src.width * src.height) ∧
      (∀ s dc, src = .plane s → MCT.DcShift.make r.signed r.depth F = .ok dc → m.2.bytes = 0) := by
  have ex (s : Source) : (exactCost s r fits F).visits ≤ s.height * (1 + 2 * s.width) ∧
      (exactCost s r fits F).bytes ≤ 4 * (s.width * s.height) := by
    refine ⟨?_, Nat.le_of_eq (fill_dims ..)⟩
    unfold exactCost
    dsimp only
    rw [Nat.mul_comm s.width, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  cases src with
  | exact w h f =>
    exact ⟨rfl, (ex _).1, (ex _).2, fun _ _ e => by contradiction⟩
  | plane s =>
    simp only [placeMeter, placeNarrow]
    cases hm : MCT.DcShift.make r.signed r.depth F with
    | error e => exact ⟨rfl, (ex _).1, (ex _).2, fun _ _ _ e => by contradiction⟩
    | ok dc =>
      dsimp only
      split
      · obtain ⟨a, b, c⟩ := mapPlace_work (fun x => MCT.DcShift.rev dc x) p s ox oy
        exact ⟨a, b, by omega, fun _ _ _ _ => c⟩
      · obtain ⟨a, b, c⟩ := mapPlace_work (fun x => MCT.DcShift.irrev dc x) p s ox oy
        exact ⟨a, b, by omega, fun _ _ _ _ => c⟩

/-! ## Packing -/

/-- `fillColumn`, counting the output bytes. -/
def columnMeter (g : Int32 → UInt8) {K c m S : Nat} (a : ByteArray) (e step : USize)
    (ha : a.size < USize.size) (he : e.toNat = 4 * m) (hm : 4 * m ≤ a.size)
    (hK : step.toNat = K) (hc : c < K) (hS : m * K ≤ S) (hz : S + K < USize.size)
    (out : { b : ByteArray // b.size = S }) (o j : USize)
    (inv : ∃ i, i ≤ m ∧ o.toNat = 4 * i ∧ j.toNat = i * K + c) :
    { b : ByteArray // b.size = S } × Nat :=
  if lt : o < e then
    have h : o.toNat + 4 ≤ a.size := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨i, _, _, _⟩ := inv; omega
    have hj : j.toNat < S := by
      have := USize.lt_iff_toNat_lt.mp lt
      obtain ⟨i, _, h1, h2⟩ := inv
      have h3 : (i + 1) * K ≤ m * K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.succ_mul] at h3; omega
    let q := columnMeter g a e step ha he hm hK hc hS hz
      ⟨out.1.uset j (g (loadCell a o h ha)) (by rw [out.2]; exact hj),
        (Array.size_set ..).trans out.2⟩ (o + 4) (j + step) (by
        have := USize.lt_iff_toNat_lt.mp lt
        obtain ⟨i, _, h1, h2⟩ := inv
        refine ⟨i + 1, by omega, by rw [offset_next h ha]; omega, ?_⟩
        rw [offset_add (n := S + K) (by omega) hz, Nat.succ_mul]; omega)
    (q.1, q.2 + 1)
  else (out, 0)
termination_by e.toNat - o.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp lt
  rw [offset_next h ha]; omega

/-- **A byte column** is written once per pixel, from one cell read each, as `fillColumn`. -/
theorem column_work (g : Int32 → UInt8) {K c m S : Nat} (a : ByteArray) (e step : USize)
    (ha : a.size < USize.size) (he : e.toNat = 4 * m) (hm : 4 * m ≤ a.size)
    (hK : step.toNat = K) (hc : c < K) (hS : m * K ≤ S) (hz : S + K < USize.size)
    (out : { b : ByteArray // b.size = S }) (o j : USize)
    (inv : ∃ i, i ≤ m ∧ o.toNat = 4 * i ∧ j.toNat = i * K + c) :
    columnMeter g a e step ha he hm hK hc hS hz out o j inv =
      (fillColumn g a e step ha he hm hK hc hS hz out o j inv, m - o.toNat / 4) := by
  fun_induction columnMeter with
  | case1 out o j inv lt h hj q ih =>
    rw [fillColumn, dite_eq_left_of_eq_true (eq_true lt)]
    rw [offset_next h ha] at ih
    refine Prod.ext (congrArg Prod.fst ih :) ?_
    have i2 : q.2 = _ := congrArg Prod.snd ih
    have := USize.lt_iff_toNat_lt.mp lt
    dsimp only at i2 ⊢; omega
  | case2 out o j inv lt =>
    rw [fillColumn, dite_eq_right_of_eq_false (eq_false lt)]
    have : ¬ o.toNat < e.toNat := fun c => lt (USize.lt_iff_toNat_lt.mpr c)
    exact Prod.ext rfl (by dsimp only; omega)

/-- `fillColumns` with its column and byte visits. -/
def columnsMeter {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi ≤ n) :
    (cs : List ByteColumn) → (∀ p ∈ cs, p.1.data.size = 4 * n) → (c : Nat) → c + cs.length = K →
    { b : ByteArray // b.size = S } → { b : ByteArray // b.size = S } × Nat
  | [], _, _, _, out => (out, 0)
  | (p, s, sh) :: rest, hp, c, hc, out =>
    have hd : p.data.size = 4 * n := hp _ (List.mem_cons_self ..)
    have hc' : c < K := by simp only [List.length_cons] at hc; omega
    have hk : hi * K ≤ n * K := Nat.mul_le_mul_right K hh
    have lk : lo * K ≤ hi * K := Nat.mul_le_mul_right K hl
    have e4 (i : Nat) (h : i ≤ n) : (4 * i).toUSize.toNat = 4 * i :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hn)
    have inv : ∃ i, i ≤ hi ∧ (4 * lo).toUSize.toNat = 4 * i ∧ (lo * K + c).toUSize.toNat = i * K + c :=
      ⟨lo, hl, e4 lo (by omega),
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : lo * K + c ≤ S + K) hz)⟩
    let r := columnMeter (fun v => columnByte s sh v) p.data
      (4 * hi).toUSize step (hd ▸ hn) (e4 hi hh) (by omega) hK hc' (by omega) hz out
      (4 * lo).toUSize (lo * K + c).toUSize inv
    let q := columnsMeter step hK hS hz hn lo hi hl hh rest
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (c + 1)
      (by simp only [List.length_cons] at hc; omega) r.1
    (q.1, r.2 + q.2 + 1)

private theorem columns_work {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (lo hi : Nat) (hl : lo ≤ hi) (hh : hi ≤ n) :
    ∀ (cs : List ByteColumn) (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (c : Nat) (hc : c + cs.length = K)
      (out : { b : ByteArray // b.size = S }),
    columnsMeter step hK hS hz hn lo hi hl hh cs hp c hc out =
      (fillColumns step hK hS hz hn lo hi hl hh cs hp c hc out, cs.length * (hi - lo + 1))
  | [], _, _, _, _ => by simp only [columnsMeter, fillColumns, List.length_nil, Nat.zero_mul]
  | (p, ⟨off, maxIn, ident, down, shift, mul, half, den⟩, sh) :: rest, hp, c, hc, out => by
    have e : (4 * lo).toUSize.toNat = 4 * lo :=
      USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hn)
    simp only [columnsMeter, fillColumns, column_work, e]
    rw [columns_work step hK hS hz hn lo hi hl hh rest]
    refine Prod.ext ?_ ?_
    · cases ident <;> rfl
    · simp only [List.length_cons, Nat.succ_mul]; omega

/-- `fillBlocks` with its block, column and byte visits. -/
def blocksMeter {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (cs : List ByteColumn)
    (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (hc : 0 + cs.length = K) (lo : Nat)
    (out : { b : ByteArray // b.size = S }) : { b : ByteArray // b.size = S } × Nat :=
  if h : lo < n then
    let r := columnsMeter step hK hS hz hn lo (min n (lo + columnBlock))
      (by simp only [columnBlock]; omega) (Nat.min_le_left ..) cs hp 0 hc out
    let q := blocksMeter step hK hS hz hn cs hp hc (min n (lo + columnBlock)) r.1
    (q.1, r.2 + q.2 + 1)
  else (out, 0)
termination_by n - lo
decreasing_by simp only [columnBlock]; omega

private theorem blocks_work {K n S : Nat} (step : USize) (hK : step.toNat = K) (hS : n * K ≤ S)
    (hz : S + K < USize.size) (hn : 4 * n < USize.size) (cs : List ByteColumn)
    (hp : ∀ p ∈ cs, p.1.data.size = 4 * n) (hc : 0 + cs.length = K) (lo : Nat)
    (out : { b : ByteArray // b.size = S }) :
    blocksMeter step hK hS hz hn cs hp hc lo out =
      (fillBlocks step hK hS hz hn cs hp hc lo out,
        (n - lo) * K + (n - lo + 1023) / 1024 * (K + 1)) := by
  fun_induction blocksMeter with
  | case1 lo out h r q ih =>
    rw [fillBlocks, dite_eq_left_of_eq_true (eq_true h)]
    have R : r = _ := columns_work ..
    have i1 : q.1 = _ := congrArg Prod.fst ih
    have i2 : q.2 = _ := congrArg Prod.snd ih
    refine Prod.ext (by dsimp only; rw [i1, R]) ?_
    have r2 : r.2 = _ := congrArg Prod.snd R
    dsimp only at i2 r2 ⊢
    rw [i2, r2, show cs.length = K by omega]
    simp only [columnBlock]
    generalize ht : min n (lo + 1024) = t
    have e1 : n - lo = (t - lo) + (n - t) := by omega
    have e2 : (n - lo + 1023) / 1024 = (n - t + 1023) / 1024 + 1 := by omega
    rw [e2, e1, Nat.add_mul (t - lo), Nat.succ_mul, Nat.mul_add K, Nat.mul_comm K]
    omega
  | case2 lo out h =>
    rw [fillBlocks, dite_eq_right_of_eq_false (eq_false h)]
    have : n - lo = 0 := by omega
    have z : (n - lo + 1023) / 1024 = 0 := by omega
    rw [z, this, Nat.zero_mul, Nat.zero_mul]

/-- Visits and buffer bytes of a packing call. -/
structure PackCost where
  /-- Zero-fill bytes, output bytes, and column, block and pixel steps. -/
  visits : Nat
  /-- Bytes of the one buffer allocated, which is the result. -/
  bytes : Nat

/-- `interleaveCompact` with its cost. The push loop, used when the sizes do not fit machine
words or a plane has the wrong size, is charged one step per pixel and per appended byte. -/
def packMeter (wide : Bool) (cs : List (Plane × Scaler)) (n size : Nat) : ByteArray × PackCost :=
  let cols := byteColumns wide cs
  if h : (∀ p ∈ cols, p.1.data.size = 4 * n) ∧ size = n * cols.length ∧
      size + cols.length ≤ 4294967295 ∧ 4 * n ≤ 4294967295 then
    let zero := pushZeros (ByteArray.emptyWithCapacity size) size
    let q := blocksMeter (S := size) cols.length.toUSize
      (USize.toNat_ofNat_of_lt' (addressable (by omega))) (Nat.le_of_eq h.2.1.symm)
      (addressable h.2.2.1) (addressable h.2.2.2) cols h.1 (Nat.zero_add _) 0
      ⟨zero, by rw [size_pushZeros]; exact Nat.zero_add _⟩
    (q.1.1, ⟨zero.size + q.2, zero.size⟩)
  else
    let out := interleaveLoop (fun p s i => s.apply ((p.get? i).getD 0)) wide cs
      (ByteArray.emptyWithCapacity size) 0 n
    (out, ⟨n * (1 + cols.length), out.size⟩)

/-- **The compiled packing loop** returns the buffer of `interleaveCompact`. With `K` output bytes
per pixel and `n` pixels it makes at most `2nK + ⌈n/1024⌉ (K + 1) + n` visits (zero fill
included), and its only allocation is the returned buffer. -/
theorem pack_work (wide : Bool) (cs : List (Plane × Scaler)) (n size : Nat) :
    let m := packMeter wide cs n size
    let K := (byteColumns wide cs).length
    m.1 = interleaveCompact wide cs n size ∧
      m.2.visits ≤ 2 * (n * K) + (n + 1023) / 1024 * (K + 1) + n ∧ m.2.bytes = m.1.size := by
  dsimp only [packMeter, interleaveCompact]
  split
  · rename_i h
    rw [blocks_work, size_pushZeros]
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only
      rw [show (ByteArray.emptyWithCapacity size).size = 0 from rfl, Nat.sub_zero]
      have := h.2.1
      omega
    · dsimp only
      rw [show (ByteArray.emptyWithCapacity size).size = 0 from rfl, Nat.zero_add]
      exact (Subtype.property (p := fun b : ByteArray => b.size = size) _).symm
  · refine ⟨rfl, ?_, rfl⟩
    dsimp only
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The number of output bytes per pixel is one per channel at 8 bits and two at 16. -/
theorem columns_count (wide : Bool) (cs : List (Plane × Scaler)) :
    (byteColumns wide cs).length = cs.length * (if wide then 2 else 1) := by
  induction cs with
  | nil => simp [byteColumns]
  | cons c cs ih =>
    unfold byteColumns at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
    cases wide <;> simp <;> omega

end JPEG2000.Spec.Resources.Compiled
