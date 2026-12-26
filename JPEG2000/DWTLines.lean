import JPEG2000.Bytes
import JPEG2000.Header

/-!
# Line loops shared by the compiled inverse 5/3 and 9/7 transforms

Plan.md §5.2 "DWT", §6 item 5; T.800 Annex F.3 (`IDWT` F.3.1, `2D_SR` F.3.2, `HOR_SR` F.3.4,
`VER_SR` F.3.5) on the Mallat layout described in `JPEG2000.DWT53`.

The two compiled transforms (`DWT53.idwt53Word`, `DWT97.idwt97Word`) differ only in the line
kernel, which runs `1D_SR` (F.3.6) on one loaded line and stores the result into the plane.
Everything around it is here, with the kernel `K : LineKernel` as a parameter:

* `Cells N`: the packed plane, read and written by `USize` cell index (`Cells.uget`,
  `Cells.uset`). Exact index arithmetic needs fewer than `2^30` cells.
* Loads: `copyStep` copies one strided run of cells into a line. `loadRowWord` is two such runs
  (low half, high half); `loadColsWord` is two `copyCols`, one `copyStep` per plane row.
* `rowsWord K`: per row, one `loadRowWord` and one `K` with stride 1.
* `colsWord K`: per batch of up to `batch` columns, one `loadColsWord`, then `colLinesTo K`,
  which runs one `K` per column with the plane width as stride.
* `levelWord K` is rows, then columns; `levelsWord K` runs the levels from the coarsest;
  `idwtWord K` allocates the one line buffer, a `Vector Int32` (boxed scalars, 8 bytes per
  entry) of `max width (batch · height)` entries, and falls back to the reference
  transform on larger planes.

The loops are `@[specialize K]`: each transform compiles its own copy with the kernel inlined, so
no closure is called and no cell is boxed. The loads take `K` too, although they do not call
it: their copies then sit in the caller's C file, where the C compiler inlines them (called
across files they cost 2.3 % more instructions on a large 5/3 decode).

Proofs: a `LineOp` says what a kernel leaves of a line and when all narrowings fit;
`Implements K L` ties a kernel to it. `RowCF`, `ColCF` and `LevelsCF` are the closed forms of a
row pass, a column pass and the whole transform. `levelsWord_cf` proves the last for every
kernel, and `idwtWord_eq` reduces "compiled = reference" to the same closed form of the
reference loops.
-/

/-! ## Buffers, level geometry and line indices

These keep the names they have throughout the project (`JPEG2000.DWT53.…`). -/

namespace JPEG2000.DWT53

open JPEG2000.Bytes
open JPEG2000.Header (Rect)

/-- A plane viewed as a flat buffer of exactly `n` cells (the size lives in the type, so
the loops below need no size lemmas; the subtype is erased at run time). -/
abbrev Buf (n : Nat) := { p : Plane // p.width * p.height = n }

/-- Reads cell `i` of a buffer (no run-time bounds check). -/
@[inline] def Buf.get {n : Nat} (b : Buf n) (i : Nat) (h : i < n) : Int32 :=
  b.1.get i (by rw [b.2]; exact h)

/-- Writes cell `i` of a buffer in place (no run-time bounds check). -/
@[inline] def Buf.set {n : Nat} (b : Buf n) (i : Nat) (v : Int32) (h : i < n) : Buf n :=
  ⟨b.1.set i v (by rw [b.2]; exact h), b.2⟩

/-- Reading a buffer cell after a write. -/
theorem Buf.get_set {N : Nat} (b : Buf N) (i : Nat) (v : Int32) (h : i < N) (j : Nat)
    (hj : j < N) : (b.set i v h).get j hj = if i = j then v else b.get j hj := by
  by_cases hij : i = j
  · subst hij
    simp only [Buf.get, Buf.set, ↓reduceIte]
    exact Plane.get_set_self _ _ _ _ _
  · simp only [Buf.get, Buf.set, hij, ↓reduceIte]
    exact Plane.get_set_ne _ _ _ _ _ _ hij

/-- Row-major index bound: `y < h → x < w → y·w + x < w·h`. -/
theorem idx_lt {x y w h : Nat} (hx : x < w) (hy : y < h) : y * w + x < w * h := by
  have : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right _ hy
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm w h]; omega

/-- Left neighbour of position `i` with the F-4 mirror at the start: `1` for `i = 0`. -/
@[inline] def lnb (i : Nat) : Nat := if i = 0 then 1 else i - 1

/-- Right neighbour of position `i < n` with the F-4 mirror at the end: `n − 2` for
`i = n − 1`. -/
@[inline] def rnb (n i : Nat) : Nat := if i + 1 < n then i + 1 else i - 1

/-- Source position (in the Mallat layout) of interleaved index `i` of a range starting at
absolute `a0` with `sn` low samples: `i/2` if `a0 + i` is even, else `sn + i/2`. -/
@[inline] def srcIdx (a0 sn i : Nat) : Nat := if (a0 + i) % 2 = 0 then i / 2 else sn + i / 2

/-- `srcIdx` stays in the range `[0, a1 − a0)` when `sn = ⌈a1/2⌉ − ⌈a0/2⌉`. -/
theorem srcIdx_lt {a0 a1 i : Nat} (hi : i < a1 - a0) :
    srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) i < a1 - a0 := by
  simp only [srcIdx]; split <;> omega

/-- Width of a column batch. -/
def batch : Nat := 8

/-- The next coarser resolution rectangle: `⌈· / 2⌉` on every coordinate (B-14/B-15). -/
def halfRect (r : Rect) : Rect :=
  { x0 := (r.x0 + 1) / 2, y0 := (r.y0 + 1) / 2, x1 := (r.x1 + 1) / 2, y1 := (r.y1 + 1) / 2 }

/-- The rectangle of resolution `NL − k`: `halfRect` applied `k` times to `tc`. -/
def halfN (tc : Rect) : Nat → Rect
  | 0 => tc
  | k + 1 => halfRect (halfN tc k)

/-- The rectangle of the plane is at least as wide/high as every coarser level. -/
theorem halfN_le (tc : Rect) (k : Nat) :
    (halfN tc k).x1 - (halfN tc k).x0 ≤ tc.x1 - tc.x0 ∧
    (halfN tc k).y1 - (halfN tc k).y0 ≤ tc.y1 - tc.y0 := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih => simp only [halfN, halfRect]; omega

end JPEG2000.DWT53

namespace JPEG2000.DWTLines

open JPEG2000.Bytes
open JPEG2000.Header (Rect)
open JPEG2000.DWT53 (Buf idx_lt lnb rnb srcIdx srcIdx_lt batch halfN halfN_le)

/-! ## Exact machine-word index arithmetic below `2^32` -/

/-- `USize` addition below `2^32` is exact. -/
theorem uadd {a b : USize} (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

/-- `USize` multiplication below `2^32` is exact. -/
theorem umul {a b : USize} (h : a.toNat * b.toNat < 4294967296) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [USize.toNat_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h USize.le_size)

/-- The word `0`. -/
theorem u0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- The word `1`. -/
theorem u1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- The word `2`. -/
theorem u2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- The word `3`. -/
theorem u3 : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- The word `4`. -/
theorem u4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- `a + 1`, exact. -/
theorem uadd1 {a : USize} (h : a.toNat < 4294967295) : (a + 1).toNat = a.toNat + 1 := by
  rw [uadd (by rw [u1]; omega), u1]

/-- `a + 2`, exact. -/
theorem uadd2 {a : USize} (h : a.toNat < 4294967294) : (a + 2).toNat = a.toNat + 2 := by
  rw [uadd (by rw [u2]; omega), u2]

/-- Byte offset `4·i + k` of byte `k` of cell `i`. -/
theorem ubyte {i k : USize} (h : i.toNat < 1073741824) (hk : k.toNat < 4) :
    (4 * i + k).toNat = 4 * i.toNat + k.toNat := by
  have e : (4 * i).toNat = 4 * i.toNat := by rw [umul (by rw [u4]; omega), u4]
  rw [uadd (by rw [e]; omega), e]

/-- Byte offset `4·i` of cell `i`. -/
theorem ubyte0 {i : USize} (h : i.toNat < 1073741824) : (4 * i).toNat = 4 * i.toNat := by
  rw [umul (by rw [u4]; omega), u4]

/-- Conversion of a number below `2^32` to a word is exact. -/
theorem ofNat_small {n : Nat} (h : n < 4294967296) : (USize.ofNat n).toNat = n :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

/-! ## Cells and lines -/

/-- The packed cells of a plane, without its dimensions. -/
abbrev Cells (N : Nat) := { a : ByteArray // a.size = 4 * N }

/-- Size of `ByteArray.uset`. -/
private theorem usize_set (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

/-- Overwrites position `i` of a line (in place when unique). -/
@[inline] def lineSet {T : Nat} (v : Vector Int32 T) (i : USize) (x : Int32) (h : i.toNat < T) :
    Vector Int32 T := ⟨v.toArray.uset i x (by rw [v.size_toArray]; exact h), by simp⟩

/-- Reads cell `i`. -/
@[inline] def Cells.uget {N : Nat} (d : Cells N) (i : USize) (h : i.toNat < N)
    (hN : N < 1073741824) : Int32 :=
  have hs := d.2
  let o := 4 * i
  let b0 := (d.1.uget o (by simp only [o]; rw [ubyte0 (by omega)]; omega)).toUInt32
  let b1 := (d.1.uget (o + 1) (by simp only [o]; rw [ubyte (by omega) (by rw [u1]; omega), u1]; omega)).toUInt32
  let b2 := (d.1.uget (o + 2) (by simp only [o]; rw [ubyte (by omega) (by rw [u2]; omega), u2]; omega)).toUInt32
  let b3 := (d.1.uget (o + 3) (by simp only [o]; rw [ubyte (by omega) (by rw [u3]; omega), u3]; omega)).toUInt32
  (b0 + b1 * (256 : UInt32) + b2 * (65536 : UInt32) + b3 * (16777216 : UInt32)).toInt32

/-- Writes cell `i` (in place when unique). -/
@[inline] def Cells.uset {N : Nat} (d : Cells N) (i : USize) (v : Int32) (h : i.toNat < N)
    (hN : N < 1073741824) : Cells N :=
  have hs := d.2
  let u := v.toUInt32
  let o := 4 * i
  let d0 := d.1.uset o u.toUInt8 (by simp only [o]; rw [ubyte0 (by omega)]; omega)
  let d1 := d0.uset (o + 1) (u >>> (8 : UInt32)).toUInt8
    (by simp only [o, d0, usize_set]; rw [ubyte (by omega) (by rw [u1]; omega), u1]; omega)
  let d2 := d1.uset (o + 2) (u >>> (16 : UInt32)).toUInt8
    (by simp only [o, d1, d0, usize_set]; rw [ubyte (by omega) (by rw [u2]; omega), u2]; omega)
  let d3 := d2.uset (o + 3) (u >>> (24 : UInt32)).toUInt8
    (by simp only [o, d2, d1, d0, usize_set]; rw [ubyte (by omega) (by rw [u3]; omega), u3]; omega)
  ⟨d3, by simp only [d3, d2, d1, d0, usize_set]; exact hs⟩

/-- The value fits in `Int32`. -/
@[inline] def fits (z : Int64) : Bool := z.toInt32.toInt64 == z

/-! ## The line kernel -/

/-- A line kernel `K N T _ _ v n par vb st _ _ P dst ok _`: `1D_SR` (F.3.6) of the line
`v[vb, vb + n)`, whose first position has parity `par`, stored into the plane cells
`dst, dst + st, …` of `P`; the flag `ok` is cleared when a result does not fit in `Int32`. -/
abbrev LineKernel := ∀ (N T : Nat), N < 1073741824 → T < 1073741824 → Vector Int32 T →
  ∀ (n _par vb st : USize), vb.toNat + n.toNat ≤ T → st.toNat < 1073741824 →
  Cells N → ∀ (dst : USize), Bool →
  (∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) → Cells N × Bool

/-! ## Interleaving loads -/

/-- Copies `cnt` cells, `src, src + ss, …`, into positions `d, d + ds, …` of a line. `K` only
selects the compiled copy (module doc). -/
@[specialize K] def copyStep (K : LineKernel)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (P : Cells N)
    (ss ds : USize) (hss : ss.toNat < 1073741824) (hds : ds.toNat < 1073741824)
    (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * ss.toNat < N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + m * ds.toNat < T) : Vector Int32 T :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + ss).toNat = src.toNat + ss.toNat := uadd (by omega)
    have d1 : (d + ds).toNat = d.toNat + ds.toNat := uadd (by omega)
    copyStep K hN hT P ss ds hss hds (src + ss)
      (lineSet v d (P.uget src (by omega) hN) (by omega)) (d + ds) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
  else v
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- What the loops know about one axis `[a0, a1)` of a level: its length, start parity and
number of low (even-position) samples as machine words. -/
structure Axis (a0 a1 : Nat) (n par sn : USize) : Prop where
  /-- Length. -/
  len : n.toNat = a1 - a0
  /-- Start parity. -/
  parity : par.toNat = a0 % 2
  /-- Low samples. -/
  low : sn.toNat = (a1 + 1) / 2 - (a0 + 1) / 2

/-- `1 − par`. -/
theorem Axis.flip {a0 a1 : Nat} {n par sn : USize} (A : Axis a0 a1 n par sn) :
    (1 - par).toNat = 1 - a0 % 2 := by
  have := A.parity
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1, A.parity]

/-- `n − sn`. -/
theorem Axis.high {a0 a1 : Nat} {n par sn : USize} (A : Axis a0 a1 n par sn) :
    (n - sn).toNat = (a1 - a0) - ((a1 + 1) / 2 - (a0 + 1) / 2) := by
  have := A.len; have := A.low
  rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega), A.len, A.low]

/-- The axis words of `[a0, a1)`. -/
theorem axis_of (a0 a1 : Nat) (h : a1 - a0 < 1073741824) :
    Axis a0 a1 (USize.ofNat (a1 - a0)) (USize.ofNat (a0 % 2))
      (USize.ofNat ((a1 + 1) / 2 - (a0 + 1) / 2)) :=
  ⟨ofNat_small (by omega), ofNat_small (by omega), ofNat_small (by omega)⟩

/-- Loads one row interleaved: the low half from `base`, the high half from `base + sn`. -/
@[inline] def loadRowWord (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (P : Cells N) (base : USize)
    (hb : base.toNat + (a1 - a0) ≤ N) (v : Vector Int32 T) : Vector Int32 T :=
  have h1 : (1 : USize).toNat < 1073741824 := by rw [u1]; omega
  have h2 : (2 : USize).toNat < 1073741824 := by rw [u2]; omega
  have := A.len; have := A.low
  copyStep K hN hT P 1 2 h1 h2 (base + sn)
    (copyStep K hN hT P 1 2 h1 h2 base v par sn
      (fun m hm => by rw [u1]; omega) (fun m hm => by rw [u2, A.parity]; omega))
    (1 - par) (n - sn)
    (fun m hm => by rw [A.high] at hm; rw [uadd (by omega), u1]; omega)
    (fun m hm => by rw [A.high] at hm; rw [u2, A.flip]; omega)

/-- Loads `cnt` plane rows of a batch of `bw` columns, from cell `src`, into line positions
`d, d + 2, …` of the `bw` column lines `[c·H, c·H + H)`. `K` only selects the compiled copy. -/
@[specialize K] def copyCols (K : LineKernel)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (P : Cells N)
    (pw bw H : USize) (hpw : pw.toNat < 1073741824) (hbT : bw.toNat * H.toNat ≤ T)
    (hH : H.toNat < 1073741824) (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * pw.toNat + bw.toNat ≤ N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + 2 * m < H.toNat) : Vector Int32 T :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + pw).toNat = src.toNat + pw.toNat := uadd (by omega)
    have d1 : (d + 2).toNat = d.toNat + 2 := uadd2 (by omega)
    copyCols K hN hT P pw bw H hpw hbT hH (src + pw)
      (copyStep K hN hT P 1 H (by rw [u1]; omega) hH src v d bw
        (fun m hm => by rw [u1]; omega)
        (fun m hm => by
          have := idx_lt (show d.toNat < H.toNat by omega) hm
          rw [Nat.mul_comm H.toNat] at this; omega)) (d + 2) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); omega)
  else v
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- Width of the column batch at `x`: `min batch (W − x)`. -/
@[inline] def batchWord (W x : USize) : USize := if x + 8 ≤ W then 8 else W - x

/-- `batchWord` is `min batch (W − x)`. -/
theorem batchWord_eq {W x : USize} (hW : W.toNat < 1073741824) (hx : x < W) :
    (batchWord W x).toNat = min batch (W.toNat - x.toNat) := by
  have hx' := USize.lt_iff_toNat_lt.mp hx
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_32 (by decide)
  have e : (x + 8).toNat = x.toNat + 8 := by rw [uadd (by omega), h8]
  unfold batchWord batch
  split
  · rename_i h; rw [USize.le_iff_toNat_le, e] at h; omega
  · rename_i h; rw [USize.le_iff_toNat_le, e] at h
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega)]; omega

/-- Loads the batch of `bw` columns from column `x`, each interleaved. -/
@[inline] def loadColsWord (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (P : Cells N) (x bw : USize)
    (hx : x.toNat + bw.toNat ≤ pw.toNat) (hbT : bw.toNat * (a1 - a0) ≤ T)
    (hn : a1 - a0 < 1073741824) (v : Vector Int32 T) : Vector Int32 T :=
  have := A.len; have := A.low
  have row : ∀ m, m < a1 - a0 → m * pw.toNat + pw.toNat ≤ N := fun m hm => by
    have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
    rw [Nat.succ_mul] at this; omega
  have hsn : n.toNat - sn.toNat ≠ 0 → sn.toNat * pw.toNat + pw.toNat ≤ N :=
    fun h => row _ (by omega)
  let v := copyCols K hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega) x v par sn
    (fun m hm => by have := row m (by omega); omega) (fun m hm => by rw [A.parity]; omega)
  if h : 0 < n - sn then
    have h' : n.toNat - sn.toNat ≠ 0 := by
      rw [USize.lt_iff_toNat_lt, u0, A.high] at h; omega
    have h2 := hsn h'
    have e1 : (sn * pw).toNat = sn.toNat * pw.toNat := umul (by omega)
    have e2 : (x + sn * pw).toNat = x.toNat + sn.toNat * pw.toNat := by
      rw [uadd (by omega), e1]
    copyCols K hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega) (x + sn * pw) v
      (1 - par) (n - sn)
      (fun m hm => by
        rw [A.high] at hm
        have := row (sn.toNat + m) (by omega)
        rw [Nat.add_mul] at this; omega)
      (fun m hm => by rw [A.high] at hm; rw [A.flip]; omega)
  else v

/-! ## The loops around a line kernel -/

/-- `HOR_SR` (F.3.4) on `cnt` rows, the first starting at cell `base`. -/
@[specialize K] def rowsWord (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw : USize)
    (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N) :
    Cells N × Vector Int32 T × Bool :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have b0 := hb 0 hc
    have b1 : (base + pw).toNat = base.toNat + pw.toNat := uadd (by omega)
    let v := loadRowWord K hN hT n par sn A hn P base (by omega) v
    let s := K N T hN hT v n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) P base ok
      (fun m hm => by rw [A.len] at hm; rw [u1]; omega)
    rowsWord K hN hT n par sn pw A hn hW hpw s.1 v s.2 (base + pw) (cnt - 1)
      (fun y hy => by have := hb (y + 1) (by omega); rw [Nat.succ_mul] at this; omega)
  else (P, v, ok)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- Lifts `cnt` column lines of length `H`, the first at line position `vb`, and stores each
into its plane column (`dst, dst + 1, …`). -/
@[specialize K] def colLinesTo (K : LineKernel)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (H par pw : USize) (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool)
    (vb dst cnt : USize) (hv : vb.toNat + cnt.toNat * H.toNat ≤ T)
    (hd : ∀ m, m < H.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) : Cells N × Bool :=
  if h : 0 < cnt then
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have hv' : vb.toNat + (cnt.toNat - 1) * H.toNat + H.toNat ≤ T := by
      have : cnt.toNat * H.toNat = (cnt.toNat - 1) * H.toNat + H.toNat := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    let s := K N T hN hT v H par vb pw (by omega) hpw P dst ok
      (fun m hm => by have := hd m hm; omega)
    if h1 : 1 < cnt then
      have h1' : 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      have v1 : (vb + H).toNat = vb.toNat + H.toNat := uadd (by omega)
      if hH : 0 < H then
        have hH' : 0 < H.toNat := by rw [USize.lt_iff_toNat_lt, u0] at hH; exact hH
        have e1 : (dst + 1).toNat = dst.toNat + 1 := uadd1 (by have := hd 0 hH'; omega)
        colLinesTo K hN hT v H par pw hpw s.1 s.2 (vb + H) (dst + 1) (cnt - 1)
          (by rw [v1, hc1]; omega) (fun m hm => by have := hd m hm; omega)
      else s
    else s
  else (P, ok)
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- `VER_SR` (F.3.5) on columns `x, …, W − 1`, in batches of up to `batch` columns. -/
@[specialize K] def colsWord (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (n par sn pw W : USize)
    (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824) (hH : (a1 - a0) * pw.toNat ≤ N)
    (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T) (P : Cells N) (v : Vector Int32 T)
    (ok : Bool) (x : USize) : Cells N × Vector Int32 T × Bool :=
  if hx : x < W then
    have hx' := USize.lt_iff_toNat_lt.mp hx
    let bw := batchWord W x
    have hb : bw.toNat = min batch (W.toNat - x.toNat) := batchWord_eq (by omega) hx
    have hle : x.toNat + bw.toNat ≤ W.toNat := by
      have := Nat.min_le_right batch (W.toNat - x.toNat); omega
    have hbw : bw.toNat * (a1 - a0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by rw [hb]; exact Nat.min_le_left _ _)) hbT
    have e1 : (x + bw).toNat = x.toNat + bw.toNat := uadd (by omega)
    have pos : 0 < bw.toNat := by rw [hb]; simp only [batch]; omega
    let v := loadColsWord K hN hT n par sn pw A hpw hH P x bw (by omega) hbw
      (by simp only [batch] at hbT; omega) v
    let s := colLinesTo K hN hT v n par pw hpw P ok 0 x bw
      (by rw [u0, A.len]; omega)
      (fun m hm => by
        rw [A.len] at hm
        have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
        rw [Nat.succ_mul] at this; omega)
    colsWord K hN hT n par sn pw W A hpw hH hW hbT s.1 v s.2 (x + bw)
  else (P, v, ok)
termination_by W.toNat - x.toNat
decreasing_by rw [e1]; omega

/-- One level: `HOR_SR` then `VER_SR` on the rectangle `r`. -/
@[specialize K] def levelWord (K : LineKernel)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (r : Rect) (pw : Nat)
    (hW : r.x1 - r.x0 ≤ pw) (hH : (r.y1 - r.y0) * pw ≤ N) (hpw : pw < 1073741824)
    (hT1 : batch * (r.y1 - r.y0) ≤ T) (hT2 : r.x1 - r.x0 ≤ T) (P : Cells N)
    (v : Vector Int32 T) (ok : Bool) : Cells N × Vector Int32 T × Bool :=
  have hy : r.y1 - r.y0 < 1073741824 := by simp only [batch] at hT1; omega
  have epw : (USize.ofNat pw).toNat = pw := ofNat_small (by omega)
  have ew : (USize.ofNat (r.x1 - r.x0)).toNat = r.x1 - r.x0 := ofNat_small (by omega)
  have eh : (USize.ofNat (r.y1 - r.y0)).toNat = r.y1 - r.y0 := ofNat_small (by omega)
  let s := rowsWord K hN hT _ _ _ (USize.ofNat pw) (axis_of r.x0 r.x1 (by omega)) hT2
    (by omega) (by omega) P v ok 0 (USize.ofNat (r.y1 - r.y0)) (fun y hy => by
      have := Nat.mul_le_mul_right pw (show y + 1 ≤ r.y1 - r.y0 by omega)
      rw [Nat.succ_mul] at this; rw [u0, epw]; omega)
  colsWord K hN hT _ _ _ (USize.ofNat pw) (USize.ofNat (r.x1 - r.x0)) (axis_of r.y0 r.y1 hy)
    (by omega) (by rw [epw]; exact hH) (by omega) hT1 s.1 s.2.1 s.2.2 0

/-- Runs levels `k, k − 1, …, 1` (`DWT53.levels` and `DWT97.levelLines` are the reference forms). -/
@[specialize K] def levelsWord (K : LineKernel)
    {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (tc : Rect) (pw : Nat)
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : (tc.y1 - tc.y0) * pw ≤ N) (hpos : pw < 1073741824)
    (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    Nat → Cells N → Vector Int32 T → Bool → Cells N × Bool
  | 0, P, _, ok => (P, ok)
  | k + 1, P, v, ok =>
    have hr := halfN_le tc k
    let s := levelWord K hN hT (halfN tc k) pw (Nat.le_trans hr.1 hpw)
      (Nat.le_trans (Nat.mul_le_mul_right _ hr.2) hph) hpos
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT1) (Nat.le_trans hr.1 hT2) P v ok
    levelsWord K hN hT tc pw hpw hph hpos hT1 hT2 k s.1 s.2.1 s.2.2

/-- The compiled transform with kernel `K`; planes of `2^30` or more cells (or a line buffer
that long) run the reference transform `slow` instead. Its one scratch allocation is a line
buffer of `max width (batch · height)` boxed scalars, 8 bytes each. -/
@[inline] def idwtWord (K : LineKernel) (slow : Unit → Option Plane) (p : Plane) (tc : Rect)
    (nl : Nat) : Option Plane :=
  if hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    if p.width = 0 ∨ p.height = 0 then some p
    else
      let N := p.width * p.height
      let T := max p.width (batch * p.height)
      if hg : N < 1073741824 ∧ T < 1073741824 then
        let s := levelsWord K hg.1 hg.2 tc p.width (by omega)
          (by rw [← hw.2, Nat.mul_comm]; exact Nat.le_refl _)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg.2)
          (by rw [← hw.2]; exact Nat.le_max_right _ _)
          (by rw [← hw.1]; exact Nat.le_max_left _ _)
          nl ⟨p.data, p.size_eq⟩ (Vector.replicate T 0) true
        if s.2 then some { width := p.width, height := p.height, data := s.1.1, size_eq := s.1.2 }
        else none
      else slow ()
  else none

/-! ## Reading cells and lines in proofs -/

/-- The first branch of a conditional. -/
theorem ift {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

/-- The second branch of a conditional. -/
theorem iff' {α : Type} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-- A cell index determines its row and column. -/
theorem idx_inj' {x x' y y' w : Nat} (hx : x < w) (hx' : x' < w)
    (h : y * w + x = y' * w + x') : y = y' ∧ x = x' := by
  have hy : y = y' := by
    rcases Nat.lt_trichotomy y y' with hl | he | hg
    · have : (y + 1) * w ≤ y' * w := Nat.mul_le_mul_right _ hl
      rw [Nat.succ_mul] at this; omega
    · exact he
    · have : (y' + 1) * w ≤ y * w := Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at this; omega
  subst hy; exact ⟨rfl, by omega⟩

/-- The left neighbour lies in the line. -/
theorem lnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : lnb k < n := by
  unfold lnb; split <;> omega

/-- The right neighbour lies in the line. -/
theorem rnb_lt {n k : Nat} (hn : 2 ≤ n) (hk : k < n) : rnb n k < n := by
  unfold rnb; split <;> omega

/-- Cell `i` of a buffer (0 out of range). -/
def rdb {N : Nat} (b : Buf N) (i : Nat) : Int32 := if h : i < N then b.get i h else 0

/-- An in-range read is `rdb`. -/
theorem rdb_get {N : Nat} (b : Buf N) (i : Nat) (h : i < N) : b.get i h = rdb b i := by
  simp only [rdb, h, ↓reduceDIte]

/-- `rdb` after a write. -/
theorem rdb_set {N : Nat} (b : Buf N) (i : Nat) (v : Int32) (h : i < N) (j : Nat) :
    rdb (b.set i v h) j = if i = j then v else rdb b j := by
  unfold rdb
  by_cases hj : j < N
  · simp only [hj, ↓reduceDIte, Buf.get_set]
  · have : i ≠ j := by omega
    simp only [hj, this, ↓reduceDIte, ↓reduceIte]

/-- The cells of a packed array as a one-row buffer. -/
def Cells.buf {N : Nat} (d : Cells N) : Buf N :=
  ⟨⟨N, 1, d.1, by rw [Nat.mul_one]; exact d.2⟩, Nat.mul_one _⟩

/-- Cell `i` of a packed array (0 out of range). -/
def rdc {N : Nat} (d : Cells N) (i : Nat) : Int32 := rdb d.buf i

/-- Position `i` of a line (0 out of range). -/
def rdl {T : Nat} (v : Vector Int32 T) (i : Nat) : Int32 := if h : i < T then v[i] else 0

private theorem bget_of (a : ByteArray) (i : USize) (k : Nat) (e : i.toNat = k)
    (h : i.toNat < a.size) (h' : k < a.size) : a.uget i h = a.get k h' := by
  subst e; rfl

private theorem bset_of (a : ByteArray) (i : USize) (v : UInt8) (k : Nat) (e : i.toNat = k)
    (h : i.toNat < a.size) (h' : k < a.size) : a.uset i v h = a.set k v h' := by
  subst e; rfl

/-- A word-indexed read is `rdc`. -/
theorem uget_rd {N : Nat} (d : Cells N) (i : USize) (h : i.toNat < N)
    (hN : N < 1073741824) : d.uget i h hN = rdc d i.toNat := by
  have hs := d.2
  have e0 := ubyte0 (i := i) (by omega)
  have e1 := ubyte (i := i) (k := 1) (by omega) (by rw [u1]; omega)
  have e2 := ubyte (i := i) (k := 2) (by omega) (by rw [u2]; omega)
  have e3 := ubyte (i := i) (k := 3) (by omega) (by rw [u3]; omega)
  rw [u1] at e1; rw [u2] at e2; rw [u3] at e3
  unfold rdc
  rw [← rdb_get _ _ h]
  simp only [Cells.uget, Buf.get, Plane.get, Cells.buf]
  rw [bget_of _ _ _ e0 _ (by omega), bget_of _ _ _ e1 _ (by omega), bget_of _ _ _ e2 _ (by omega),
    bget_of _ _ _ e3 _ (by omega)]

/-- A word-indexed write is a write of the one-row buffer. -/
theorem uset_buf {N : Nat} (d : Cells N) (i : USize) (v : Int32) (h : i.toNat < N)
    (hN : N < 1073741824) : (d.uset i v h hN).buf = d.buf.set i.toNat v h := by
  have hs := d.2
  have e0 := ubyte0 (i := i) (by omega)
  have e1 := ubyte (i := i) (k := 1) (by omega) (by rw [u1]; omega)
  have e2 := ubyte (i := i) (k := 2) (by omega) (by rw [u2]; omega)
  have e3 := ubyte (i := i) (k := 3) (by omega) (by rw [u3]; omega)
  rw [u1] at e1; rw [u2] at e2; rw [u3] at e3
  apply Subtype.ext
  simp only [Cells.uset, Buf.set, Plane.set, Cells.buf]
  congr 1
  rw [bset_of _ _ _ _ e3 _ (by simp only [usize_set]; omega)]
  congr 1
  rw [bset_of _ _ _ _ e2 _ (by simp only [usize_set]; omega)]
  congr 1
  rw [bset_of _ _ _ _ e1 _ (by simp only [usize_set]; omega)]
  congr 1
  rw [bset_of _ _ _ _ e0 _ (by omega)]

/-- `rdc` after a write. -/
theorem rdc_set {N : Nat} (d : Cells N) (i : USize) (v : Int32) (h : i.toNat < N)
    (hN : N < 1073741824) (j : Nat) :
    rdc (d.uset i v h hN) j = if i.toNat = j then v else rdc d j := by
  unfold rdc
  rw [uset_buf, rdb_set]

/-- A word-indexed line read is `rdl`. -/
theorem line_get {T : Nat} (v : Vector Int32 T) (i : USize) (h : i.toNat < T) :
    v.uget i h = rdl v i.toNat := by
  simp only [rdl, h, ↓reduceDIte]; rfl

/-- An in-range line read is `rdl`. -/
theorem vget {n : Nat} (v : Vector Int32 n) (i : Nat) (h : i < n) : v[i] = rdl v i := by
  simp only [rdl, h, ↓reduceDIte]

/-- `rdl` after a write. -/
theorem vset {n : Nat} (v : Vector Int32 n) (i : Nat) (x : Int32) (h : i < n) (j : Nat) :
    rdl (v.set i x h) j = if i = j then x else rdl v j := by
  unfold rdl
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte, Vector.getElem_set]
  · have : i ≠ j := by omega
    simp only [hj, this, ↓reduceDIte, ↓reduceIte]

/-- `rdl` after a word-indexed write. -/
theorem rdl_set {T : Nat} (v : Vector Int32 T) (i : USize) (x : Int32) (h : i.toNat < T)
    (j : Nat) : rdl (lineSet v i x h) j = if i.toNat = j then x else rdl v j :=
  vset v i.toNat x h j

/-- Four little-endian bytes are determined by their cell. -/
private theorem bytes_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : (a0.toUInt32 + a1.toUInt32 * (256 : UInt32) + a2.toUInt32 * (65536 : UInt32) +
        a3.toUInt32 * (16777216 : UInt32)).toInt32 =
      (b0.toUInt32 + b1.toUInt32 * (256 : UInt32) + b2.toUInt32 * (65536 : UInt32) +
        b3.toUInt32 * (16777216 : UInt32)).toInt32) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have h := congrArg Int32.toUInt32 h
  rw [UInt32.toUInt32_toInt32, UInt32.toUInt32_toInt32] at h
  have h := congrArg UInt32.toNat h
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
    show (256 : UInt32).toNat = 256 from rfl, show (65536 : UInt32).toNat = 65536 from rfl,
    show (16777216 : UInt32).toNat = 16777216 from rfl] at h
  simp only [← UInt8.toNat_inj]
  omega

/-- Arrays holding the same cells are equal. -/
theorem data_ext {N : Nat} (d : Cells N) (b : Buf N) (h : rdc d = rdb b) :
    d.1 = b.1.data := by
  have hd := d.2
  have hb : b.1.data.size = 4 * N := by rw [b.1.size_eq, b.2]
  apply ByteArray.ext_getElem (by omega)
  intro i h1 h2
  have hi : i / 4 < N := by omega
  have := congrFun h (i / 4)
  unfold rdc at this
  rw [← rdb_get _ _ hi, ← rdb_get _ _ hi] at this
  simp only [Buf.get, Plane.get, Cells.buf] at this
  obtain ⟨e0, e1, e2, e3⟩ := bytes_inj this
  rcases (by omega : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨
    i = 4 * (i / 4) + 3) with c | c | c | c
  all_goals generalize i / 4 = m at *; subst c
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-! ## The loads in closed form -/

/-- `copyStep` in closed form. -/
theorem copyStep_cells (K : LineKernel) {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (P : Cells N) (ss ds : USize) (hss : ss.toNat < 1073741824) (hds : ds.toNat < 1073741824)
    (pos : 0 < ds.toNat) (src : USize) (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * ss.toNat < N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + m * ds.toNat < T) :
    (∀ m, m < cnt.toNat → rdl (copyStep K hN hT P ss ds hss hds src v d cnt hs hd)
      (d.toNat + m * ds.toNat) = rdc P (src.toNat + m * ss.toNat)) ∧
    (∀ j, (∀ m, m < cnt.toNat → j ≠ d.toNat + m * ds.toNat) →
      rdl (copyStep K hN hT P ss ds hss hds src v d cnt hs hd) j = rdl v j) := by
  rw [copyStep]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + ss).toNat = src.toNat + ss.toNat := uadd (by omega)
    have d1 : (d + ds).toNat = d.toNat + ds.toNat := uadd (by omega)
    obtain ⟨r1, r2⟩ := copyStep_cells K hN hT P ss ds hss hds pos (src + ss)
      (lineSet v d (P.uget src (by omega) hN) (by omega)) (d + ds) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
    refine ⟨fun m hm => ?_, fun j hj => ?_⟩
    · cases m with
      | zero =>
        rw [r2 _ (fun m _ => by omega), rdl_set, ift (by omega), uget_rd]
        simp only [Nat.zero_mul, Nat.add_zero]
      | succ m =>
        refine (congrArg (rdl _) ?_).trans ((r1 m (by omega)).trans (congrArg (rdc P) ?_))
        · rw [d1, Nat.succ_mul]; omega
        · rw [s1, Nat.succ_mul]; omega
    · rw [r2 j (fun m hm => by have := hj (m + 1) (by omega); rw [Nat.succ_mul] at this; omega),
        rdl_set, iff' (by have := hj 0 hc; omega)]
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact ⟨fun m hm => absurd hm (by omega), fun j _ => rfl⟩
termination_by cnt.toNat
decreasing_by rw [hc1]; omega

/-- The interleaved position `k` of an axis: low positions have the start's parity. -/
theorem srcIdx_low {a0 sn k : Nat} (h : k % 2 = a0 % 2) : srcIdx a0 sn k = k / 2 := by
  unfold srcIdx; rw [ift (by omega)]

/-- High positions have the other parity. -/
theorem srcIdx_high {a0 sn k : Nat} (h : k % 2 ≠ a0 % 2) :
    srcIdx a0 sn k = sn + k / 2 := by
  unfold srcIdx; rw [iff' (by omega)]

/-- Row `yy` of a level, interleaved. -/
def rowG (pw a0 a1 : Nat) (p : Nat → Int32) (yy k : Nat) : Int32 :=
  p (yy * pw + srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k)

/-- Column `xx` of a level, interleaved. -/
def colG (pw a0 a1 : Nat) (p : Nat → Int32) (xx k : Nat) : Int32 :=
  p (srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k * pw + xx)

/-- `loadRowWord` loads the interleaved row. -/
theorem loadRowWord_cells (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (P : Cells N) (base : USize)
    (hb : base.toNat + (a1 - a0) ≤ N) (v : Vector Int32 T) (k : Nat) (hk : k < a1 - a0) :
    rdl (loadRowWord K hN hT n par sn A hn P base hb v) k =
      rdc P (base.toNat + srcIdx a0 ((a1 + 1) / 2 - (a0 + 1) / 2) k) := by
  have al := A.len
  have aw := A.low
  have h1 : (1 : USize).toNat < 1073741824 := by rw [u1]; omega
  have h2 : (2 : USize).toNat < 1073741824 := by rw [u2]; omega
  have sb : (base + sn).toNat = base.toNat + sn.toNat := uadd (by omega)
  unfold loadRowWord
  dsimp only
  obtain ⟨c1, c2⟩ := copyStep_cells K hN hT P 1 2 h1 h2 (by rw [u2]; omega) base v par sn
    (fun m hm => by rw [u1]; omega) (fun m hm => by rw [u2, A.parity]; omega)
  obtain ⟨d1, d2⟩ := copyStep_cells K hN hT P 1 2 h1 h2 (by rw [u2]; omega) (base + sn)
    (copyStep K hN hT P 1 2 h1 h2 base v par sn
      (fun m hm => by rw [u1]; omega) (fun m hm => by rw [u2, A.parity]; omega))
    (1 - par) (n - sn)
    (fun m hm => by rw [A.high] at hm; rw [sb, u1]; omega)
    (fun m hm => by rw [A.high] at hm; rw [u2, A.flip]; omega)
  by_cases hp : k % 2 = a0 % 2
  · rw [srcIdx_low hp, d2 k (fun m hm => by rw [u2, A.flip]; omega)]
    refine (congrArg (rdl _) ?_).trans ((c1 (k / 2) (by omega)).trans (congrArg (rdc P) ?_))
    · rw [A.parity, u2]; omega
    · rw [u1]; omega
  · rw [srcIdx_high hp]
    refine (congrArg (rdl _) ?_).trans ((d1 (k / 2) (by rw [A.high]; omega)).trans (congrArg (rdc P) ?_))
    · rw [A.flip, u2]; omega
    · rw [sb, u1, aw]; omega

/-- `copyCols` in closed form. -/
theorem copyCols_cells (K : LineKernel) {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (P : Cells N) (pw bw H : USize) (hpw : pw.toNat < 1073741824)
    (hbT : bw.toNat * H.toNat ≤ T) (hH : H.toNat < 1073741824) (src : USize)
    (v : Vector Int32 T) (d cnt : USize)
    (hs : ∀ m, m < cnt.toNat → src.toNat + m * pw.toNat + bw.toNat ≤ N)
    (hd : ∀ m, m < cnt.toNat → d.toNat + 2 * m < H.toNat) :
    (∀ m c, m < cnt.toNat → c < bw.toNat →
      rdl (copyCols K hN hT P pw bw H hpw hbT hH src v d cnt hs hd) (c * H.toNat + (d.toNat + 2 * m)) =
        rdc P (src.toNat + m * pw.toNat + c)) ∧
    (∀ c k, k < H.toNat → (∀ m, m < cnt.toNat → k ≠ d.toNat + 2 * m) →
      rdl (copyCols K hN hT P pw bw H hpw hbT hH src v d cnt hs hd) (c * H.toNat + k) =
        rdl v (c * H.toNat + k)) := by
  rw [copyCols]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have s0 := hs 0 hc
    have d0 := hd 0 hc
    have s1 : (src + pw).toNat = src.toNat + pw.toNat := uadd (by omega)
    have d1 : (d + 2).toNat = d.toNat + 2 := uadd2 (by omega)
    obtain ⟨c1, c2⟩ := copyStep_cells K hN hT P 1 H (by rw [u1]; omega) hH (by omega) src v d bw
      (fun m hm => by rw [u1]; omega)
      (fun m hm => by
        have := idx_lt (show d.toNat < H.toNat by omega) hm
        rw [Nat.mul_comm H.toNat] at this; omega)
    dsimp only
    obtain ⟨r1, r2⟩ := copyCols_cells K hN hT P pw bw H hpw hbT hH (src + pw)
      (copyStep K hN hT P 1 H (by rw [u1]; omega) hH src v d bw
        (fun m hm => by rw [u1]; omega)
        (fun m hm => by
          have := idx_lt (show d.toNat < H.toNat by omega) hm
          rw [Nat.mul_comm H.toNat] at this; omega)) (d + 2) (cnt - 1)
      (fun m hm => by have := hs (m + 1) (by omega); rw [Nat.succ_mul] at this; omega)
      (fun m hm => by have := hd (m + 1) (by omega); omega)
    refine ⟨fun m c hm hcb => ?_, fun c k hk hne => ?_⟩
    · cases m with
      | zero =>
        rw [r2 c (d.toNat + 2 * 0) (by omega) (fun m _ => by omega)]
        refine (congrArg (rdl _) ?_).trans ((c1 c hcb).trans (congrArg (rdc P) ?_))
        · omega
        · rw [u1]; omega
      | succ m =>
        refine (congrArg (rdl _) ?_).trans ((r1 m c (by omega) hcb).trans (congrArg (rdc P) ?_))
        · omega
        · rw [s1, Nat.succ_mul]; omega
    · rw [r2 c k hk (fun m hm => by have := hne (m + 1) (by omega); omega), c2]
      intro m hm e
      have := idx_inj' (y := c) (y' := m) hk (show d.toNat < H.toNat by omega) (by omega)
      exact hne 0 hc (by omega)
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact ⟨fun m c hm _ => absurd hm (by omega), fun c k _ _ => rfl⟩
termination_by cnt.toNat
decreasing_by omega

/-- `loadColsWord` loads the interleaved columns, one after the other. -/
theorem loadColsWord_cells (K : LineKernel)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (P : Cells N) (x bw : USize)
    (hx : x.toNat + bw.toNat ≤ pw.toNat) (hbT : bw.toNat * (a1 - a0) ≤ T)
    (hn : a1 - a0 < 1073741824) (v : Vector Int32 T) (c k : Nat) (hc : c < bw.toNat)
    (hk : k < a1 - a0) :
    rdl (loadColsWord K hN hT n par sn pw A hpw hH P x bw hx hbT hn v) (c * (a1 - a0) + k) =
      colG pw.toNat a0 a1 (rdc P) (x.toNat + c) k := by
  have al := A.len
  have aw := A.low
  have row : ∀ m, m < a1 - a0 → m * pw.toNat + pw.toNat ≤ N := fun m hm => by
    have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
    rw [Nat.succ_mul] at this; omega
  obtain ⟨c1, c2⟩ := copyCols_cells K hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega) x v
    par sn (fun m hm => by have := row m (by omega); omega)
    (fun m hm => by rw [A.parity]; omega)
  unfold loadColsWord colG
  dsimp only
  split
  · rename_i h
    have h' : n.toNat - sn.toNat ≠ 0 := by
      rw [USize.lt_iff_toNat_lt, u0, A.high] at h; omega
    have h2 := row sn.toNat (by omega)
    have e1 : (sn * pw).toNat = sn.toNat * pw.toNat := umul (by omega)
    have e2 : (x + sn * pw).toNat = x.toNat + sn.toNat * pw.toNat := by
      rw [uadd (by omega), e1]
    obtain ⟨d1, d2⟩ := copyCols_cells K hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega)
      (x + sn * pw)
      (copyCols K hN hT P pw bw n hpw (by rw [A.len]; exact hbT) (by omega) x v par sn
        (fun m hm => by have := row m (by omega); omega) (fun m hm => by rw [A.parity]; omega))
      (1 - par) (n - sn)
      (fun m hm => by
        rw [A.high] at hm
        have := row (sn.toNat + m) (by omega)
        rw [Nat.add_mul] at this; omega)
      (fun m hm => by rw [A.high] at hm; rw [A.flip]; omega)
    by_cases hp : k % 2 = a0 % 2
    · rw [srcIdx_low hp, ← al, d2 c k (by omega) (fun m hm => by rw [A.flip]; omega)]
      refine (congrArg (rdl _) ?_).trans ((c1 (k / 2) c (by omega) hc).trans (congrArg (rdc P) ?_))
      · rw [A.parity]; omega
      · omega
    · rw [srcIdx_high hp, ← al, ← aw]
      refine (congrArg (rdl _) ?_).trans ((d1 (k / 2) c (by rw [A.high]; omega) hc).trans
        (congrArg (rdc P) ?_))
      · rw [A.flip]; omega
      · rw [e2, Nat.add_mul]; omega
  · rename_i h
    have h' : (a1 - a0) - ((a1 + 1) / 2 - (a0 + 1) / 2) = 0 := by
      rw [USize.lt_iff_toNat_lt, u0, A.high] at h; omega
    have hp : k % 2 = a0 % 2 := by omega
    rw [srcIdx_low hp, ← al]
    refine (congrArg (rdl _) ?_).trans ((c1 (k / 2) c (by omega) hc).trans (congrArg (rdc P) ?_))
    · rw [A.parity]; omega
    · omega

/-! ## What a kernel computes -/

/-- The mathematical content of a line kernel, on a line `g` of length `n` and start parity
`par`. Both parts depend on the first `n` values of `g` only. -/
structure LineOp where
  /-- What `1D_SR` leaves at position `k`: `val n par g k`. -/
  val : Nat → Nat → (Nat → Int32) → Nat → Int32
  /-- Every narrowing of the line fits in `Int32`. -/
  fits : Nat → Nat → (Nat → Int32) → Prop
  /-- `val` reads the line only. -/
  val_congr : ∀ {n par : Nat} {g g' : Nat → Int32}, (∀ k, k < n → g k = g' k) →
    ∀ k, k < n → val n par g k = val n par g' k
  /-- `fits` reads the line only. -/
  fits_congr : ∀ {n par : Nat} {g g' : Nat → Int32}, (∀ k, k < n → g k = g' k) →
    (fits n par g ↔ fits n par g')
  /-- Lines of length 0 and 1 always fit. -/
  fits_small : ∀ {n par : Nat} {g : Nat → Int32}, n < 2 → fits n par g

/-- The kernel `K` computes `L`: it stores the values of `L` along its stride, changes no other
cell, and keeps the flag exactly when the line fits. -/
structure Implements (K : LineKernel) (L : LineOp) : Prop where
  /-- Cells on the stride, cells off it, and the flag. -/
  cells : ∀ {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (_ : 0 < st.toNat) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) (_ : par.toNat < 2)
    (g : Nat → Int32) (_ : ∀ k, k < n.toNat → rdl v (vb.toNat + k) = g k),
    (∀ m, m < n.toNat → rdc (K N T hN hT v n par vb st hv hst P dst ok hd).1
      (dst.toNat + m * st.toNat) = L.val n.toNat par.toNat g m) ∧
    (∀ j, (∀ m, m < n.toNat → j ≠ dst.toNat + m * st.toNat) →
      rdc (K N T hN hT v n par vb st hv hst P dst ok hd).1 j = rdc P j) ∧
    ((K N T hN hT v n par vb st hv hst P dst ok hd).2 = true ↔
      ok = true ∧ L.fits n.toNat par.toNat g)

/-! ## Closed form of a pass -/

/-- `q`, `ok'` are the cells and flag after `HOR_SR` on rows `[y, H)` from `p`, `ok`. -/
structure RowCF (L : LineOp) (pw a0 a1 y H : Nat) (p q : Nat → Int32) (ok ok' : Bool) : Prop where
  cell : ∀ yy xx, xx < pw → q (yy * pw + xx) =
    if y ≤ yy ∧ yy < H ∧ xx < a1 - a0 then L.val (a1 - a0) (a0 % 2) (rowG pw a0 a1 p yy) xx
    else p (yy * pw + xx)
  flag : ok' = true ↔ ok = true ∧
    ∀ yy, y ≤ yy → yy < H → L.fits (a1 - a0) (a0 % 2) (rowG pw a0 a1 p yy)

/-- `q`, `ok'` are the cells and flag after `VER_SR` on columns `[x, W)` from `p`, `ok`. -/
structure ColCF (L : LineOp) (pw a0 a1 x W : Nat) (p q : Nat → Int32) (ok ok' : Bool) : Prop where
  cell : ∀ yy xx, xx < pw → q (yy * pw + xx) =
    if x ≤ xx ∧ xx < W ∧ yy < a1 - a0 then L.val (a1 - a0) (a0 % 2) (colG pw a0 a1 p xx) yy
    else p (yy * pw + xx)
  flag : ok' = true ↔ ok = true ∧
    ∀ xx, x ≤ xx → xx < W → L.fits (a1 - a0) (a0 % 2) (colG pw a0 a1 p xx)

/-- The empty row pass. -/
theorem RowCF.none {L : LineOp} {pw a0 a1 y H : Nat} (h : H ≤ y) (p : Nat → Int32) (ok : Bool) :
    RowCF L pw a0 a1 y H p p ok ok :=
  ⟨fun yy xx _ => by rw [iff' (by omega)], ⟨fun h' => ⟨h', fun yy h1 h2 => absurd h2 (by omega)⟩,
    fun h' => h'.1⟩⟩

/-- The empty column pass. -/
theorem ColCF.none {L : LineOp} {pw a0 a1 x W : Nat} (h : W ≤ x) (p : Nat → Int32) (ok : Bool) :
    ColCF L pw a0 a1 x W p p ok ok :=
  ⟨fun yy xx _ => by rw [iff' (by omega)], ⟨fun h' => ⟨h', fun yy h1 h2 => absurd h2 (by omega)⟩,
    fun h' => h'.1⟩⟩

/-- Row passes on adjacent ranges compose. -/
theorem RowCF.comp {L : LineOp} {pw a0 a1 y m H : Nat} {p r q : Nat → Int32} {ok o1 o2 : Bool}
    (hW : a1 - a0 ≤ pw) (h1 : y ≤ m) (h2 : m ≤ H) (A : RowCF L pw a0 a1 y m p r ok o1)
    (B : RowCF L pw a0 a1 m H r q o1 o2) : RowCF L pw a0 a1 y H p q ok o2 := by
  have same : ∀ yy, m ≤ yy → ∀ k, k < a1 - a0 → rowG pw a0 a1 r yy k = rowG pw a0 a1 p yy k := by
    intro yy hy k hk
    unfold rowG
    rw [A.cell _ _ (Nat.lt_of_lt_of_le (srcIdx_lt hk) hW), iff' (by omega)]
  refine ⟨fun yy xx hx => ?_, ?_⟩
  · rw [B.cell yy xx hx]
    by_cases hb : m ≤ yy ∧ yy < H ∧ xx < a1 - a0
    · rw [ift hb, ift (by omega), L.val_congr (same yy hb.1) xx hb.2.2]
    · rw [iff' hb, A.cell yy xx hx]
      by_cases ha : y ≤ yy ∧ yy < m ∧ xx < a1 - a0
      · rw [ift ha, ift (by omega)]
      · rw [iff' ha, iff' (by omega)]
  · rw [B.flag, A.flag, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ yy l1 l2 => ?_, fun u => ⟨fun yy l1 l2 => u yy l1 (by omega),
      fun yy l1 l2 => (L.fits_congr (same yy l1)).mpr (u yy (by omega) l2)⟩⟩
    by_cases hy : yy < m
    · exact u yy l1 hy
    · exact (L.fits_congr (same yy (by omega))).mp (w yy (by omega) l2)

/-- Column passes on adjacent ranges compose. -/
theorem ColCF.comp {L : LineOp} {pw a0 a1 x m W : Nat} {p r q : Nat → Int32} {ok o1 o2 : Bool}
    (hW : W ≤ pw) (h1 : x ≤ m) (h2 : m ≤ W) (A : ColCF L pw a0 a1 x m p r ok o1)
    (B : ColCF L pw a0 a1 m W r q o1 o2) : ColCF L pw a0 a1 x W p q ok o2 := by
  have same : ∀ xx, m ≤ xx → xx < W → ∀ k, k < a1 - a0 →
      colG pw a0 a1 r xx k = colG pw a0 a1 p xx k := by
    intro xx hx hx' k hk
    unfold colG
    rw [A.cell _ _ (by omega), iff' (by omega)]
  refine ⟨fun yy xx hx => ?_, ?_⟩
  · rw [B.cell yy xx hx]
    by_cases hb : m ≤ xx ∧ xx < W ∧ yy < a1 - a0
    · rw [ift hb, ift (by omega), L.val_congr (same xx hb.1 hb.2.1) yy hb.2.2]
    · rw [iff' hb, A.cell yy xx hx]
      by_cases ha : x ≤ xx ∧ xx < m ∧ yy < a1 - a0
      · rw [ift ha, ift (by omega)]
      · rw [iff' ha, iff' (by omega)]
  · rw [B.flag, A.flag, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ yy l1 l2 => ?_, fun u => ⟨fun yy l1 l2 => u yy l1 (by omega),
      fun yy l1 l2 => (L.fits_congr (same yy l1 l2)).mpr (u yy (by omega) l2)⟩⟩
    by_cases hy : yy < m
    · exact u yy l1 hy
    · exact (L.fits_congr (same yy (by omega) l2)).mp (w yy (by omega) l2)

/-- Two closed-form row passes from equal cells and flags agree. -/
theorem RowCF.agree {L : LineOp} {pw a0 a1 y H : Nat} {p q q' : Nat → Int32} {ok o o' : Bool}
    (hpw : 0 < pw) (A : RowCF L pw a0 a1 y H p q ok o) (B : RowCF L pw a0 a1 y H p q' ok o') :
    q = q' ∧ o = o' := by
  refine ⟨funext fun j => ?_, Bool.eq_iff_iff.mpr (A.flag.trans B.flag.symm)⟩
  have := A.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw)
  rw [← B.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw), Nat.mul_comm, Nat.div_add_mod] at this
  exact this

/-- Two closed-form column passes from equal cells and flags agree. -/
theorem ColCF.agree {L : LineOp} {pw a0 a1 x W : Nat} {p q q' : Nat → Int32} {ok o o' : Bool}
    (hpw : 0 < pw) (A : ColCF L pw a0 a1 x W p q ok o) (B : ColCF L pw a0 a1 x W p q' ok o') :
    q = q' ∧ o = o' := by
  refine ⟨funext fun j => ?_, Bool.eq_iff_iff.mpr (A.flag.trans B.flag.symm)⟩
  have := A.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw)
  rw [← B.cell (j / pw) (j % pw) (Nat.mod_lt _ hpw), Nat.mul_comm, Nat.div_add_mod] at this
  exact this

/-- Transport along equal parameters. -/
theorem RowCF.cast {L : LineOp} {pw pw' a0 a1 y H : Nat} {p p' q : Nat → Int32} {ok o : Bool}
    (A : RowCF L pw a0 a1 y H p q ok o) (h1 : pw = pw') (h2 : p = p') :
    RowCF L pw' a0 a1 y H p' q ok o := by subst h1 h2; exact A

/-- Transport along equal parameters. -/
theorem ColCF.cast {L : LineOp} {pw pw' a0 a1 x x' W W' : Nat} {p p' q : Nat → Int32}
    {ok ok' o : Bool} (A : ColCF L pw a0 a1 x W p q ok o) (h1 : pw = pw') (h2 : x = x')
    (h3 : W = W') (h4 : p = p') (h5 : ok = ok') : ColCF L pw' a0 a1 x' W' p' q ok' o := by
  subst h1 h2 h3 h4 h5; exact A

/-! ## The passes in closed form, for any kernel -/

/-- `rowsWord` is `HOR_SR`, for any kernel. -/
theorem rowsWord_cf {K : LineKernel} {L : LineOp} (hK : Implements K L)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw : USize) (A : Axis a0 a1 n par sn) (hn : a1 - a0 ≤ T) (hW : a1 - a0 ≤ pw.toNat)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (v : Vector Int32 T) (ok : Bool)
    (base cnt : USize) (hb : ∀ y, y < cnt.toNat → base.toNat + y * pw.toNat + pw.toNat ≤ N)
    (y H : Nat) (hy : base.toNat = y * pw.toNat) (hH : y + cnt.toNat = H) :
    RowCF L pw.toNat a0 a1 y H (rdc P)
      (rdc (rowsWord K hN hT n par sn pw A hn hW hpw P v ok base cnt hb).1) ok
      (rowsWord K hN hT n par sn pw A hn hW hpw P v ok base cnt hb).2.2 := by
  rw [rowsWord]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have b0 := hb 0 hc
    have b1 : (base + pw).toNat = base.toNat + pw.toNat := uadd (by omega)
    have L := loadRowWord_cells K hN hT n par sn A hn P base (by omega) v
    have ap := A.parity
    obtain ⟨c1, c2, c3⟩ := hK.cells hN hT (loadRowWord K hN hT n par sn A hn P base (by omega) v)
      n par 0 1 (by rw [u0, A.len]; omega) (by rw [u1]; omega) (by rw [u1]; omega) P base ok
      (fun m hm => by rw [A.len] at hm; rw [u1]; omega) (by omega)
      (rowG pw.toNat a0 a1 (rdc P) y)
      (fun k hk => by rw [A.len] at hk; rw [u0, Nat.zero_add, L k hk, hy]; rfl)
    dsimp only
    refine RowCF.comp hW (Nat.le_succ y) (by omega) ⟨fun yy xx hx => ?_, ?_⟩
      (rowsWord_cf hK hN hT n par sn pw A hn hW hpw _ _ _ (base + pw) (cnt - 1) _ (y + 1) H
        (by rw [b1, hy, Nat.succ_mul]) (by omega))
    · by_cases hc : yy = y ∧ xx < a1 - a0
      · obtain ⟨rfl, hx'⟩ := hc
        rw [ift (by omega), ← A.len, ← ap]
        refine (congrArg (rdc _) ?_).trans (c1 xx (by rw [A.len]; exact hx'))
        rw [hy, u1]; omega
      · rw [iff' (by omega), c2]
        intro m hm h
        rw [A.len] at hm
        rw [hy, u1, Nat.mul_one] at h
        have := idx_inj' hx (by omega) h
        exact hc ⟨this.1, by omega⟩
    · rw [c3, A.len, ap]
      exact and_congr_right fun _ => ⟨fun h yy l1 l2 => by rw [show yy = y by omega]; exact h,
        fun h => h y (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact RowCF.none (by omega) _ _
termination_by cnt.toNat
decreasing_by omega

/-- `colLinesTo` is `VER_SR` on the loaded columns, for any kernel. -/
theorem colLinesTo_cf {K : LineKernel} {L : LineOp} (hK : Implements K L)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par sn pw : USize) (A : Axis a0 a1 n par sn)
    (hpw : pw.toNat < 1073741824) (P : Cells N) (ok : Bool) (vb dst cnt : USize)
    (hv : vb.toNat + cnt.toNat * n.toNat ≤ T)
    (hd : ∀ m, m < n.toNat → dst.toNat + cnt.toNat + m * pw.toNat ≤ N) (E : Nat)
    (hE : dst.toNat + cnt.toNat = E) (hEw : E ≤ pw.toNat)
    (hl : ∀ c k, c < cnt.toNat → k < a1 - a0 →
      rdl v (vb.toNat + c * (a1 - a0) + k) = colG pw.toNat a0 a1 (rdc P) (dst.toNat + c) k) :
    ColCF L pw.toNat a0 a1 dst.toNat E (rdc P)
      (rdc (colLinesTo K hN hT v n par pw hpw P ok vb dst cnt hv hd).1) ok
      (colLinesTo K hN hT v n par pw hpw P ok vb dst cnt hv hd).2 := by
  have al := A.len
  have ap := A.parity
  rw [colLinesTo]
  split
  · rename_i h
    have hc : 0 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u0] at h; exact h
    have hc1 : (cnt - 1).toNat = cnt.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, u1]; omega), u1]
    have hv' : vb.toNat + (cnt.toNat - 1) * n.toNat + n.toNat ≤ T := by
      have : cnt.toNat * n.toNat = (cnt.toNat - 1) * n.toNat + n.toNat := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    obtain ⟨c1, c2, c3⟩ := hK.cells hN hT v n par vb pw (by omega) hpw (by omega) P dst ok
      (fun m hm => by have := hd m hm; omega) (by omega)
      (colG pw.toNat a0 a1 (rdc P) dst.toNat)
      (fun k hk => by
        have := hl 0 k hc (by omega)
        rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at this; exact this)
    -- the first column
    have first : ColCF L pw.toNat a0 a1 dst.toNat (dst.toNat + 1) (rdc P)
        (rdc (K N T hN hT v n par vb pw (by omega) hpw P dst ok
          (fun m hm => by have := hd m hm; omega)).1) ok
        (K N T hN hT v n par vb pw (by omega) hpw P dst ok
          (fun m hm => by have := hd m hm; omega)).2 := by
      refine ⟨fun yy xx hx => ?_, ?_⟩
      · by_cases hq : xx = dst.toNat ∧ yy < a1 - a0
        · obtain ⟨rfl, hy⟩ := hq
          rw [ift (by omega), ← al, ← ap]
          exact (congrArg (rdc _) (Nat.add_comm _ _)).trans (c1 yy (by omega))
        · rw [iff' (by omega), c2]
          intro m hm e
          have := idx_inj' (y := yy) (y' := m) hx (show dst.toNat < pw.toNat by omega) (by omega)
          exact hq ⟨this.2, by omega⟩
      · rw [c3, al, ap]
        exact and_congr_right fun _ => ⟨fun h xx l1 l2 => by rw [show xx = dst.toNat by omega]; exact h,
          fun h => h _ (Nat.le_refl _) (Nat.lt_succ_self _)⟩
    dsimp only
    split
    · rename_i h1
      have h1' : 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      have v1 : (vb + n).toNat = vb.toNat + n.toNat := uadd (by omega)
      split
      · rename_i hH
        have hH' : 0 < n.toNat := by rw [USize.lt_iff_toNat_lt, u0] at hH; exact hH
        have e1 : (dst + 1).toNat = dst.toNat + 1 := uadd1 (by have := hd 0 hH'; omega)
        have rest := colLinesTo_cf hK hN hT v n par sn pw A hpw
          (K N T hN hT v n par vb pw (by omega) hpw P dst ok
            (fun m hm => by have := hd m hm; omega)).1
          (K N T hN hT v n par vb pw (by omega) hpw P dst ok
            (fun m hm => by have := hd m hm; omega)).2 (vb + n) (dst + 1) (cnt - 1)
          (by rw [v1, hc1]; omega) (fun m hm => by have := hd m hm; omega) E (by omega) hEw
          (fun c k hcc hk => by
            have := hl (c + 1) k (by omega) hk
            rw [Nat.succ_mul] at this
            refine (congrArg (rdl v) (by omega)).trans (this.trans ?_)
            unfold colG
            rw [first.cell _ _ (by omega), iff' (by omega)]
            exact congrArg (rdc P) (by omega))
        exact ColCF.comp hEw (Nat.le_succ _) (by omega) first (rest.cast rfl e1 rfl rfl rfl)
      · rename_i hH
        have hH' : n.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at hH; omega
        refine ⟨fun yy xx hx => ?_, ?_⟩
        · rw [first.cell yy xx hx, iff' (by omega), iff' (by omega)]
        · rw [first.flag]
          exact and_congr_right fun _ => ⟨fun _ _ _ _ => L.fits_small (by omega),
            fun _ _ _ _ => L.fits_small (by omega)⟩
    · rename_i h1
      have h1' : ¬ 1 < cnt.toNat := by rw [USize.lt_iff_toNat_lt, u1] at h1; exact h1
      rw [show E = dst.toNat + 1 by omega]
      exact first
  · rename_i h
    have hc : cnt.toNat = 0 := by rw [USize.lt_iff_toNat_lt, u0] at h; omega
    exact ColCF.none (by omega) _ _
termination_by cnt.toNat
decreasing_by omega

/-- `colsWord` is `VER_SR`, for any kernel. -/
theorem colsWord_cf {K : LineKernel} {L : LineOp} (hK : Implements K L)
    {N T a0 a1 : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (n par sn pw W : USize) (A : Axis a0 a1 n par sn) (hpw : pw.toNat < 1073741824)
    (hH : (a1 - a0) * pw.toNat ≤ N) (hW : W.toNat ≤ pw.toNat) (hbT : batch * (a1 - a0) ≤ T)
    (P : Cells N) (v : Vector Int32 T) (ok : Bool) (x : USize) :
    ColCF L pw.toNat a0 a1 x.toNat W.toNat (rdc P)
      (rdc (colsWord K hN hT n par sn pw W A hpw hH hW hbT P v ok x).1) ok
      (colsWord K hN hT n par sn pw W A hpw hH hW hbT P v ok x).2.2 := by
  rw [colsWord]
  split
  · rename_i hx
    have hx' := USize.lt_iff_toNat_lt.mp hx
    have hb : (batchWord W x).toNat = min batch (W.toNat - x.toNat) := batchWord_eq (by omega) hx
    have hle : x.toNat + (batchWord W x).toNat ≤ W.toNat := by
      have := Nat.min_le_right batch (W.toNat - x.toNat); omega
    have hbw : (batchWord W x).toNat * (a1 - a0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by rw [hb]; exact Nat.min_le_left _ _)) hbT
    have e1 : (x + batchWord W x).toNat = x.toNat + (batchWord W x).toNat := uadd (by omega)
    have pos : 0 < (batchWord W x).toNat := by rw [hb]; simp only [batch]; omega
    have hn : a1 - a0 < 1073741824 := by simp only [batch] at hbT; omega
    dsimp only
    have one := colLinesTo_cf hK hN hT
      (loadColsWord K hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
      n par sn pw A hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
      (fun m hm => by
        rw [A.len] at hm
        have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
        rw [Nat.succ_mul] at this; omega) (x.toNat + (batchWord W x).toNat) rfl (by omega)
      (fun c k hc hk => by
        rw [u0, Nat.zero_add]
        exact loadColsWord_cells K hN hT n par sn pw A hpw hH P x _ (by omega) hbw hn v c k hc hk)
    have rest := colsWord_cf hK hN hT n par sn pw W A hpw hH hW hbT
      (colLinesTo K hN hT
        (loadColsWord K hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
        n par pw hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
        (fun m hm => by
          rw [A.len] at hm
          have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
          rw [Nat.succ_mul] at this; omega)).1
      (loadColsWord K hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
      (colLinesTo K hN hT
        (loadColsWord K hN hT n par sn pw A hpw hH P x (batchWord W x) (by omega) hbw hn v)
        n par pw hpw P ok 0 x (batchWord W x) (by rw [u0, A.len]; omega)
        (fun m hm => by
          rw [A.len] at hm
          have := Nat.mul_le_mul_right pw.toNat (show m + 1 ≤ a1 - a0 from hm)
          rw [Nat.succ_mul] at this; omega)).2 (x + batchWord W x)
    exact ColCF.comp hW (Nat.le_add_right _ _) hle one (rest.cast rfl e1 rfl rfl rfl)
  · rename_i hx
    have hx' : ¬ x.toNat < W.toNat := fun h => hx (USize.lt_iff_toNat_lt.mpr h)
    exact ColCF.none (by omega) _ _
termination_by W.toNat - x.toNat
decreasing_by omega

/-! ## Levels and the entry point -/

/-- `q`, `ok'` are the cells and flag after levels `k, k − 1, …, 1` from `p`, `ok`: per level a
row pass, then a column pass. -/
def LevelsCF (L : LineOp) (tc : Rect) (pw : Nat) :
    Nat → (Nat → Int32) → (Nat → Int32) → Bool → Bool → Prop
  | 0, p, q, ok, ok' => p = q ∧ ok = ok'
  | k + 1, p, q, ok, ok' => ∃ r o1 s o2,
    RowCF L pw (halfN tc k).x0 (halfN tc k).x1 0 ((halfN tc k).y1 - (halfN tc k).y0) p r ok o1 ∧
    ColCF L pw (halfN tc k).y0 (halfN tc k).y1 0 ((halfN tc k).x1 - (halfN tc k).x0) r s o1 o2 ∧
    LevelsCF L tc pw k s q o2 ok'

/-- Two closed-form transforms from equal cells and flags agree. -/
theorem LevelsCF.agree {L : LineOp} {tc : Rect} {pw : Nat} (hpw : 0 < pw) :
    ∀ {k : Nat} {p q q' : Nat → Int32} {ok o o' : Bool}, LevelsCF L tc pw k p q ok o →
      LevelsCF L tc pw k p q' ok o' → q = q' ∧ o = o'
  | 0, _, _, _, _, _, _, ⟨a, b⟩, ⟨c, d⟩ => ⟨a.symm.trans c, b.symm.trans d⟩
  | _ + 1, _, _, _, _, _, _, ⟨_, _, _, _, r1, c1, l1⟩, ⟨_, _, _, _, r2, c2, l2⟩ => by
    obtain ⟨rfl, rfl⟩ := r1.agree hpw r2
    obtain ⟨rfl, rfl⟩ := c1.agree hpw c2
    exact l1.agree hpw l2

/-- `levelsWord` in closed form, for any kernel. -/
theorem levelsWord_cf {K : LineKernel} {L : LineOp} (hK : Implements K L) {N T : Nat}
    (hN : N < 1073741824) (hT : T < 1073741824) (tc : Rect) (pw : Nat)
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : (tc.y1 - tc.y0) * pw ≤ N) (hpos : pw < 1073741824)
    (hT1 : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    ∀ (k : Nat) (P : Cells N) (v : Vector Int32 T) (ok : Bool),
      LevelsCF L tc pw k (rdc P) (rdc (levelsWord K hN hT tc pw hpw hph hpos hT1 hT2 k P v ok).1) ok
        (levelsWord K hN hT tc pw hpw hph hpos hT1 hT2 k P v ok).2
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, P, v, ok => by
    have hr := halfN_le tc k
    have hW := Nat.le_trans hr.1 hpw
    have hH := Nat.le_trans (Nat.mul_le_mul_right pw hr.2) hph
    have hB := Nat.le_trans (Nat.mul_le_mul_left batch hr.2) hT1
    have hy : (halfN tc k).y1 - (halfN tc k).y0 < 1073741824 := by
      simp only [batch] at hB; omega
    have epw : (USize.ofNat pw).toNat = pw := ofNat_small (by omega)
    have ew : (USize.ofNat ((halfN tc k).x1 - (halfN tc k).x0)).toNat =
      (halfN tc k).x1 - (halfN tc k).x0 := ofNat_small (by omega)
    have eh : (USize.ofNat ((halfN tc k).y1 - (halfN tc k).y0)).toNat =
      (halfN tc k).y1 - (halfN tc k).y0 := ofNat_small (by omega)
    exact ⟨_, _, _, _,
      (rowsWord_cf hK hN hT _ _ _ (USize.ofNat pw)
        (axis_of (halfN tc k).x0 (halfN tc k).x1 (by omega)) (Nat.le_trans hr.1 hT2) (by omega)
        (by omega) P v ok 0 (USize.ofNat ((halfN tc k).y1 - (halfN tc k).y0)) (fun y hy => by
          have := Nat.mul_le_mul_right pw
            (show y + 1 ≤ (halfN tc k).y1 - (halfN tc k).y0 by omega)
          rw [Nat.succ_mul] at this; rw [u0, epw]; omega) 0 _
        (by rw [u0, Nat.zero_mul]) (by omega)).cast epw rfl,
      (colsWord_cf hK hN hT _ _ _ (USize.ofNat pw)
        (USize.ofNat ((halfN tc k).x1 - (halfN tc k).x0))
        (axis_of (halfN tc k).y0 (halfN tc k).y1 hy) (by omega) (by rw [epw]; exact hH)
        (by omega) hB _ _ _ 0).cast epw u0 ew rfl rfl,
      levelsWord_cf hK hN hT tc pw hpw hph hpos hT1 hT2 k _ _ _⟩

/-- **Compiled = reference, for any kernel.** The compiled transform equals `slow` when `slow`
refuses planes of the wrong shape, keeps empty planes, and otherwise returns a plane `P` of the
same shape (or `none`, by the flag `o`) in the closed form of the same line operator. -/
theorem idwtWord_eq {K : LineKernel} {L : LineOp} (hK : Implements K L)
    {slow : Unit → Option Plane} (p : Plane) (tc : Rect) (nl : Nat)
    (shape : ¬(p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0) → slow () = none)
    (empty : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 →
      p.width = 0 ∨ p.height = 0 → slow () = some p)
    (run : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 → ¬(p.width = 0 ∨ p.height = 0) →
      ∃ (P : Buf (p.width * p.height)) (o : Bool), slow () = (if o then some P.1 else none) ∧
        (P.1.width = p.width ∧ P.1.height = p.height) ∧
        LevelsCF L tc p.width nl (rdb (⟨p, rfl⟩ : Buf (p.width * p.height))) (rdb P) true o) :
    slow () = idwtWord K slow p tc nl := by
  unfold idwtWord
  split
  · rename_i hw
    split
    · rename_i hz; exact empty hw hz
    · rename_i hz
      dsimp only
      split
      · rename_i hg
        obtain ⟨P, o, e, D, C⟩ := run hw hz
        obtain ⟨A, B⟩ := C.agree (by omega) (levelsWord_cf hK hg.1 hg.2 tc p.width (by omega)
          (by rw [← hw.2, Nat.mul_comm]; exact Nat.le_refl _)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg.2)
          (by rw [← hw.2]; exact Nat.le_max_right _ _)
          (by rw [← hw.1]; exact Nat.le_max_left _ _)
          nl ⟨p.data, p.size_eq⟩ (Vector.replicate _ 0) true)
        rw [e, B]
        exact ite_congr rfl
          (fun _ => congrArg some (Plane.ext_data D.1 D.2 (data_ext _ _ A.symm).symm))
          (fun _ => rfl)
      · rfl
  · rename_i hw; exact shape hw

end JPEG2000.DWTLines
