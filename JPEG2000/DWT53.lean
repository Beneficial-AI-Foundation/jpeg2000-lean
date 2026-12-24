import JPEG2000.Bytes
import JPEG2000.DWTLines
import Spec.DWT53

/-!
# Fast inverse 5/3 wavelet (in-place lifting on `Int32` planes)

Plan.md §5.2 "DWT", §5.4 (fixed width with a checked slow path), §6 item 5 (row pass, then
column pass over batches of columns); T.800 Annex F.3 (`IDWT`, `2D_SR`, `2D_INTERLEAVE`,
`HOR_SR`, `VER_SR`, `1D_SR`, `1D_EXTR`, `1D_FILTR_5-3R`, equations F-4, F-5, F-6) and
Annex B.5 (resolution rectangles `⌈tc / 2^(NL−r)⌉`).

## Layout (the interface Tier-1 / Tier-2 write into)

The input is one tile-component plane of size `(tcx1 − tcx0) × (tcy1 − tcy0)` holding the
sub-bands in the *Mallat layout* (as OpenJPEG's tile-component buffer): for every level the
resolution rectangle `R = [u0, u1) × [v0, v1)` occupies the top-left `W × H` corner
(`W = u1 − u0`, `H = v1 − v0`); with `sn = ⌈u1/2⌉ − ⌈u0/2⌉` low columns and
`sv = ⌈v1/2⌉ − ⌈v0/2⌉` low rows,

* LL (the next coarser resolution) is at `[0, sn) × [0, sv)`,
* HL at `[sn, W) × [0, sv)`, LH at `[0, sn) × [sv, H)`, HH at `[sn, W) × [sv, H)`,

each band stored from its first band coordinate (`bandRect` of `JPEG2000.Tier2.Geometry`).
Band sample `(bx, by)` of HL at level `nb` therefore sits at plane position
`(sn + bx − hl.x0, by − hl.y0)`, etc. (`Layout` below gives the per-level numbers). After
`idwt53` the plane holds the reconstructed tile-component samples, row-major from
`(tcx0, tcy0)`.

## Algorithm

From the coarsest level to the finest: each row of `R` is loaded *interleaved* into a
scratch buffer (low samples at absolute even positions, high samples at odd ones — the
parity of `u0` decides which comes first), lifted in place (F-5 on even positions, then
F-6 on odd positions, mirrored neighbours at both ends = F-4 extension) and stored back;
then batches of up to 8 columns are loaded row by row (contiguous reads), lifted per column
and stored back. Both axes use the same packed byte-buffer loop, specialized for F-5 and F-6.
Compiled code runs `idwt53Word`, the same transform on the loops of `JPEG2000.DWTLines`
(`idwt53Fast_eq_word`). `Buf`, `srcIdx`, `halfN` and `batch` are defined in that file.

## Numbers

Cells are `Int32`; each lifting step is computed in `Int64` from `Int32` operands, so it is
exact (`|l + r + 2| < 2^33`); narrowing back to `Int32` is checked (a flag, no branch in the
loop). Analytic bound, for reference: if every input satisfies `|y| ≤ B`, F-5 gives
`|x_even| ≤ B + (2B + 2)/4` and F-6 `|x_odd| ≤ B + |x_even|`, i.e. one 1-D pass grows the
magnitude by at most `2.5B + 2`; with `B < 2^(bitdepth + guard + NL)` (Annex E) an 8-bit,
NL = 5 stream stays far below `2^31`. Whenever any narrowing would overflow, the whole
tile-component is recomputed by the slow path: the `Int` specification `Spec.DWT53.srMulti`
(materialised level by level), saturated to `Int32` at the end. Saturation is harmless for
the decoder: the following stage clamps to the component's bit depth, whose range lies
inside `Int32`.

## Correspondence with the spec

`toDec` reads the Mallat-layout plane as a `Spec.DWT53.Dec` (absolute band coordinates);
the slow path is `Spec.DWT53.srMulti` on it. Proved: the `Int64` lifting steps are exact
(`upd_exact`, `pred_exact`), and the in-place 1-D kernel computes `1D_SR` exactly whenever
its overflow flag stays set (`lift1d_eq_sr1d`, every length, offset and start parity).
The row/column load–store loops and level composition are proved in `Spec.DWTPlane`
(`idwt53Fast_spec`) and exercised by `Tests/DWT53.lean`.
-/

namespace JPEG2000.DWT53

open JPEG2000.Bytes
open JPEG2000.Header (Rect)
open JPEG2000.DWTLines

/-- The error location of this module. -/
def loc : Location := .at .dwt

/-! ## 1-D lifting kernel -/

/-- F-5 or F-6 at a single interleaved position. -/
@[inline] def liftCell {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (hi : i < n) (ok : Bool) : Buf N × Bool :=
  let l := lnb i
  let r := rnb n i
  have hl : l < n := by simp only [l, lnb]; split <;> omega
  have hr : r < n := by simp only [r, rnb]; split <;> omega
  let xl := (b.get (off + l) (by omega)).toInt64
  let xr := (b.get (off + r) (by omega)).toInt64
  let xi := (b.get (off + i) (by omega)).toInt64
  let v : Int64 := if upd then xi - ((xl + xr + 2) >>> 2) else xi + ((xl + xr) >>> 1)
  let w := v.toInt32
  (b.set (off + i) w (by omega), ok && w.toInt64 == v)

/-- Only the byte buffer changes during a pass. Thread it directly through the loop
and reconstruct the original plane dimensions once at the end. -/
@[specialize upd] private def liftData {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (d : { a : ByteArray // a.size = 4 * N }) (i : Nat) (ok : Bool) :
    { a : ByteArray // a.size = 4 * N } × Bool :=
  if hi : i < n then
    let b : Buf N := ⟨⟨N, 1, d.val, by simpa using d.property⟩, Nat.mul_one _⟩
    let (q, ok) := liftCell upd off n hN hn b i hi ok
    liftData upd off n hN hn ⟨q.val.data, by rw [q.val.size_eq, q.property]⟩ (i + 2) ok
  else (d, ok)
termination_by n - i

/-- One lifting pass over cells `[off, off + n)` (`n ≥ 2`), visiting `i, i + 2, …`:
`upd = true` is F-5 (`x −= ⌊(l + r + 2)/4⌋`), `upd = false` is F-6 (`x += ⌊(l + r)/2⌋`),
where `l, r` are the neighbours mirrored at both ends (F-4). `ok` becomes `false` if a
result does not fit in `Int32`. -/
@[inline] def liftPass {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (ok : Bool) : Buf N × Bool :=
  let (d, ok) := liftData upd off n hN hn ⟨b.val.data, by rw [b.val.size_eq, b.property]⟩ i ok
  (⟨{ b.val with data := d.val, size_eq := by rw [b.property]; exact d.property }, b.property⟩, ok)

/-- One iteration of the packed loop viewed as a step on the original plane. -/
theorem liftPass_step {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (ok : Bool) :
    liftPass upd off n hN hn b i ok =
      if hi : i < n then
        let (q, ok) := liftCell upd off n hN hn b i hi ok
        liftPass upd off n hN hn q (i + 2) ok
      else (b, ok) := by
  unfold liftPass
  rw [liftData]
  by_cases hi : i < n <;> simp only [hi, ↓reduceDIte, liftCell] <;> rfl

/-- `1D_SR` (F.3.6) in place on cells `[off, off + n)` holding interleaved coefficients
whose first has absolute parity `par` (0 even, 1 odd). Length 1 at an odd position is
halved (`⌊y/2⌋`); length ≥ 2 runs F-5 on the even positions then F-6 on the odd ones. -/
def lift1d {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool) :
    Buf N × Bool :=
  if hn : 2 ≤ n then
    let (b, ok) := liftPass true off n hN hn b (par % 2) ok
    liftPass false off n hN hn b ((par + 1) % 2) ok
  else if h1 : n = 1 then
    if par % 2 = 1 then
      (b.set off (b.get off (by omega) >>> 1) (by omega), ok)
    else (b, ok)
  else (b, ok)

/-! ## Row and column passes -/

/-- Loads row `y` of the level `[u0, u1)` interleaved into `tmp[0, W)`. -/
def loadRow {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 y : Nat) (hW : u1 - u0 ≤ pw)
    (hy : y < N / pw) (P : Buf N) (hT : u1 - u0 ≤ T) (tmp : Buf T) (i : Nat) : Buf T :=
  if hi : i < u1 - u0 then
    let s := srcIdx u0 ((u1 + 1) / 2 - (u0 + 1) / 2) i
    have hs : s < u1 - u0 := srcIdx_lt hi
    let v := P.get (y * pw + s) (by rw [hN]; exact idx_lt (by omega) hy)
    loadRow pw hN u0 u1 y hW hy P hT (tmp.set i v (by omega)) (i + 1)
  else tmp
termination_by u1 - u0 - i

/-- Stores `tmp[0, W)` to row `y` (positions `[0, W)`). -/
def storeRow {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat) (hW : W ≤ pw)
    (hy : y < N / pw) (tmp : Buf T) (hT : W ≤ T) (P : Buf N) (i : Nat) : Buf N :=
  if hi : i < W then
    let v := tmp.get i (by omega)
    storeRow pw hN W y hW hy tmp hT (P.set (y * pw + i) v (by rw [hN]; exact idx_lt (by omega) hy))
      (i + 1)
  else P
termination_by W - i

/-- `HOR_SR` (F.3.4) on rows `y, …, v1 − v0 − 1` of the level `[u0, u1) × [v0, v1)`. -/
def rowPass {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat) (hW : u1 - u0 ≤ pw)
    (hH : H ≤ N / pw) (hT : u1 - u0 ≤ T) (P : Buf N) (tmp : Buf T) (ok : Bool) (y : Nat) :
    Buf N × Buf T × Bool :=
  if hy : y < H then
    let tmp := loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0
    let (tmp, ok) := lift1d 0 (u1 - u0) (u0 % 2) (by omega) tmp ok
    let P := storeRow pw hN (u1 - u0) y hW (by omega) tmp hT P 0
    rowPass pw hN u0 u1 H hW hH hT P tmp ok (y + 1)
  else (P, tmp, ok)
termination_by H - y

/-- Loads, for interleaved row index `i` onwards, the `bw` columns `x, …, x + bw − 1` of the
level `[v0, v1)` into `tmp` (column `c` at `[c·H, c·H + H)`, `H = v1 − v0`); reads are
row-contiguous. -/
def loadCols {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x bw : Nat)
    (hx : x + bw ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : bw * (v1 - v0) ≤ T) (P : Buf N)
    (tmp : Buf T) (i c : Nat) : Buf T :=
  if hi : i < v1 - v0 then
    if hc : c < bw then
      let s := srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) i
      have hs : s < v1 - v0 := srcIdx_lt hi
      let v := P.get (s * pw + (x + c)) (by rw [hN]; exact idx_lt (by omega) (by omega))
      have : c * (v1 - v0) + i < bw * (v1 - v0) := by
        have := idx_lt (x := i) (y := c) (w := v1 - v0) (h := bw) hi hc
        rw [Nat.mul_comm (v1 - v0) bw] at this; exact this
      loadCols pw hN v0 v1 x bw hx hH hT P (tmp.set (c * (v1 - v0) + i) v (by omega)) i (c + 1)
    else loadCols pw hN v0 v1 x bw hx hH hT P tmp (i + 1) 0
  else tmp
termination_by (v1 - v0 - i, bw - c)

/-- Stores the `bw` lifted columns of `tmp` back to plane columns `x, …, x + bw − 1`,
rows `[0, H)`. -/
def storeCols {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x bw : Nat)
    (hx : x + bw ≤ pw) (hH : H ≤ N / pw) (hT : bw * H ≤ T) (tmp : Buf T) (P : Buf N)
    (i c : Nat) : Buf N :=
  if hi : i < H then
    if hc : c < bw then
      have : c * H + i < bw * H := by
        have := idx_lt (x := i) (y := c) (w := H) (h := bw) hi hc
        rw [Nat.mul_comm H bw] at this; exact this
      let v := tmp.get (c * H + i) (by omega)
      storeCols pw hN H x bw hx hH hT tmp
        (P.set (i * pw + (x + c)) v (by rw [hN]; exact idx_lt (by omega) (by omega))) i (c + 1)
    else storeCols pw hN H x bw hx hH hT tmp P (i + 1) 0
  else P
termination_by (H - i, bw - c)

/-- Lifts the `bw` columns held in `tmp` (column `c` at `[c·H, c·H + H)`), from `c`. -/
def liftCols {T : Nat} (H par bw : Nat) (hT : bw * H ≤ T) (tmp : Buf T) (ok : Bool)
    (c : Nat) : Buf T × Bool :=
  if hc : c < bw then
    have : c * H + H ≤ bw * H := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    let (tmp, ok) := lift1d (c * H) H par (by omega) tmp ok
    liftCols H par bw hT tmp ok (c + 1)
  else (tmp, ok)
termination_by bw - c

/-- `VER_SR` (F.3.5) on columns `x, …, W − 1` of the level `[0, W) × [v0, v1)`, in batches
of up to `batch` columns. -/
def colPass {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat) (hW : W ≤ pw)
    (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (P : Buf N) (tmp : Buf T)
    (ok : Bool) (x : Nat) : Buf N × Buf T × Bool :=
  if hx : x < W then
    let bw := min batch (W - x)
    have hbw : bw * (v1 - v0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hT
    have hxb : x + bw ≤ pw := by omega
    let tmp := loadCols pw hN v0 v1 x bw hxb hH hbw P tmp 0 0
    let (tmp, ok) := liftCols (v1 - v0) (v0 % 2) bw hbw tmp ok 0
    let P := storeCols pw hN (v1 - v0) x bw hxb hH hbw tmp P 0 0
    have : 0 < bw := by simp only [bw, batch]; omega
    colPass pw hN W v0 v1 hW hH hT P tmp ok (x + bw)
  else (P, tmp, ok)
termination_by W - x

/-! ## Levels and the entry point -/

/-- Runs levels `k, k − 1, …, 1` (level `k` rebuilds the rectangle `halfN tc (k − 1)` from
its LL `halfN tc k` and the three detail bands). -/
def levels {N T : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw)
    (hT : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    Nat → Buf N → Buf T → Bool → Buf N × Bool
  | 0, P, _, ok => (P, ok)
  | k + 1, P, tmp, ok =>
    let r := halfN tc k
    have hr : r.x1 - r.x0 ≤ tc.x1 - tc.x0 ∧ r.y1 - r.y0 ≤ tc.y1 - tc.y0 := halfN_le tc k
    let (P, tmp, ok) := rowPass pw hN r.x0 r.x1 (r.y1 - r.y0) (by omega) (by omega) (by omega)
      P tmp ok 0
    let (P, tmp, ok) := colPass pw hN (r.x1 - r.x0) r.y0 r.y1 (by omega) (by omega)
      (Nat.le_trans (Nat.mul_le_mul_left _ hr.2) hT) P tmp ok 0
    levels tc pw hN hpw hph hT hT2 k P tmp ok

/-! ## Slow path: the `Int` specification -/

open JPEG2000.Spec.DWT53 (Grid Dec srMulti)

/-- The spec rectangle of a `Rect`. -/
def specRect (r : Rect) : Spec.DWT53.Rect :=
  { u0 := r.x0, u1 := r.x1, v0 := r.y0, v1 := r.y1 }

/-- A plane cell as an `Int` (0 outside the plane or at negative coordinates). -/
def cellInt (p : Plane) (x y : Int) : Int :=
  if 0 ≤ x ∧ 0 ≤ y ∧ x < p.width then
    match p.get? (y.toNat * p.width + x.toNat) with
    | some v => v.toInt
    | none => 0
  else 0

/-- The Mallat-layout plane of tile-component `tc` read as a spec decomposition with `nl`
levels: level `l` (1 … nl) has detail bands at the offsets given by the rectangle
`R = halfN tc (l − 1)` (`sn`, `sv` = size of its LL `halfN tc l`); band coordinates are
absolute (`⌊u0/2⌋ …` for HL/HH columns, `⌈u0/2⌉ …` for LL/LH columns). -/
def toDec (p : Plane) (tc : Rect) (nl : Nat) : Dec :=
  let bands := fun (l : Nat) =>
    let R := halfN tc (l - 1)
    let L := halfN tc l
    let sn : Int := L.x1 - L.x0
    let sv : Int := L.y1 - L.y0
    let hx0 : Int := R.x0 / 2
    let hy0 : Int := R.y0 / 2
    let lx0 : Int := L.x0
    let ly0 : Int := L.y0
    ((⟨fun u v => cellInt p (sn + u - hx0) (v - ly0)⟩ : Grid),
     (⟨fun u v => cellInt p (u - lx0) (sv + v - hy0)⟩ : Grid),
     (⟨fun u v => cellInt p (sn + u - hx0) (sv + v - hy0)⟩ : Grid))
  let L := halfN tc nl
  { ll := ⟨fun u v => cellInt p (u - (L.x0 : Int)) (v - (L.y0 : Int))⟩,
    details := (List.range nl).map fun i => bands (i + 1) }

/-- Saturates an `Int` to the `Int32` range. -/
def sat32 (z : Int) : Int32 :=
  if z < -2147483648 then Int32.ofInt (-2147483648)
  else if 2147483647 < z then Int32.ofInt 2147483647 else Int32.ofInt z

/-- Writes `g (x0 + x) (y0 + y)` (saturated) into every cell of a `w × h` plane. -/
def ofGrid (g : Grid) (x0 y0 : Int) (w h : Nat) : Plane := Id.run do
  let mut out : Buf (w * h) := ⟨Plane.zero w h, rfl⟩
  for hy : y in [0:h] do
    for hx : x in [0:w] do
      out := out.set (y * w + x) (sat32 (g.get (x0 + x) (y0 + y)))
        (idx_lt hx.upper hy.upper)
  return out.1

/-- Slow path: the `Int` specification `Spec.DWT53.srMulti` on `toDec`, saturated to
`Int32`. -/
def idwt53Spec (p : Plane) (tc : Rect) (nl : Nat) : Plane :=
  let g := srMulti (specRect tc) nl (toDec p tc nl)
  ofGrid g tc.x0 tc.y0 p.width p.height

/-- Fast path: in-place lifting; `none` if some intermediate value does not fit `Int32`.
`p` must be `(tc.x1 − tc.x0) × (tc.y1 − tc.y0)`. -/
def idwt53Fast (p : Plane) (tc : Rect) (nl : Nat) : Option Plane :=
  if hw : p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    if hz : p.width = 0 ∨ p.height = 0 then some p
    else
      let pw := p.width
      let N := pw * p.height
      have hpw : 0 < pw := by omega
      have hdiv : N / pw = p.height := by simp only [N]; rw [Nat.mul_div_cancel_left _ hpw]
      have hN : N = pw * (N / pw) := by rw [hdiv]
      let T := max pw (batch * p.height)
      let tmp : Buf T := ⟨Plane.zero T 1, Nat.mul_one T⟩
      let (P, ok) := levels tc pw hN (by omega) (by rw [hdiv]; omega)
        (by simp only [T]; rw [← hw.2]; exact Nat.le_max_right _ _)
        (by simp only [T]; omega) nl ⟨p, rfl⟩ tmp true
      if ok then some P.1 else none
  else none

/-! ## Production line kernel: both steps in one sweep, machine-word indices

`idwt53Fast` above is the reference form (packed scratch, one pass per lifting step, `Nat`
indices). `idwt53Word` below computes the same option and replaces it in compiled code
(`idwt53Fast_eq_word`, `@[csimp]`). It is the shared transform `DWTLines.idwtWord` (interleaving
loads, row and column loops, levels) around the line kernel `lineTo`: `fuseLine` runs F-5 and
F-6 in one sweep over the line, with the last even result and the last odd input in registers,
and stores each result straight into the plane; rows (stride 1) and columns (stride = plane
width) share it. -/

/-- F-5 at one position, in `Int64`. -/
@[inline] def updW (l r x : Int32) : Int64 := x.toInt64 - ((l.toInt64 + r.toInt64 + 2) >>> 2)

/-- F-6 at one position, in `Int64`. -/
@[inline] def prdW (l r x : Int32) : Int64 := x.toInt64 + ((l.toInt64 + r.toInt64) >>> 1)

/-- The fused sweep from odd-class position `i ≥ 1` of a line `v[vb, vb + n)`: `e` is the
result at `i − 1`, `h` the input at `i`, `dst` the plane cell of position `i`. -/
def fuseLine {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst i : USize) (e h : Int32) (ok : Bool)
    (hd : ∀ m, i.toNat + m < n.toNat → dst.toNat + m * st.toNat < N) : Cells N × Bool :=
  if hi : i < n then
    have hi' : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hi
    have h0 := hd 0 (by omega)
    have i1 : (i + 1).toNat = i.toNat + 1 := uadd1 (by omega)
    have i2 : (i + 2).toNat = i.toNat + 2 := uadd2 (by omega)
    if hj : i + 1 < n then
      have hj' : i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      have h1 := hd 1 hj'
      have p1 : (vb + (i + 1)).toNat = vb.toNat + (i.toNat + 1) := by rw [uadd (by omega), i1]
      have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      let h' := if hk : i + 2 < n then
          v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega)
        else h
      let x := updW h h' (v.uget (vb + (i + 1)) (by omega))
      let e' := x.toInt32
      let z := prdW e e' h
      let P := P.uset dst z.toInt32 (by omega) hN
      let P := P.uset (dst + st) e' (by omega) hN
      fuseLine hN hT v n vb st hv hst P (dst + st + st) (i + 2) e' h' (ok && fits x && fits z)
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
    else
      let z := prdW e e h
      (P.uset dst z.toInt32 (by omega) hN, ok && fits z)
  else (P, ok)
termination_by n.toNat - i.toNat
decreasing_by rw [i2]; omega

/-- `1D_SR` (F.3.6) of the line `v[vb, vb + n)`, whose first position has parity `par`,
stored into the plane cells `dst, dst + st, …`. -/
@[inline] def lineTo {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824) (v : Vector Int32 T)
    (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T) (hst : st.toNat < 1073741824)
    (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) : Cells N × Bool :=
  if hn : 1 < n then
    have hn' : 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, u1] at hn; exact hn
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have p1 : (vb + 1).toNat = vb.toNat + 1 := uadd1 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    let a := v.uget vb (by omega)
    let b := v.uget (vb + 1) (by omega)
    if par = 0 then
      let x := updW b b a
      fuseLine hN hT v n vb st hv hst (P.uset dst x.toInt32 (by omega) hN) (dst + st) 1
        x.toInt32 b (ok && fits x)
        (fun m hm => by have := hd (m + 1) (by rw [u1] at hm; omega); rw [Nat.succ_mul] at this; omega)
    else
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      let h' := if hk : 2 < n then
          v.uget (vb + 2) (by
            rw [USize.lt_iff_toNat_lt, u2] at hk; rw [uadd2 (by omega)]; omega)
        else a
      let x := updW a h' b
      let e := x.toInt32
      let z := prdW e e a
      let P := P.uset dst z.toInt32 (by omega) hN
      let P := P.uset (dst + st) e (by omega) hN
      fuseLine hN hT v n vb st hv hst P (dst + st + st) 2 e h' (ok && fits x && fits z)
        (fun m hm => by
          have := hd (m + 2) (by rw [u2] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
  else if h1 : n = 1 then
    have h1' : n.toNat = 1 := by rw [h1, u1]
    have h0 := hd 0 (by omega)
    let a := v.uget vb (by omega)
    (P.uset dst (if par = 1 then a >>> 1 else a) (by omega) hN, ok)
  else (P, ok)

/-- `idwt53Fast` with the shared word-indexed loops around `lineTo` (`DWTLines.idwtWord`; large
planes run `idwt53Fast` itself). Equal to `idwt53Fast` (`idwt53Fast_eq_word`). Its line buffer
has the length of the packed scratch of `idwt53Fast` and twice its bytes. -/
def idwt53Word (p : Plane) (tc : Rect) (nl : Nat) : Option Plane :=
  idwtWord (@lineTo) (fun _ => idwt53Fast p tc nl) p tc nl

/-! ## `idwt53Word = idwt53Fast`

`outV` and `outOk` are the values and the flag the 5/3 leaves of a line (`op53`). The kernel
`lineTo` computes them (`lineTo_cells`), and so do the reference loops (`levels_cf`);
`DWTLines.idwtWord_eq` concludes. -/

section WordProof

/-! ### The line operator -/

/-- F-5 at `k` on the input line `g`. -/
private def eW (n : Nat) (g : Nat → Int32) (k : Nat) : Int64 := updW (g (lnb k)) (g (rnb n k)) (g k)

/-- F-6 at `k` on the input line `g` (neighbours after F-5). -/
private def oW (n : Nat) (g : Nat → Int32) (k : Nat) : Int64 :=
  prdW (eW n g (lnb k)).toInt32 (eW n g (rnb n k)).toInt32 (g k)

/-- What `1D_SR` leaves at position `k` of a line `g` of length `n` and start parity `par`. -/
private def outV (n par : Nat) (g : Nat → Int32) (k : Nat) : Int32 :=
  if n < 2 then (if par % 2 = 1 then g k >>> 1 else g k)
  else if k % 2 = par % 2 then (eW n g k).toInt32 else (oW n g k).toInt32

/-- Every narrowing of the line fits. -/
private def outOk (n par : Nat) (g : Nat → Int32) : Prop :=
  2 ≤ n → ∀ k, k < n → fits (if k % 2 = par % 2 then eW n g k else oW n g k) = true

private theorem eW_congr {n : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k)
    (hn : 2 ≤ n) (k : Nat) (hk : k < n) : eW n g k = eW n g' k := by
  unfold eW
  rw [h k hk, h _ (lnb_lt hn hk), h _ (rnb_lt hn hk)]

private theorem oW_congr {n : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k)
    (hn : 2 ≤ n) (k : Nat) (hk : k < n) : oW n g k = oW n g' k := by
  unfold oW
  rw [h k hk, eW_congr h hn _ (lnb_lt hn hk), eW_congr h hn _ (rnb_lt hn hk)]

private theorem outV_congr {n par : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k)
    (k : Nat) (hk : k < n) : outV n par g k = outV n par g' k := by
  unfold outV
  by_cases hn : n < 2
  · rw [ift hn, ift hn, h k hk]
  · rw [iff' hn, iff' hn, eW_congr h (by omega) k hk, oW_congr h (by omega) k hk]

private theorem outOk_congr {n par : Nat} {g g' : Nat → Int32} (h : ∀ k, k < n → g k = g' k) :
    outOk n par g ↔ outOk n par g' := by
  unfold outOk
  constructor <;> intro H hn k hk <;> have := H hn k hk
  · rw [← eW_congr h hn k hk, ← oW_congr h hn k hk]; exact this
  · rw [eW_congr h hn k hk, oW_congr h hn k hk]; exact this

/-! ### Reference loops -/

/-- One reference lifting pass in closed form. `G` is the line before the pass. -/
private theorem liftPass_cells {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N)
    (hn : 2 ≤ n) (G : Nat → Int32) (w : Nat → Int64)
    (hw : ∀ k, w k = if upd then updW (G (lnb k)) (G (rnb n k)) (G k)
      else prdW (G (lnb k)) (G (rnb n k)) (G k)) (b : Buf N) (i : Nat) (ok : Bool)
    (H : ∀ k, k < n → rdb b (off + k) = if k % 2 = i % 2 ∧ k < i then (w k).toInt32 else G k) :
    (∀ k, k < n → rdb (liftPass upd off n hN hn b i ok).1 (off + k) =
      if k % 2 = i % 2 then (w k).toInt32 else G k) ∧
    (∀ j, j < off ∨ off + n ≤ j → rdb (liftPass upd off n hN hn b i ok).1 j = rdb b j) ∧
    ((liftPass upd off n hN hn b i ok).2 = true ↔
      ok = true ∧ ∀ k, i ≤ k → k < n → k % 2 = i % 2 → fits (w k) = true) := by
  rw [liftPass_step]
  split
  · rename_i hi
    have hl := H (lnb i) (lnb_lt hn hi)
    have hr := H (rnb n i) (rnb_lt hn hi)
    have hc := H i hi
    rw [iff' (by unfold lnb; split <;> omega)] at hl
    rw [iff' (by unfold rnb; split <;> omega)] at hr
    rw [iff' (by omega)] at hc
    have step : liftCell upd off n hN hn b i hi ok =
        (b.set (off + i) (w i).toInt32 (by omega), ok && fits (w i)) := by
      simp only [liftCell, rdb_get, hl, hr, hc, hw i, updW, prdW, fits]
    rw [step]
    dsimp only
    obtain ⟨r1, r2, r3⟩ := liftPass_cells upd off n hN hn G w hw
      (b.set (off + i) (w i).toInt32 (by omega)) (i + 2) (ok && fits (w i)) (by
        intro k hk
        rw [rdb_set]
        by_cases hki : k = i
        · subst hki; rw [ift rfl, ift (by omega)]
        · rw [iff' (by omega), H k hk]
          by_cases h1 : k % 2 = i % 2 ∧ k < i
          · rw [ift h1, ift (by omega)]
          · rw [iff' h1, iff' (by omega)])
    refine ⟨fun k hk => ?_, fun j hj => ?_, ?_⟩
    · rw [r1 k hk]; simp only [Nat.add_mod_right]
    · rw [r2 j hj, rdb_set, iff' (by omega)]
    · rw [r3, Bool.and_eq_true, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ k hk hkn hp => ?_, fun h => ⟨h i (by omega) hi rfl,
        fun k hk hkn hp => h k (by omega) hkn (by omega)⟩⟩
      by_cases hki : k = i
      · rw [hki]; exact h1
      · exact h2 k (by omega) hkn (by omega)
  · rename_i hi
    refine ⟨fun k hk => ?_, fun j _ => rfl, ⟨fun h => ⟨h, fun k h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩⟩
    rw [H k hk]
    by_cases hp : k % 2 = i % 2
    · rw [ift ⟨hp, by omega⟩, ift hp]
    · rw [iff' (fun h => hp h.1), iff' hp]
termination_by n - i

/-- The reference 1-D kernel in closed form. -/
private theorem lift1d_cells {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N)
    (ok : Bool) (g : Nat → Int32) (hg : ∀ k, k < n → rdb b (off + k) = g k) :
    (∀ k, k < n → rdb (lift1d off n par hN b ok).1 (off + k) = outV n par g k) ∧
    (∀ j, j < off ∨ off + n ≤ j → rdb (lift1d off n par hN b ok).1 j = rdb b j) ∧
    ((lift1d off n par hN b ok).2 = true ↔ ok = true ∧ outOk n par g) := by
  by_cases hn : 2 ≤ n
  · simp only [lift1d, hn, ↓reduceDIte]
    obtain ⟨a1, a2, a3⟩ := liftPass_cells true off n hN hn g (eW n g)
      (fun k => by simp only [↓reduceIte, eW]) b (par % 2) ok
      (fun k hk => by rw [hg k hk, iff' (by omega)])
    let G : Nat → Int32 := fun k => if k % 2 = par % 2 then (eW n g k).toInt32 else g k
    let w : Nat → Int64 := fun k => prdW (G (lnb k)) (G (rnb n k)) (G k)
    have hwo : ∀ k, k % 2 ≠ par % 2 → w k = oW n g k := by
      intro k hk
      simp only [w, G, oW]
      rw [ift (by unfold lnb; split <;> omega), iff' hk]
      congr 1
      rw [ift (by unfold rnb; split <;> omega)]
    obtain ⟨b1, b2, b3⟩ := liftPass_cells false off n hN hn G w
      (fun k => by simp only [Bool.false_eq_true, ↓reduceIte, w])
      (liftPass true off n hN hn b (par % 2) ok).1 ((par + 1) % 2)
      (liftPass true off n hN hn b (par % 2) ok).2
      (fun k hk => by
        rw [a1 k hk, iff' (show ¬ (k % 2 = (par + 1) % 2 % 2 ∧ k < (par + 1) % 2) by omega)]
        simp only [G, Nat.mod_mod])
    refine ⟨fun k hk => ?_, fun j hj => by rw [b2 j hj, a2 j hj], ?_⟩
    · rw [b1 k hk, outV, iff' (show ¬ n < 2 by omega)]
      by_cases hp : k % 2 = par % 2
      · rw [iff' (show ¬ k % 2 = (par + 1) % 2 % 2 by omega), ift hp]
        simp only [G, hp, ↓reduceIte]
      · rw [ift (show k % 2 = (par + 1) % 2 % 2 by omega), iff' hp, hwo k hp]
    · rw [b3, a3, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ _ k hk => ?_, fun h => ⟨fun k _ hk hp => ?_, fun k _ hk hp => ?_⟩⟩
      · by_cases hp : k % 2 = par % 2
        · rw [ift hp]; exact h1 k (by omega) hk (by omega)
        · rw [iff' hp, ← hwo k hp]; exact h2 k (by omega) hk (by omega)
      · have := h hn k hk; rw [ift (by omega)] at this; exact this
      · have := h hn k hk; rw [iff' (by omega), ← hwo k (by omega)] at this; exact this
  · have ho : outOk n par g := fun h => absurd h hn
    simp only [lift1d, hn, ↓reduceDIte]
    split
    · rename_i h1
      subst h1
      split
      · rename_i hp
        refine ⟨fun k hk => ?_, fun j hj => ?_, by simp only [ho, and_true]⟩
        · have : k = 0 := by omega
          subst this
          rw [Nat.add_zero, rdb_set, ift rfl, rdb_get, outV, ift (by omega), ift hp,
            ← hg 0 (by omega), Nat.add_zero]
        · rw [rdb_set, iff' (by omega)]
      · rename_i hp
        exact ⟨fun k hk => by rw [hg k hk, outV, ift (by omega), iff' hp], fun j _ => rfl,
          by simp only [ho, and_true]⟩
    · exact ⟨fun k hk => absurd hk (by omega), fun j _ => rfl, by simp only [ho, and_true]⟩

/-- `loadRow` loads row `y` interleaved: cell `k` of `tmp` is the Mallat cell `srcIdx k`. -/
private theorem loadRow_cells {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 y : Nat)
    (hW : u1 - u0 ≤ pw) (hy : y < N / pw) (P : Buf N) (hT : u1 - u0 ≤ T) (tmp : Buf T) (i : Nat) :
    ∀ k, k < u1 - u0 → rdb (loadRow pw hN u0 u1 y hW hy P hT tmp i) k =
      if k < i then rdb tmp k else rdb P (y * pw + srcIdx u0 ((u1 + 1) / 2 - (u0 + 1) / 2) k) := by
  rw [loadRow]
  split
  · rename_i hi
    intro k hk
    rw [loadRow_cells pw hN u0 u1 y hW hy P hT _ (i + 1) k hk, rdb_set]
    by_cases hki : k < i
    · simp [hki, show k < i + 1 by omega, show i ≠ k by omega]
    · by_cases hke : k = i
      · subst hke
        simp only [show k < k + 1 by omega, ↓reduceIte, hki]
        rw [rdb_get]
      · simp only [hki, show ¬ k < i + 1 by omega, ↓reduceIte]
  · rename_i hi
    intro k hk
    simp only [show k < i by omega, ↓reduceIte]
termination_by u1 - u0 - i

/-- `storeRow` writes `tmp[0, W)` to row `y`. -/
private theorem storeRow_cells {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat) (hW : W ≤ pw)
    (hy : y < N / pw) (tmp : Buf T) (hT : W ≤ T) (P : Buf N) (i : Nat) :
    ∀ j, rdb (storeRow pw hN W y hW hy tmp hT P i) j =
      if y * pw + i ≤ j ∧ j < y * pw + W then rdb tmp (j - y * pw) else rdb P j := by
  rw [storeRow]
  split
  · rename_i hi
    intro j
    rw [storeRow_cells pw hN W y hW hy tmp hT _ (i + 1) j, rdb_set]
    by_cases hj : j = y * pw + i
    · subst hj
      simp only [show ¬ (y * pw + (i + 1) ≤ y * pw + i) by omega, false_and, ↓reduceIte,
        show y * pw + i ≤ y * pw + i by omega, show y * pw + i < y * pw + W by omega, and_self,
        Nat.add_sub_cancel_left]
      rw [rdb_get]
    · simp only [show y * pw + i ≠ j by omega, ↓reduceIte]
      by_cases hc : y * pw + i ≤ j ∧ j < y * pw + W
      · simp only [hc, show y * pw + (i + 1) ≤ j ∧ j < y * pw + W by omega, and_self, ↓reduceIte]
      · simp only [hc, show ¬ (y * pw + (i + 1) ≤ j ∧ j < y * pw + W) by omega, ↓reduceIte]
  · rename_i hi
    intro j
    simp only [show ¬ (y * pw + i ≤ j ∧ j < y * pw + W) by omega, ↓reduceIte]
termination_by W - i

/-- `loadCols` loads the column batch: cell `cc·H + ii` of `tmp` is the Mallat cell
`(x + cc, srcIdx ii)`. -/
private theorem loadCols_cells {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x bw : Nat)
    (hx : x + bw ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : bw * (v1 - v0) ≤ T) (P : Buf N)
    (tmp : Buf T) (i c : Nat) :
    ∀ cc ii, cc < bw → ii < v1 - v0 →
      rdb (loadCols pw hN v0 v1 x bw hx hH hT P tmp i c) (cc * (v1 - v0) + ii) =
        if ii < i ∨ (ii = i ∧ cc < c) then rdb tmp (cc * (v1 - v0) + ii)
        else rdb P (srcIdx v0 ((v1 + 1) / 2 - (v0 + 1) / 2) ii * pw + (x + cc)) := by
  rw [loadCols]
  split
  · rename_i hi
    split
    · rename_i hc
      intro cc ii hcc hii
      rw [loadCols_cells pw hN v0 v1 x bw hx hH hT P _ i (c + 1) cc ii hcc hii, rdb_set]
      by_cases he : c * (v1 - v0) + i = cc * (v1 - v0) + ii
      · obtain ⟨h1, h2⟩ := idx_inj' hi hii he
        subst h1; subst h2
        simp only [Nat.lt_irrefl, false_or, true_and, Nat.lt_succ_self, ↓reduceIte]
        have := idx_lt (x := i) (y := c) (w := v1 - v0) (h := bw) hi hc
        rw [Nat.mul_comm (v1 - v0) bw] at this
        rw [rdb_get]
      · simp only [he, ↓reduceIte]
        have hne : ¬ (ii = i ∧ cc = c) := fun ⟨a, b⟩ => he (by rw [a, b])
        by_cases h1 : ii < i ∨ (ii = i ∧ cc < c)
        · simp only [h1, show ii < i ∨ (ii = i ∧ cc < c + 1) by omega, ↓reduceIte]
        · simp only [h1, show ¬ (ii < i ∨ (ii = i ∧ cc < c + 1)) by omega, ↓reduceIte]
    · rename_i hc
      intro cc ii hcc hii
      rw [loadCols_cells pw hN v0 v1 x bw hx hH hT P _ (i + 1) 0 cc ii hcc hii]
      by_cases h1 : ii < i ∨ (ii = i ∧ cc < c)
      · simp only [h1, show ii < i + 1 ∨ (ii = i + 1 ∧ cc < 0) by omega, ↓reduceIte]
      · simp only [h1, show ¬ (ii < i + 1 ∨ (ii = i + 1 ∧ cc < 0)) by omega, ↓reduceIte]
  · rename_i hi
    intro cc ii hcc hii
    simp only [show ii < i ∨ (ii = i ∧ cc < c) by omega, ↓reduceIte]
termination_by (v1 - v0 - i, bw - c)

/-- `storeCols` writes the batch back: plane cell `(xx, ii)` for `x ≤ xx < x + bw`, `ii < H`
is `tmp[(xx − x)·H + ii]`. -/
private theorem storeCols_cells {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x bw : Nat)
    (hx : x + bw ≤ pw) (hH : H ≤ N / pw) (hT : bw * H ≤ T) (tmp : Buf T) (P : Buf N)
    (i c : Nat) :
    ∀ ii xx, xx < pw → rdb (storeCols pw hN H x bw hx hH hT tmp P i c) (ii * pw + xx) =
      if ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i < ii ∨ (ii = i ∧ c ≤ xx - x)) then
        rdb tmp ((xx - x) * H + ii)
      else rdb P (ii * pw + xx) := by
  rw [storeCols]
  split
  · rename_i hi
    split
    · rename_i hc
      intro ii xx hxx
      rw [storeCols_cells pw hN H x bw hx hH hT tmp _ i (c + 1) ii xx hxx, rdb_set]
      by_cases he : i * pw + (x + c) = ii * pw + xx
      · obtain ⟨h1, h2⟩ := idx_inj' (by omega) hxx he
        subst h1; subst h2
        have e1 : x + c - x = c := by omega
        simp only [e1, Nat.lt_irrefl, false_or, true_and, ↓reduceIte, hi,
          show ¬ (c + 1 ≤ c) by omega, show x ≤ x + c by omega, show x + c < x + bw by omega,
          Nat.le_refl, and_self]
        have := idx_lt (x := i) (y := c) (w := H) (h := bw) hi hc
        rw [Nat.mul_comm H bw] at this
        rw [rdb_get]
      · simp only [he, ↓reduceIte]
        have hne : ¬ (ii = i ∧ xx = x + c) := fun ⟨a, b⟩ => he (by rw [a, b])
        by_cases h1 : ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i < ii ∨ (ii = i ∧ c ≤ xx - x))
        · simp only [h1, show ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i < ii ∨ (ii = i ∧ c + 1 ≤ xx - x))
            by omega]
        · simp only [h1, show ¬ (ii < H ∧ x ≤ xx ∧ xx < x + bw ∧
            (i < ii ∨ (ii = i ∧ c + 1 ≤ xx - x))) by omega, ↓reduceIte]
    · rename_i hc
      intro ii xx hxx
      rw [storeCols_cells pw hN H x bw hx hH hT tmp _ (i + 1) 0 ii xx hxx]
      by_cases h1 : ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i < ii ∨ (ii = i ∧ c ≤ xx - x))
      · simp only [h1, show ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i + 1 < ii ∨ (ii = i + 1 ∧ 0 ≤ xx - x))
          by omega]
      · simp only [h1, show ¬ (ii < H ∧ x ≤ xx ∧ xx < x + bw ∧
          (i + 1 < ii ∨ (ii = i + 1 ∧ 0 ≤ xx - x))) by omega, ↓reduceIte]
  · rename_i hi
    intro ii xx hxx
    simp only [show ¬ (ii < H ∧ x ≤ xx ∧ xx < x + bw ∧ (i < ii ∨ (ii = i ∧ c ≤ xx - x))) by omega,
      ↓reduceIte]
termination_by (H - i, bw - c)

/-! ### The reference passes in closed form -/

private theorem outOk_small {n par : Nat} {g : Nat → Int32} (h : n < 2) : outOk n par g :=
  fun h2 => absurd h2 (by omega)

/-- The 5/3 line operator. -/
private abbrev op53 : LineOp where
  val := outV
  fits := outOk
  val_congr := outV_congr
  fits_congr := outOk_congr
  fits_small := outOk_small

private theorem rowPass_cf {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (hT : u1 - u0 ≤ T) (P : Buf N) (tmp : Buf T) (ok : Bool)
    (y : Nat) : RowCF op53 pw u0 u1 y H (rdb P) (rdb (rowPass pw hN u0 u1 H hW hH hT P tmp ok y).1) ok
      (rowPass pw hN u0 u1 H hW hH hT P tmp ok y).2.2 := by
  rw [rowPass]
  split
  · rename_i hy
    have L := loadRow_cells pw hN u0 u1 y hW (by omega) P hT tmp 0
    obtain ⟨c1, c2, c3⟩ := lift1d_cells 0 (u1 - u0) (u0 % 2) (by omega)
      (loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0) ok (rowG pw u0 u1 (rdb P) y)
      (fun k hk => by rw [Nat.zero_add, L k hk, iff' (by omega)]; rfl)
    dsimp only
    refine RowCF.comp hW (Nat.le_succ y) hy ⟨fun yy xx hx => ?_, ?_⟩
      (rowPass_cf pw hN u0 u1 H hW hH hT _ _ _ (y + 1))
    · rw [storeRow_cells]
      by_cases hc : yy = y ∧ xx < u1 - u0
      · obtain ⟨rfl, hx'⟩ := hc
        rw [ift (by omega), ift (by omega), show yy * pw + xx - yy * pw = 0 + xx by omega, c1 xx hx']
      · rw [iff' (show ¬ (y ≤ yy ∧ yy < y + 1 ∧ xx < u1 - u0) by omega), iff']
        intro h
        have := idx_inj' (y := yy) (x := xx) (y' := y) (x' := yy * pw + xx - y * pw) hx (by omega) (by omega)
        exact hc ⟨this.1, by omega⟩
    · rw [c3]
      exact and_congr_right fun _ => ⟨fun h yy l1 l2 => by rw [show yy = y by omega]; exact h,
        fun h => h y (Nat.le_refl _) (Nat.lt_succ_self _)⟩
  · exact RowCF.none (by omega) _ _
termination_by H - y

private theorem seg_lt' {cc c H ii : Nat} (h : cc < c) (hi : ii < H) : cc * H + ii < c * H := by
  have : (cc + 1) * H ≤ c * H := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this; omega

/-- The packed column lines after `liftCols`. -/
private theorem liftCols_cells {T : Nat} (H par bw : Nat) (hT : bw * H ≤ T) (tmp : Buf T)
    (ok : Bool) (c : Nat) :
    (∀ cc ii, cc < bw → ii < H → rdb (liftCols H par bw hT tmp ok c).1 (cc * H + ii) =
      if c ≤ cc then outV H par (fun k => rdb tmp (cc * H + k)) ii else rdb tmp (cc * H + ii)) ∧
    ((liftCols H par bw hT tmp ok c).2 = true ↔ ok = true ∧
      ∀ cc, c ≤ cc → cc < bw → outOk H par (fun k => rdb tmp (cc * H + k))) := by
  rw [liftCols]
  split
  · rename_i hc
    have hseg : c * H + H ≤ bw * H := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    obtain ⟨c1, c2, c3⟩ := lift1d_cells (c * H) H par (by omega) tmp ok
      (fun k => rdb tmp (c * H + k)) (fun k _ => rfl)
    dsimp only
    obtain ⟨d1, d2⟩ := liftCols_cells H par bw hT (lift1d (c * H) H par (by omega) tmp ok).1
      (lift1d (c * H) H par (by omega) tmp ok).2 (c + 1)
    have same : ∀ cc, c + 1 ≤ cc → ∀ k, k < H →
        rdb (lift1d (c * H) H par (by omega) tmp ok).1 (cc * H + k) = rdb tmp (cc * H + k) := by
      intro cc hcc k hk
      have := Nat.mul_le_mul_right H hcc
      rw [Nat.succ_mul] at this
      exact c2 _ (.inr (by omega))
    refine ⟨fun cc ii hcc hii => ?_, ?_⟩
    · rw [d1 cc ii hcc hii]
      by_cases h1 : c + 1 ≤ cc
      · rw [ift h1, ift (by omega), outV_congr (same cc h1) ii hii]
      · rw [iff' h1]
        by_cases h2 : cc = c
        · subst h2; rw [ift (Nat.le_refl _), c1 ii hii]
        · have := seg_lt' (show cc < c by omega) hii
          rw [iff' (by omega), c2 _ (.inl this)]
    · rw [d2, c3, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨u, w⟩ cc l1 l2 => ?_, fun u => ⟨u c (Nat.le_refl _) hc,
        fun cc l1 l2 => (outOk_congr (same cc l1)).mpr (u cc (by omega) l2)⟩⟩
      by_cases h2 : cc = c
      · subst h2; exact u
      · exact (outOk_congr (same cc (by omega))).mp (w cc (by omega) l2)
  · exact ⟨fun cc ii h1 _ => by rw [iff' (by omega)],
      ⟨fun h => ⟨h, fun cc l1 l2 => absurd l2 (by omega)⟩, fun h => h.1⟩⟩
termination_by bw - c

/-- One reference batch of columns in closed form. -/
private theorem colBatch_cf {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (v0 v1 x bw : Nat)
    (hx : x + bw ≤ pw) (hH : v1 - v0 ≤ N / pw) (hbw : bw * (v1 - v0) ≤ T) (P : Buf N)
    (tmp : Buf T) (ok : Bool) (s : Buf T × Bool)
    (hs : s = liftCols (v1 - v0) (v0 % 2) bw hbw
      (loadCols pw hN v0 v1 x bw hx hH hbw P tmp 0 0) ok 0) :
    ColCF op53 pw v0 v1 x (x + bw) (rdb P)
      (rdb (storeCols pw hN (v1 - v0) x bw hx hH hbw s.1 P 0 0)) ok s.2 := by
  subst hs
  have L := loadCols_cells pw hN v0 v1 x bw hx hH hbw P tmp 0 0
  obtain ⟨c1, c2⟩ := liftCols_cells (v1 - v0) (v0 % 2) bw hbw
    (loadCols pw hN v0 v1 x bw hx hH hbw P tmp 0 0) ok 0
  have line : ∀ cc, cc < bw → ∀ k, k < v1 - v0 →
      rdb (loadCols pw hN v0 v1 x bw hx hH hbw P tmp 0 0) (cc * (v1 - v0) + k) =
        colG pw v0 v1 (rdb P) (x + cc) k := by
    intro cc hcc k hk
    rw [L cc k hcc hk, iff' (by omega)]; rfl
  refine ⟨fun yy xx hxx => ?_, ?_⟩
  · rw [storeCols_cells _ _ _ _ _ _ _ _ _ _ _ _ yy xx hxx]
    by_cases hc : x ≤ xx ∧ xx < x + bw ∧ yy < v1 - v0
    · rw [ift hc, ift ⟨hc.2.2, hc.1, hc.2.1, by omega⟩, c1 (xx - x) yy (by omega) hc.2.2,
        ift (Nat.zero_le _), outV_congr (line (xx - x) (by omega)) yy hc.2.2,
        show x + (xx - x) = xx by omega]
    · rw [iff' hc, iff' (by omega)]
  · rw [c2]
    refine and_congr_right fun _ => ⟨fun h xx l1 l2 => ?_, fun h cc _ l2 =>
      (outOk_congr (line cc l2)).mpr (h (x + cc) (by omega) (by omega))⟩
    have := (outOk_congr (line (xx - x) (by omega))).mp (h (xx - x) (Nat.zero_le _) (by omega))
    rw [show x + (xx - x) = xx by omega] at this
    exact this

private theorem colPass_cf {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (P : Buf N) (tmp : Buf T)
    (ok : Bool) (x : Nat) : ColCF op53 pw v0 v1 x W (rdb P)
      (rdb (colPass pw hN W v0 v1 hW hH hT P tmp ok x).1) ok
      (colPass pw hN W v0 v1 hW hH hT P tmp ok x).2.2 := by
  rw [colPass]
  split
  · rename_i hx
    have pos : 0 < min batch (W - x) := by simp only [batch]; omega
    have hle : x + min batch (W - x) ≤ W := by omega
    have hbw : min batch (W - x) * (v1 - v0) ≤ T :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hT
    dsimp only
    exact ColCF.comp hW (Nat.le_add_right _ _) hle
      (colBatch_cf pw hN v0 v1 x (min batch (W - x)) (by omega) hH hbw P tmp ok _ rfl)
      (colPass_cf pw hN W v0 v1 hW hH hT _ _ _ (x + min batch (W - x)))
  · exact ColCF.none (by omega) _ _
termination_by W - x
decreasing_by omega

/-! ### The line kernel in closed form -/

/-- Value of the line operator at a position of a line of length ≥ 2. -/
private theorem outV_even {n par k : Nat} {g : Nat → Int32} (hn : 2 ≤ n) (h : k % 2 = par % 2) :
    outV n par g k = (eW n g k).toInt32 := by unfold outV; rw [iff' (by omega), ift h]

private theorem outV_odd {n par k : Nat} {g : Nat → Int32} (hn : 2 ≤ n) (h : k % 2 ≠ par % 2) :
    outV n par g k = (oW n g k).toInt32 := by unfold outV; rw [iff' (by omega), iff' h]

/-- The fused sweep in closed form. -/
private theorem fuseLine_cells {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (pos : 0 < st.toNat) (P : Cells N) (dst i : USize) (e h : Int32)
    (ok : Bool) (hd : ∀ m, i.toNat + m < n.toNat → dst.toNat + m * st.toNat < N) (par : Nat)
    (g : Nat → Int32) (hg : ∀ k, k < n.toNat → rdl v (vb.toNat + k) = g k) (hn : 2 ≤ n.toNat)
    (hi1 : 1 ≤ i.toNat) (hp : i.toNat % 2 ≠ par % 2)
    (he : e = (eW n.toNat g (i.toNat - 1)).toInt32) (hh : i.toNat < n.toNat → h = g i.toNat) :
    (∀ m, i.toNat + m < n.toNat → rdc (fuseLine hN hT v n vb st hv hst P dst i e h ok hd).1
      (dst.toNat + m * st.toNat) = outV n.toNat par g (i.toNat + m)) ∧
    (∀ j, (∀ m, i.toNat + m < n.toNat → j ≠ dst.toNat + m * st.toNat) →
      rdc (fuseLine hN hT v n vb st hv hst P dst i e h ok hd).1 j = rdc P j) ∧
    ((fuseLine hN hT v n vb st hv hst P dst i e h ok hd).2 = true ↔ ok = true ∧
      ∀ k, i.toNat ≤ k → k < n.toNat →
        fits (if k % 2 = par % 2 then eW n.toNat g k else oW n.toNat g k) = true) := by
  rw [fuseLine]
  split
  · rename_i hi
    have hi' : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp hi
    have h0 := hd 0 (by omega)
    have i1 : (i + 1).toNat = i.toNat + 1 := uadd1 (by omega)
    have i2 : (i + 2).toNat = i.toNat + 2 := uadd2 (by omega)
    have hh := hh hi'
    have ln : lnb i.toNat = i.toNat - 1 := by unfold lnb; rw [iff' (by omega)]
    split
    · rename_i hj
      have hj' : i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      have h1 := hd 1 hj'
      have p1 : (vb + (i + 1)).toNat = vb.toNat + (i.toNat + 1) := by rw [uadd (by omega), i1]
      have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      have rn : rnb n.toNat i.toNat = i.toNat + 1 := by unfold rnb; rw [ift hj']
      -- the next odd-class input (mirrored at the end)
      have hr : (if hk : i + 2 < n then
          v.uget (vb + (i + 2)) (by
            rw [USize.lt_iff_toNat_lt, i2] at hk; rw [uadd (by omega), i2]; omega)
          else h) = g (rnb n.toNat (i.toNat + 1)) := by
        unfold rnb
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          rw [line_get, uadd (by omega), i2, hg _ hk, ift hk]
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, i2] at hk
          rw [iff' (by omega), hh]; rfl
      have hx : updW h (g (rnb n.toNat (i.toNat + 1))) (v.uget (vb + (i + 1)) (by omega)) =
          eW n.toNat g (i.toNat + 1) := by
        rw [line_get, p1, hg _ hj', hh]
        unfold eW
        rw [show lnb (i.toNat + 1) = i.toNat by unfold lnb; rw [iff' (by omega)]; rfl]
      have hz : prdW e (eW n.toNat g (i.toNat + 1)).toInt32 h = oW n.toNat g i.toNat := by
        unfold oW; rw [ln, rn, he, hh]
      dsimp only
      simp only [hr, hx, hz]
      obtain ⟨r1, r2, r3⟩ := fuseLine_cells hN hT v n vb st hv hst pos
        ((P.uset dst (oW n.toNat g i.toNat).toInt32 (by omega) hN).uset (dst + st)
          (eW n.toNat g (i.toNat + 1)).toInt32 (by omega) hN) (dst + st + st) (i + 2)
        (eW n.toNat g (i.toNat + 1)).toInt32 (g (rnb n.toNat (i.toNat + 1)))
        (ok && fits (eW n.toNat g (i.toNat + 1)) && fits (oW n.toNat g i.toNat))
        (fun m hm => by
          have := hd (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
        par g hg hn (by omega) (by omega)
        (by rw [show (i + 2).toNat - 1 = i.toNat + 1 by omega])
        (fun hk => by rw [i2] at hk ⊢; unfold rnb; rw [ift hk])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · match m, hm with
        | 0, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, iff' (by omega), rdc_set, ift (by omega),
            Nat.add_zero, outV_odd hn hp]
        | 1, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, ift (by omega), outV_even hn (by omega)]
        | m + 2, hm =>
          refine (congrArg (rdc _) ?_).trans ((r1 m (by omega)).trans
            (congrArg (outV n.toNat par g) ?_))
          · rw [t2, Nat.succ_mul, Nat.succ_mul]; omega
          · omega
      · have j0 := hj 0 (by omega)
        have j1 := hj 1 (by omega)
        rw [r2 j (fun m hm => by
          have := hj (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
      · rw [r3, Bool.and_eq_true, Bool.and_eq_true, and_assoc, and_assoc]
        refine and_congr_right fun _ => ⟨fun ⟨a, b, c⟩ k k1 k2 => ?_, fun H => ⟨?_, ?_, fun k k1 k2 =>
          H k (by omega) k2⟩⟩
        · by_cases ka : k = i.toNat
          · subst ka; rw [iff' hp]; exact b
          · by_cases kb : k = i.toNat + 1
            · subst kb; rw [ift (by omega)]; exact a
            · exact c k (by omega) k2
        · have := H (i.toNat + 1) (by omega) hj'
          rw [ift (by omega)] at this; exact this
        · have := H i.toNat (by omega) hi'
          rw [iff' hp] at this; exact this
    · rename_i hj
      have hj' : ¬ i.toNat + 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, i1] at hj; exact hj
      have rn : rnb n.toNat i.toNat = i.toNat - 1 := by unfold rnb; rw [iff' hj']
      have hz : prdW e e h = oW n.toNat g i.toNat := by
        unfold oW; rw [ln, rn, he, hh]
      dsimp only
      rw [hz]
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · have : m = 0 := by omega
        subst this
        rw [rdc_set, ift (by omega), Nat.add_zero, outV_odd hn hp]
      · rw [rdc_set, iff' (by have := hj 0 (by omega); omega)]
      · rw [Bool.and_eq_true]
        refine and_congr_right fun _ => ⟨fun a k k1 k2 => ?_, fun H => ?_⟩
        · have : k = i.toNat := by omega
          subst this; rw [iff' hp]; exact a
        · have := H i.toNat (by omega) hi'
          rw [iff' hp] at this; exact this
  · rename_i hi
    have hi' : ¬ i.toNat < n.toNat := fun h => hi (USize.lt_iff_toNat_lt.mpr h)
    exact ⟨fun m hm => absurd hm (by omega), fun j _ => rfl,
      ⟨fun h => ⟨h, fun k k1 k2 => absurd k2 (by omega)⟩, fun h => h.1⟩⟩
termination_by n.toNat - i.toNat
decreasing_by omega

/-- The line kernel in closed form. -/
private theorem lineTo_cells {N T : Nat} (hN : N < 1073741824) (hT : T < 1073741824)
    (v : Vector Int32 T) (n par vb st : USize) (hv : vb.toNat + n.toNat ≤ T)
    (hst : st.toNat < 1073741824) (pos : 0 < st.toNat) (P : Cells N) (dst : USize) (ok : Bool)
    (hd : ∀ m, m < n.toNat → dst.toNat + m * st.toNat < N) (hp : par.toNat < 2)
    (g : Nat → Int32) (hg : ∀ k, k < n.toNat → rdl v (vb.toNat + k) = g k) :
    (∀ m, m < n.toNat → rdc (lineTo hN hT v n par vb st hv hst P dst ok hd).1
      (dst.toNat + m * st.toNat) = outV n.toNat par.toNat g m) ∧
    (∀ j, (∀ m, m < n.toNat → j ≠ dst.toNat + m * st.toNat) →
      rdc (lineTo hN hT v n par vb st hv hst P dst ok hd).1 j = rdc P j) ∧
    ((lineTo hN hT v n par vb st hv hst P dst ok hd).2 = true ↔
      ok = true ∧ outOk n.toNat par.toNat g) := by
  unfold lineTo
  split
  · rename_i hn
    have hn' : 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, u1] at hn; exact hn
    have h0 := hd 0 (by omega)
    have h1 := hd 1 (by omega)
    have p1 : (vb + 1).toNat = vb.toNat + 1 := uadd1 (by omega)
    have t1 : (dst + st).toNat = dst.toNat + st.toNat := uadd (by omega)
    have ga : v.uget vb (by omega) = g 0 := by rw [line_get, ← hg 0 (by omega)]; rfl
    have gb : v.uget (vb + 1) (by omega) = g 1 := by rw [line_get, p1, hg 1 hn']
    have l1 : lnb 1 = 0 := rfl
    split
    · rename_i hpar
      have hp0 : par.toNat = 0 := by rw [hpar, u0]
      have hx : updW (g 1) (g 1) (g 0) = eW n.toNat g 0 := by
        unfold eW rnb lnb; rw [ift rfl, ift (by omega)]
      dsimp only
      simp only [ga, gb, hx]
      obtain ⟨r1, r2, r3⟩ := fuseLine_cells hN hT v n vb st hv hst pos
        (P.uset dst (eW n.toNat g 0).toInt32 (by omega) hN) (dst + st) 1 (eW n.toNat g 0).toInt32
        (g 1) (ok && fits (eW n.toNat g 0))
        (fun m hm => by have := hd (m + 1) (by rw [u1] at hm; omega); rw [Nat.succ_mul] at this; omega)
        par.toNat g hg (by omega) (by rw [u1]; omega) (by rw [u1, hp0]; omega) (by rw [u1])
        (fun _ => by rw [u1])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · cases m with
        | zero =>
          rw [r2 _ (fun m _ => by omega), rdc_set, ift (by omega), outV_even (by omega) (by omega)]
        | succ m =>
          refine (congrArg (rdc _) ?_).trans ((r1 m (by rw [u1]; omega)).trans
            (congrArg (outV n.toNat par.toNat g) ?_))
          · rw [t1, Nat.succ_mul]; omega
          · rw [u1]; omega
      · have j0 := hj 0 (by omega)
        rw [r2 j (fun m hm => by
          rw [u1] at hm; have := hj (m + 1) (by omega); rw [Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega)]
      · rw [r3, Bool.and_eq_true, and_assoc, u1]
        refine and_congr_right fun _ => ⟨fun ⟨a, b⟩ _ k hk => ?_, fun H => ⟨?_, fun k _ hk =>
          H (by omega) k hk⟩⟩
        · by_cases k0 : k = 0
          · subst k0; rw [ift (by omega)]; exact a
          · exact b k (by omega) hk
        · have := H (by omega) 0 (by omega)
          rw [ift (by omega)] at this; exact this
    · rename_i hpar
      have hp1 : par.toNat = 1 := by
        have : par.toNat ≠ 0 := fun h => hpar (USize.toNat_inj.mp (by rw [h, u0]))
        omega
      have t2 : (dst + st + st).toNat = dst.toNat + st.toNat + st.toNat := by
        rw [uadd (by omega), t1]
      have hr : (if hk : 2 < n then
          v.uget (vb + 2) (by
            rw [USize.lt_iff_toNat_lt, u2] at hk; rw [uadd2 (by omega)]; omega)
          else g 0) = g (rnb n.toNat 1) := by
        unfold rnb
        split
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u2] at hk
          rw [line_get, uadd2 (by omega), hg _ hk, ift hk]
        · rename_i hk
          rw [USize.lt_iff_toNat_lt, u2] at hk
          rw [iff' (by omega)]
      have hx : updW (g 0) (g (rnb n.toNat 1)) (g 1) = eW n.toNat g 1 := by
        unfold eW; rw [l1]
      have hz : prdW (eW n.toNat g 1).toInt32 (eW n.toNat g 1).toInt32 (g 0) = oW n.toNat g 0 := by
        unfold oW
        rw [show lnb 0 = 1 from rfl, show rnb n.toNat 0 = 1 by unfold rnb; rw [ift (by omega)]]
      dsimp only
      simp only [ga, gb, hr, hx, hz]
      obtain ⟨r1, r2, r3⟩ := fuseLine_cells hN hT v n vb st hv hst pos
        ((P.uset dst (oW n.toNat g 0).toInt32 (by omega) hN).uset (dst + st)
          (eW n.toNat g 1).toInt32 (by omega) hN) (dst + st + st) 2 (eW n.toNat g 1).toInt32
        (g (rnb n.toNat 1)) (ok && fits (eW n.toNat g 1) && fits (oW n.toNat g 0))
        (fun m hm => by
          have := hd (m + 2) (by rw [u2] at hm; omega)
          rw [Nat.succ_mul, Nat.succ_mul] at this; omega)
        par.toNat g hg (by omega) (by rw [u2]; omega) (by rw [u2, hp1]; omega) (by rw [u2])
        (fun hk => by rw [u2] at hk ⊢; unfold rnb; rw [ift hk])
      refine ⟨fun m hm => ?_, fun j hj => ?_, ?_⟩
      · match m, hm with
        | 0, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, iff' (by omega), rdc_set, ift (by omega),
            outV_odd (by omega) (by omega)]
        | 1, _ =>
          rw [r2 _ (fun m _ => by omega), rdc_set, ift (by omega),
            outV_even (by omega) (by omega)]
        | m + 2, hm =>
          refine (congrArg (rdc _) ?_).trans ((r1 m (by rw [u2]; omega)).trans
            (congrArg (outV n.toNat par.toNat g) ?_))
          · rw [t2, Nat.succ_mul, Nat.succ_mul]; omega
          · rw [u2]; omega
      · have j0 := hj 0 (by omega)
        have j1 := hj 1 (by omega)
        rw [r2 j (fun m hm => by
          rw [u2] at hm
          have := hj (m + 2) (by omega); rw [Nat.succ_mul, Nat.succ_mul] at this; omega),
          rdc_set, iff' (by omega), rdc_set, iff' (by omega)]
      · rw [r3, Bool.and_eq_true, Bool.and_eq_true, and_assoc, and_assoc, u2]
        refine and_congr_right fun _ => ⟨fun ⟨a, b, c⟩ _ k hk => ?_, fun H => ⟨?_, ?_, fun k _ hk =>
          H (by omega) k hk⟩⟩
        · by_cases k0 : k = 0
          · subst k0; rw [iff' (by omega)]; exact b
          · by_cases k1 : k = 1
            · subst k1; rw [ift (by omega)]; exact a
            · exact c k (by omega) hk
        · have := H (by omega) 1 (by omega)
          rw [ift (by omega)] at this; exact this
        · have := H (by omega) 0 (by omega)
          rw [iff' (by omega)] at this; exact this
  · rename_i hn
    have hn' : ¬ 1 < n.toNat := by rw [USize.lt_iff_toNat_lt, u1] at hn; exact hn
    have ho : outOk n.toNat par.toNat g := outOk_small (by omega)
    split
    · rename_i h1
      have h1' : n.toNat = 1 := by rw [h1, u1]
      have h0 := hd 0 (by omega)
      have ga : v.uget vb (by omega) = g 0 := by rw [line_get, ← hg 0 (by omega)]; rfl
      dsimp only
      rw [ga]
      refine ⟨fun m hm => ?_, fun j hj => ?_, by simp only [ho, and_true]⟩
      · have : m = 0 := by omega
        subst this
        rw [rdc_set, ift (by omega)]
        unfold outV
        rw [ift (show n.toNat < 2 by omega)]
        by_cases hq : par = 1
        · rw [ift hq, ift (by rw [hq, u1])]
        · have : par.toNat ≠ 1 := fun h => hq (USize.toNat_inj.mp (by rw [h, u1]))
          rw [iff' hq, iff' (by omega)]
      · rw [rdc_set, iff' (by have := hj 0 (by omega); omega)]
    · rename_i h1
      have h1' : n.toNat ≠ 1 := fun h => h1 (USize.toNat_inj.mp (by rw [h, u1]))
      exact ⟨fun m hm => absurd hm (by omega), fun j _ => rfl, by simp only [ho, and_true]⟩

/-! ### Dimensions of the reference planes -/

private theorem storeRow_dims {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W y : Nat)
    (hW : W ≤ pw) (hy : y < N / pw) (tmp : Buf T) (hT : W ≤ T) (P : Buf N) (i : Nat) :
    (storeRow pw hN W y hW hy tmp hT P i).1.width = P.1.width ∧
    (storeRow pw hN W y hW hy tmp hT P i).1.height = P.1.height := by
  rw [storeRow]
  split
  · exact storeRow_dims pw hN W y hW hy tmp hT _ (i + 1)
  · exact ⟨rfl, rfl⟩
termination_by W - i

private theorem storeCols_dims {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (H x bw : Nat)
    (hx : x + bw ≤ pw) (hH : H ≤ N / pw) (hT : bw * H ≤ T) (tmp : Buf T) (P : Buf N)
    (i c : Nat) : (storeCols pw hN H x bw hx hH hT tmp P i c).1.width = P.1.width ∧
      (storeCols pw hN H x bw hx hH hT tmp P i c).1.height = P.1.height := by
  rw [storeCols]
  split
  · split
    · exact storeCols_dims pw hN H x bw hx hH hT tmp _ i (c + 1)
    · exact storeCols_dims pw hN H x bw hx hH hT tmp P (i + 1) 0
  · exact ⟨rfl, rfl⟩
termination_by (H - i, bw - c)

private theorem rowPass_dims {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (u0 u1 H : Nat)
    (hW : u1 - u0 ≤ pw) (hH : H ≤ N / pw) (hT : u1 - u0 ≤ T) (P : Buf N) (tmp : Buf T) (ok : Bool)
    (y : Nat) : (rowPass pw hN u0 u1 H hW hH hT P tmp ok y).1.1.width = P.1.width ∧
      (rowPass pw hN u0 u1 H hW hH hT P tmp ok y).1.1.height = P.1.height := by
  rw [rowPass]
  split
  · have a := rowPass_dims pw hN u0 u1 H hW hH hT
      (storeRow pw hN (u1 - u0) y hW (by omega) (lift1d 0 (u1 - u0) (u0 % 2) (by omega)
        (loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0) ok).1 hT P 0)
      (lift1d 0 (u1 - u0) (u0 % 2) (by omega)
        (loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0) ok).1
      (lift1d 0 (u1 - u0) (u0 % 2) (by omega)
        (loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0) ok).2 (y + 1)
    have b := storeRow_dims pw hN (u1 - u0) y hW (by omega) (lift1d 0 (u1 - u0) (u0 % 2) (by omega)
        (loadRow pw hN u0 u1 y hW (by omega) P hT tmp 0) ok).1 hT P 0
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · exact ⟨rfl, rfl⟩
termination_by H - y

private theorem colPass_dims {N T : Nat} (pw : Nat) (hN : N = pw * (N / pw)) (W v0 v1 : Nat)
    (hW : W ≤ pw) (hH : v1 - v0 ≤ N / pw) (hT : batch * (v1 - v0) ≤ T) (P : Buf N) (tmp : Buf T)
    (ok : Bool) (x : Nat) : (colPass pw hN W v0 v1 hW hH hT P tmp ok x).1.1.width = P.1.width ∧
      (colPass pw hN W v0 v1 hW hH hT P tmp ok x).1.1.height = P.1.height := by
  rw [colPass]
  split
  · have : 0 < min batch (W - x) := by simp only [batch]; omega
    dsimp only
    exact ⟨(colPass_dims pw hN W v0 v1 hW hH hT _ _ _ (x + min batch (W - x))).1.trans
        (storeCols_dims ..).1,
      (colPass_dims pw hN W v0 v1 hW hH hT _ _ _ (x + min batch (W - x))).2.trans
        (storeCols_dims ..).2⟩
  · exact ⟨rfl, rfl⟩
termination_by W - x

private theorem levels_dims {N T : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw)
    (hT : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) (k : Nat) :
    ∀ (P : Buf N) (tmp : Buf T) (ok : Bool),
      (levels tc pw hN hpw hph hT hT2 k P tmp ok).1.1.width = P.1.width ∧
      (levels tc pw hN hpw hph hT hT2 k P tmp ok).1.1.height = P.1.height := by
  induction k with
  | zero => intro P tmp ok; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P tmp ok
    simp only [levels]
    exact ⟨(ih _ _ _).1.trans ((colPass_dims ..).1.trans (rowPass_dims ..).1),
      (ih _ _ _).2.trans ((colPass_dims ..).2.trans (rowPass_dims ..).2)⟩

/-- The reference level loops in closed form. -/
private theorem levels_cf {N T : Nat} (tc : Rect) (pw : Nat) (hN : N = pw * (N / pw))
    (hpw : tc.x1 - tc.x0 ≤ pw) (hph : tc.y1 - tc.y0 ≤ N / pw)
    (hT : batch * (tc.y1 - tc.y0) ≤ T) (hT2 : tc.x1 - tc.x0 ≤ T) :
    ∀ (k : Nat) (P : Buf N) (tmp : Buf T) (ok : Bool),
      LevelsCF op53 tc pw k (rdb P) (rdb (levels tc pw hN hpw hph hT hT2 k P tmp ok).1) ok
        (levels tc pw hN hpw hph hT hT2 k P tmp ok).2
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, _, _, _ => ⟨_, _, _, _, rowPass_cf .., colPass_cf ..,
      levels_cf tc pw hN hpw hph hT hT2 k _ _ _⟩

end WordProof

/-- **The compiled 5/3 transform is the reference transform**: same planes byte for byte, and
the same refusals (`none` exactly when some lifting result leaves `Int32`). -/
@[csimp] theorem idwt53Fast_eq_word : @idwt53Fast = @idwt53Word := by
  funext p tc nl
  refine idwtWord_eq (L := op53) (slow := fun _ => idwt53Fast p tc nl) ⟨lineTo_cells⟩ p tc nl
    (fun hw => ?_) (fun hw hz => ?_) (fun hw hz => ?_) <;> dsimp only [idwt53Fast]
  · rw [dite_eq_right_of_eq_false (eq_false hw)]
  · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hz)]
  · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_right_of_eq_false (eq_false hz)]
    exact ⟨_, _, rfl, levels_dims .., levels_cf ..⟩

/-- `IDWT` (F.3.1) with the 5/3 reversible filter on one tile-component: `p` holds the
sub-bands of `nl` decomposition levels of the tile-component rectangle `tc` in the Mallat
layout (module doc); the result holds the reconstructed samples. Fast `Int32` lifting,
falling back to the exact `Int` specification (saturated to `Int32`) when an intermediate
value would overflow. Errors when the plane's size differs from `tc`'s. -/
def idwt53 (p : Plane) (tc : Rect) (nl : Nat) : Except Error Plane :=
  if p.width = tc.x1 - tc.x0 ∧ p.height = tc.y1 - tc.y0 then
    match idwt53Fast p tc nl with
    | some q => .ok q
    | none => .ok (idwt53Spec p tc nl)
  else .error (.malformed loc
    s!"DWT plane {p.width}×{p.height} differs from tile-component {tc.x1 - tc.x0}×{tc.y1 - tc.y0}")

/-! ## The 1-D kernel computes `1D_SR` exactly (fast = spec, one dimension) -/

section KernelProof

open JPEG2000.Spec.DWT53 (Sig Sym sr1d ext unupdate unpredict)

/-- `>>> 2` on `Int64` is floor division by 4. -/
private theorem shr2 (x : Int64) : (x >>> 2).toInt = x.toInt / 4 := by
  show (Int64.shiftRight x 2).toInt = _
  simp only [Int64.shiftRight, BitVec.sshiftRight']
  rw [← Int64.toInt_toBitVec]
  show (BitVec.sshiftRight _ _).toInt = _
  rw [BitVec.toInt_sshiftRight, Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

/-- `>>> 1` on `Int64` is floor division by 2. -/
private theorem shr1 (x : Int64) : (x >>> 1).toInt = x.toInt / 2 := by
  show (Int64.shiftRight x 1).toInt = _
  simp only [Int64.shiftRight, BitVec.sshiftRight']
  rw [← Int64.toInt_toBitVec]
  show (BitVec.sshiftRight _ _).toInt = _
  rw [BitVec.toInt_sshiftRight, Int64.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

/-- `>>> 1` on `Int32` is floor division by 2. -/
private theorem shr1_32 (x : Int32) : (x >>> 1).toInt = x.toInt / 2 := by
  show (Int32.shiftRight x 1).toInt = _
  simp only [Int32.shiftRight, BitVec.sshiftRight']
  rw [← Int32.toInt_toBitVec]
  show (BitVec.sshiftRight _ _).toInt = _
  rw [BitVec.toInt_sshiftRight, Int32.toInt_toBitVec, Int.shiftRight_eq_div_pow]
  rfl

/-- `bmod 2^64` is the identity on small integers. -/
private theorem bm64 (z : Int) (h1 : -2^62 ≤ z) (h2 : z < 2^62) : z.bmod (2^64) = z := by
  apply Int.bmod_eq_of_le <;> omega

/-- The `Int64` F-5 step on `Int32` operands is exact (no `Int64` overflow). -/
theorem upd_exact (a b c : Int32) :
    (c.toInt64 - ((a.toInt64 + b.toInt64 + 2) >>> 2)).toInt
      = c.toInt - (a.toInt + b.toInt + 2) / 4 := by
  have ha1 := a.toInt_lt; have ha2 := a.le_toInt
  have hb1 := b.toInt_lt; have hb2 := b.le_toInt
  have hc1 := c.toInt_lt; have hc2 := c.le_toInt
  rw [Int64.toInt_sub, shr2, Int64.toInt_add, Int64.toInt_add, Int32.toInt_toInt64,
    Int32.toInt_toInt64, Int32.toInt_toInt64]
  have h2 : (2 : Int64).toInt = 2 := rfl
  rw [h2, bm64 (a.toInt + b.toInt) (by omega) (by omega),
    bm64 (a.toInt + b.toInt + 2) (by omega) (by omega)]
  rw [bm64 _ (by omega) (by omega)]

/-- The `Int64` F-6 step on `Int32` operands is exact (no `Int64` overflow). -/
theorem pred_exact (a b c : Int32) :
    (c.toInt64 + ((a.toInt64 + b.toInt64) >>> 1)).toInt = c.toInt + (a.toInt + b.toInt) / 2 := by
  have ha1 := a.toInt_lt; have ha2 := a.le_toInt
  have hb1 := b.toInt_lt; have hb2 := b.le_toInt
  have hc1 := c.toInt_lt; have hc2 := c.le_toInt
  rw [Int64.toInt_add, shr1, Int64.toInt_add, Int32.toInt_toInt64, Int32.toInt_toInt64,
    Int32.toInt_toInt64]
  rw [bm64 (a.toInt + b.toInt) (by omega) (by omega)]
  rw [bm64 _ (by omega) (by omega)]

/-- A checked narrowing keeps the value. -/
theorem narrow_exact (v : Int64) (h : v.toInt32.toInt64 = v) : v.toInt32.toInt = v.toInt := by
  rw [← Int32.toInt_toInt64, h]

/-- The value one lifting pass writes at position `k` from the values `g`. -/
def passVal (upd : Bool) (n : Nat) (g : Nat → Int) (k : Nat) : Int :=
  if upd then g k - (g (lnb k) + g (rnb n k) + 2) / 4 else g k + (g (lnb k) + g (rnb n k)) / 2

/-- The accumulated flag only goes from `true` to `false`. -/
theorem liftPass_ok {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (b : Buf N) (i : Nat) (ok : Bool) (h : (liftPass upd off n hN hn b i ok).2 = true) :
    ok = true := by
  rw [liftPass_step] at h
  split at h
  · have := liftPass_ok upd off n hN hn _ _ _ h
    simp only [Bool.and_eq_true] at this
    exact this.1
  · exact h
termination_by n - i

/-- One lifting pass, when its flag stays `true`, writes `passVal` (computed from the
values before the pass) at every position of its parity class and leaves the others. -/
theorem liftPass_spec {N : Nat} (upd : Bool) (off n : Nat) (hN : off + n ≤ N) (hn : 2 ≤ n)
    (g : Nat → Int) (b : Buf N) (i : Nat) (ok : Bool)
    (H : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt =
      if k % 2 = i % 2 ∧ k < i then passVal upd n g k else g k)
    (hok : (liftPass upd off n hN hn b i ok).2 = true) :
    ∀ k (hk : k < n), ((liftPass upd off n hN hn b i ok).1.get (off + k) (by omega)).toInt =
      if k % 2 = i % 2 then passVal upd n g k else g k := by
  rw [liftPass_step] at hok ⊢
  simp only [liftCell] at hok ⊢
  split
  · rename_i hi
    simp only [hi, ↓reduceDIte] at hok
    have hok0 := liftPass_ok upd off n hN hn _ _ _ hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok0
    have hrec := liftPass_spec upd off n hN hn g _ (i + 2) _ ?_ hok
    · intro k hk
      rw [hrec k hk]
      simp only [Nat.add_mod_right]
    · intro k hk
      rw [Buf.get_set]
      by_cases hki : off + i = off + k
      · have hk' : k = i := by omega
        subst hk'
        simp only [↓reduceIte, Nat.add_mod_right, Nat.lt_add_right_iff_pos, and_self,
          show 0 < 2 by omega]
        rw [narrow_exact _ hok0.2]
        have hl := H (lnb k) (by unfold lnb; split <;> omega)
        have hr := H (rnb n k) (by unfold rnb; split <;> omega)
        have hc := H k hk
        have hpl : ¬ (lnb k % 2 = k % 2 ∧ lnb k < k) := by unfold lnb; split <;> omega
        have hpr : ¬ (rnb n k % 2 = k % 2 ∧ rnb n k < k) := by unfold rnb; split <;> omega
        simp only [hpl, hpr, Nat.lt_irrefl, and_false, ↓reduceIte] at hl hr hc
        cases upd
        · simp only [Bool.false_eq_true, ↓reduceIte, passVal]
          rw [pred_exact, hl, hr, hc]
        · simp only [↓reduceIte, passVal]
          rw [upd_exact, hl, hr, hc]
      · simp only [hki, ↓reduceIte]
        rw [H k hk]
        have hne : k ≠ i := by omega
        by_cases hp : k % 2 = i % 2
        · have : k < i ↔ k < i + 2 := by omega
          simp only [hp, Nat.add_mod_right, true_and, this]
        · simp only [hp, Nat.add_mod_right, false_and]
  · rename_i hi
    intro k hk
    rw [H k hk]
    by_cases hp : k % 2 = i % 2
    · simp only [hp, true_and, show k < i by omega, ↓reduceIte]
    · simp only [hp, false_and, ↓reduceIte]
termination_by n - i

/-- `unupdate` preserves the symmetries. -/
theorem unupdate_sym {i0 L : Int} {f : Sig} (h : Sym i0 L f) : Sym i0 L (unupdate f) := by
  obtain ⟨hm, hp⟩ := h
  constructor
  · intro j
    simp only [unupdate]
    have e1 : 2 * i0 - j - 1 = 2 * i0 - (j + 1) := by omega
    have e2 : 2 * i0 - j + 1 = 2 * i0 - (j - 1) := by omega
    have hpar : (2 * i0 - j) % 2 = 0 ↔ j % 2 = 0 := by omega
    rw [e1, e2, hm, hm, hm]
    by_cases hj : j % 2 = 0
    · simp only [hj, hpar.mpr hj, ↓reduceIte]; omega
    · have : ¬ (2 * i0 - j) % 2 = 0 := fun h => hj (hpar.mp h)
      simp only [hj, this, ↓reduceIte]
  · intro j
    simp only [unupdate]
    have e1 : j + 2 * L - 1 = (j - 1) + 2 * L := by omega
    have e2 : j + 2 * L + 1 = (j + 1) + 2 * L := by omega
    have hpar : (j + 2 * L) % 2 = 0 ↔ j % 2 = 0 := by omega
    rw [e1, e2, hp, hp, hp]
    by_cases hj : j % 2 = 0
    · simp only [hj, hpar.mpr hj, ↓reduceIte]
    · have : ¬ (j + 2 * L) % 2 = 0 := fun h => hj (hpar.mp h)
      simp only [hj, this, ↓reduceIte]

/-- For a symmetric signal, the left neighbour of position `k` is the cell `lnb k`. -/
theorem sym_left {i0 : Int} {n : Nat} {f : Sig} (hf : Sym i0 ((n : Int) - 1) f)
    (k : Nat) (hk : k < n) : f (i0 + k - 1) = f (i0 + (lnb k : Nat)) := by
  unfold lnb
  split
  · rename_i h0
    subst h0
    rw [← hf.1 (i0 + ((0 : Nat) : Int) - 1)]; congr 1; omega
  · congr 1; omega

/-- For a symmetric signal, the right neighbour of position `k < n` is the cell `rnb n k`. -/
theorem sym_right {i0 : Int} {n : Nat} {f : Sig} (hf : Sym i0 ((n : Int) - 1) f) (hn : 2 ≤ n)
    (k : Nat) (hk : k < n) : f (i0 + k + 1) = f (i0 + (rnb n k : Nat)) := by
  unfold rnb
  split
  · congr 1; omega
  · rename_i h
    have hk' : k = n - 1 := by omega
    subst hk'
    have e1 := hf.2 (i0 + ((n - 1 : Nat) : Int) + 1 - 2 * ((n : Int) - 1))
    rw [show i0 + ((n - 1 : Nat) : Int) + 1 - 2 * ((n : Int) - 1) + 2 * ((n : Int) - 1)
      = i0 + ((n - 1 : Nat) : Int) + 1 by omega] at e1
    rw [e1, ← hf.1]
    congr 1; omega

/-- **Fast = spec, 1-D kernel.** If `lift1d` keeps its flag, every cell holds exactly
`1D_SR` (`Spec.DWT53.sr1d`) of the input cells, for every length and every absolute start
`i0` of parity `par`. -/
theorem lift1d_eq_sr1d {N : Nat} (off n par : Nat) (hN : off + n ≤ N) (b : Buf N) (ok : Bool)
    (i0 : Int) (hpar : i0 % 2 = (par % 2 : Nat)) (y : Sig)
    (hy : ∀ k (hk : k < n), (b.get (off + k) (by omega)).toInt = y (i0 + k))
    (hok : (lift1d off n par hN b ok).2 = true) :
    ∀ k (hk : k < n), ((lift1d off n par hN b ok).1.get (off + k) (by omega)).toInt =
      sr1d i0 (i0 + n) y (i0 + k) := by
  intro k hk
  by_cases hn : 2 ≤ n
  · simp only [lift1d, hn, ↓reduceDIte] at hok ⊢
    -- Pass 1 (F-5 on the even class), then pass 2 (F-6 on the odd class).
    let g : Nat → Int := fun m => y (i0 + m)
    let s1 := liftPass true off n hN hn b (par % 2) ok
    have hok1 : s1.2 = true := liftPass_ok false off n hN hn _ _ _ hok
    have H1 := liftPass_spec true off n hN hn g b (par % 2) ok (by
      intro m hm; rw [hy m hm]
      have : ¬ (m % 2 = par % 2 % 2 ∧ m < par % 2) := by omega
      simp only [this, ↓reduceIte, g]) hok1
    let g2 : Nat → Int := fun m => if m % 2 = par % 2 % 2 then passVal true n g m else g m
    have H2 := liftPass_spec false off n hN hn g2 s1.1 ((par + 1) % 2) s1.2 (by
      intro m hm; rw [H1 m hm]
      have : ¬ (m % 2 = (par + 1) % 2 % 2 ∧ m < (par + 1) % 2) := by omega
      simp only [this, ↓reduceIte, g2]) hok
    rw [H2 k hk]
    -- The spec side.
    have hne : ¬ i0 + (n : Int) ≤ i0 := by omega
    have hn1 : ¬ i0 + (n : Int) = i0 + 1 := by omega
    have hl : i0 + 2 ≤ i0 + (n : Int) := by omega
    simp only [sr1d, hne, hn1, ↓reduceIte]
    have hE := JPEG2000.Spec.DWT53.ext_sym hl y
    have hU := unupdate_sym hE
    rw [show i0 + (n : Int) - i0 - 1 = (n : Int) - 1 by omega] at hE hU
    have hEk : ∀ m, m < n → ext i0 (i0 + n) y (i0 + m) = g m := by
      intro m hm
      simp only [ext, g]
      rw [JPEG2000.Spec.DWT53.pse_id (by omega) (by omega)]
    -- Values of `unupdate (ext y)` on the even class.
    have hUk : ∀ m, m < n → m % 2 = par % 2 →
        unupdate (ext i0 (i0 + n) y) (i0 + m) = passVal true n g m := by
      intro m hm hpm
      have hev : (i0 + (m : Int)) % 2 = 0 := by omega
      simp only [unupdate, hev, ↓reduceIte, passVal]
      rw [show i0 + (m : Int) - 1 = i0 + m - 1 from rfl, sym_left hE m hm,
        sym_right hE hn m hm, hEk m hm, hEk (lnb m) (by unfold lnb; split <;> omega),
        hEk (rnb n m) (by unfold rnb; split <;> omega)]
    by_cases hpk : k % 2 = (par + 1) % 2 % 2
    · -- odd position: F-6
      have hod : (i0 + (k : Int)) % 2 = 1 := by omega
      simp only [hpk, ↓reduceIte, passVal, Bool.false_eq_true, unpredict, hod]
      have hkc : ¬ k % 2 = par % 2 % 2 := by omega
      have hl2 : lnb k % 2 = par % 2 % 2 := by unfold lnb; split <;> omega
      have hr2 : rnb n k % 2 = par % 2 % 2 := by unfold rnb; split <;> omega
      have hodd : ¬ (i0 + (k : Int)) % 2 = 0 := by omega
      simp only [g2, hkc, hl2, hr2, ↓reduceIte]
      rw [sym_left hU k hk, sym_right hU hn k hk,
        hUk (lnb k) (by unfold lnb; split <;> omega) (by omega),
        hUk (rnb n k) (by unfold rnb; split <;> omega) (by omega)]
      simp only [unupdate, hodd, ↓reduceIte, hEk k hk]
    · -- even position: F-5 only
      have hev : (i0 + (k : Int)) % 2 = 0 := by omega
      have hkc : k % 2 = par % 2 % 2 := by omega
      simp only [↓reduceIte, g2, hkc, unpredict, show ¬ (i0 + (k : Int)) % 2 = 1 by omega,
        show ¬ (par % 2 % 2 = (par + 1) % 2 % 2) by omega]
      rw [hUk k hk (by omega)]
  · -- lengths 0 and 1
    have hn' : n = 1 := by omega
    subst hn'
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [sr1d, ↓reduceIte, show i0 + ((1 : Nat) : Int) = i0 + 1 by omega]
    simp only [lift1d, show ¬ 2 ≤ 1 by omega, ↓reduceDIte]
    have hy0 := hy 0 (by omega)
    simp only [Nat.add_zero] at hy0
    simp only [Nat.add_zero, show ¬ i0 + 1 ≤ i0 by omega, ↓reduceIte]
    by_cases hp : par % 2 = 1
    · have : ¬ i0 % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, this, Buf.get_set]
      rw [shr1_32, hy0]
    · have : i0 % 2 = 0 := by omega
      simp only [hp, ↓reduceIte, this]
      rw [hy0]

end KernelProof

end JPEG2000.DWT53
