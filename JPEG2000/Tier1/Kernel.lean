import JPEG2000.MQKernel
import JPEG2000.Tier1.Decode

/-!
# Tier-1 coding passes on machine registers (T.800 Annex D, task 8.2k)

Plan.md §4 (C3), §5.2 "Tier-1 / EBCOT", §6 items 1–4.

The passes of `JPEG2000.Tier1.Decode` carry the MQ decoder as a heap record and index with
boxed `Nat`s. The compiled code runs the kernels below instead (`@[csimp]` theorems at the end;
the reference definitions, and every theorem about them, are unchanged):

* one loop (`kLoop`) runs a whole pass. Stripes, columns, rows, indices and the MQ registers
  (`MQ.Kernel.Regs`) are loop variables, so nothing is allocated until the pass ends;
* flag words and magnitudes are read and written with `USize` indices (`rd`, `wr`);
* each decision is `MQ.Kernel.stepU`;
* the zero-column skip of `spCol`/`mrCol` is dropped. It repeats the four flag reads of the
  column and measured slower; a skipped column is one whose row steps do nothing
  (`spCol_eq`, `mrCol_eq`).

`kLoop_eq` is the simulation, once for all passes: a kernel whose column start and row step
agree with a reference column computes `scanBlock` of that column. A pass runs its kernel only
when `MqFits` holds (register ranges, buffers and block below 4 GiB, checked once per pass) and
runs the reference pass otherwise, so the equalities hold for every state. The raw passes of
D.6 use the same loop in `JPEG2000.Tier1.Modes`. `fillRow` writes its cells at machine offsets
(`fillRow_eq_kernel`).
-/

namespace JPEG2000.Tier1.Kernel

open JPEG2000 JPEG2000.MQ.Kernel

/-! ## Words at machine indices -/

/-- `fget` with a machine index. -/
@[inline] def rd (a : Array UInt32) (i : USize) : UInt32 :=
  if h : i < a.usize then a.uget i (lt_of_lt_toUSize h) else 0

/-- `fset` with a machine index. -/
@[inline] def wr (a : Array UInt32) (i : USize) (v : UInt32) : Array UInt32 :=
  if h : i < a.usize then a.uset i v (lt_of_lt_toUSize h) else a

/-- `fadd` with a machine index. -/
@[inline] def orW (a : Array UInt32) (i : USize) (m : UInt32) : Array UInt32 :=
  if h : i < a.usize then
    a.uset i (a.uget i (lt_of_lt_toUSize h) ||| m) (lt_of_lt_toUSize h)
  else a

/-- `rd` is `fget` on an addressable array. -/
theorem rd_eq {a : Array UInt32} (h : a.size ≤ lim) (i : USize) : rd a i = fget a i.toNat := by
  unfold rd fget
  have := lt_toUSize_iff (i := i) h
  by_cases c : i.toNat < a.size
  · have c' : i < a.usize := this.mpr c
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ i < a.usize := fun x => c (this.mp x)
    simp only [c, c', ↓reduceDIte]

/-- `wr` is `fset` on an addressable array. -/
theorem wr_eq {a : Array UInt32} (h : a.size ≤ lim) (i : USize) (v : UInt32) :
    wr a i v = fset a i.toNat v := by
  unfold wr fset
  have := lt_toUSize_iff (i := i) h
  by_cases c : i.toNat < a.size
  · have c' : i < a.usize := this.mpr c
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ i < a.usize := fun x => c (this.mp x)
    simp only [c, c', ↓reduceDIte]

/-- `orW` is `fadd` on an addressable array. -/
theorem orW_eq {a : Array UInt32} (h : a.size ≤ lim) (i : USize) (m : UInt32) :
    orW a i m = fadd a i.toNat m := by
  unfold orW fadd fset fget
  have := lt_toUSize_iff (i := i) h
  by_cases c : i.toNat < a.size
  · have c' : i < a.usize := this.mpr c
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ i < a.usize := fun x => c (this.mp x)
    simp only [c, c', ↓reduceDIte]

/-- `fset` keeps the size. -/
theorem fset_size (a : Array UInt32) (i : Nat) (v : UInt32) : (fset a i v).size = a.size := by
  unfold fset; split <;> simp

/-- `fadd` keeps the size. -/
theorem fadd_size (a : Array UInt32) (i : Nat) (v : UInt32) : (fadd a i v).size = a.size :=
  fset_size ..

/-- Writing back the word just read changes nothing. -/
theorem fset_fget (a : Array UInt32) (i : Nat) : fset a i (fget a i) = a := by
  unfold fset fget; split
  · exact Array.set_getElem_self ..
  · rfl

/-! ## Kernel state -/

/-- Tier-1 state on machine registers. -/
structure KS where
  /-- MQ registers and contexts. -/
  r : Regs
  /-- Flag words. -/
  fl : Array UInt32
  /-- Magnitudes. -/
  mags : Array UInt32

/-- The decoder state a kernel state stands for. -/
@[inline] def KS.st (data : ByteArray) (stop : Nat) (hs : stop ≤ data.size) (k : KS) : St :=
  ⟨k.r.dec data stop hs, k.fl, k.mags⟩

/-- Flag and magnitude arrays are addressable. -/
def KS.Sz (k : KS) : Prop := k.fl.size ≤ lim ∧ k.mags.size ≤ lim

/-- Rows a column start leaves to the row loop, the first index, and the state. -/
structure KSpan where
  /-- Number of rows to code. -/
  count : USize
  /-- Bordered index of the first such row. -/
  index : USize
  /-- State after the prefix. -/
  ks : KS

/-! ## The loop -/

private theorem pred_lt {a : USize} (h : ¬ a = 0) : (a - 1).toNat < a.toNat := by
  have h0 : a.toNat ≠ 0 := fun e => h (USize.toNat_inj.mp (by rw [e, lit0]))
  rw [usub (by rw [lit1]; omega), lit1]; omega

private theorem ne_zero {a : USize} (h : ¬ a = 0) : 1 ≤ a.toNat :=
  Nat.pos_of_ne_zero fun e => h (USize.toNat_inj.mp (by rw [e, lit0]))

/-- Small literals. -/
theorem lit4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_32 (by decide)
/-- Small literals. -/
theorem lit3 : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt_32 (by decide)
/-- Small literals. -/
theorem lit2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- Rows of the next stripe: `min 4 left`. -/
@[inline] def stripeRows (left : USize) : USize := if left < 4 then left else 4

/-- `stripeRows` is `min 4`. -/
theorem stripeRows_toNat (left : USize) : (stripeRows left).toNat = min 4 left.toNat := by
  unfold stripeRows
  split <;> rename_i h
  · have := USize.lt_iff_toNat_lt.mp h; rw [lit4] at this; omega
  · have : ¬ left.toNat < 4 := fun x => h (USize.lt_iff_toNat_lt.mpr (by rw [lit4]; exact x))
    rw [lit4]; omega

/-- A coding pass: `left` rows below the current stripe, whose first column starts at `base`;
the current stripe has `rows` rows, `cols` columns left from index `top`, and `pending` rows
of the current column left from index `i`. -/
@[specialize] def kLoop (start : KS → USize → USize → KSpan) (step : KS → USize → KS)
    (st w : USize) (left base rows cols top pending i : USize)
    (a c ct : UInt32) (pos : USize) (cx : ByteArray) (bit : Bool) (fl mags : Array UInt32) : KS :=
  if h0 : pending = 0 then
    if h1 : cols = 0 then
      if h2 : left = 0 then ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩
      else
        have : (left - stripeRows left).toNat < left.toNat := by
          have := ne_zero h2
          rw [usub (by rw [stripeRows_toNat]; omega), stripeRows_toNat]; omega
        kLoop start step st w (left - stripeRows left) (base + 4 * st) (stripeRows left) w base 0 0
          a c ct pos cx bit fl mags
    else
      have := pred_lt h1
      match start ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩ top rows with
      | ⟨n, j, ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩⟩ =>
        kLoop start step st w left base rows (cols - 1) (top + 1) n j a c ct pos cx bit fl mags
  else
    have := pred_lt h0
    match step ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩ i with
    | ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩ =>
      kLoop start step st w left base rows cols top (pending - 1) (i + st) a c ct pos cx bit fl mags
termination_by (left.toNat, cols.toNat, pending.toNat)

/-- `kLoop` on a packed state (statements only; the compiled passes call `kLoop`). -/
abbrev kRun (start : KS → USize → USize → KSpan) (step : KS → USize → KS)
    (st w left base rows cols top pending i : USize) (k : KS) : KS :=
  kLoop start step st w left base rows cols top pending i
    k.r.a k.r.c k.r.ct k.r.pos k.r.cx k.r.bit k.fl k.mags

/-- A row step at index `i` stays clear of the first and last bordered rows. -/
def Inner (L st i : Nat) : Prop := st + 1 ≤ i ∧ i + st + 1 ≤ L

/-- `n` pending rows from index `i` (stride `st`) are `Inner`. -/
def Rows (L st n i : Nat) : Prop := n = 0 ∨ (st + 1 ≤ i ∧ i + n * st + 1 ≤ L)

private theorem scanCols_succ (col : St → Nat → Nat → St) (rows k : Nat) (s : St) (i : Nat) :
    scanCols col rows (k + 1) s i = scanCols col rows k (col s i rows) (i + 1) := rfl

/-- **Simulation of a pass.** If the kernel's row step and column start agree with `stepR` and
the reference column `colR` on every state satisfying `Good`, then `kLoop` finishes the current
column, the current stripe and the remaining stripes exactly as the reference scan does. -/
theorem kLoop_eq (start : KS → USize → USize → KSpan) (step : KS → USize → KS)
    (stepR : St → Nat → St) (colR : St → Nat → Nat → St) (abs : KS → St) (Good : KS → Prop)
    (g : Geo) (st w : USize) (L : Nat) (hL : L ≤ lim) (hst : st.toNat = g.st)
    (hw : w.toNat = g.w)
    (hstep : ∀ k i, Good k → Inner L g.st i.toNat →
      abs (step k i) = stepR (abs k) i.toNat ∧ Good (step k i))
    (hstart : ∀ k i rows, Good k → rows.toNat ≤ 4 → g.st + 1 ≤ i.toNat → i.toNat + 4 * g.st + 1 ≤ L →
      colRows stepR g.st (start k i rows).count.toNat (abs (start k i rows).ks)
          (start k i rows).index.toNat = colR (abs k) i.toNat rows.toNat ∧
        Good (start k i rows).ks ∧
        Rows L g.st (start k i rows).count.toNat (start k i rows).index.toNat) :
    ∀ (left base rows cols top pending i : USize) (k : KS) (y : Nat), Good k →
      rows.toNat ≤ 4 → left.toNat = g.h - y →
      (left.toNat = 0 ∨ (base.toNat = (y + 1) * g.st + 1 ∧
        base.toNat + (left.toNat + 8) * g.st + g.w ≤ L)) →
      (cols.toNat = 0 ∨ (g.st + 1 ≤ top.toNat ∧ top.toNat + cols.toNat + 4 * g.st ≤ L)) →
      Rows L g.st pending.toNat i.toNat →
      abs (kRun start step st w left base rows cols top pending i k) =
          scanStripes colR g ((left.toNat + 3) / 4)
            (scanCols colR rows.toNat cols.toNat
              (colRows stepR g.st pending.toNat (abs k) i.toNat) top.toNat) y ∧
        Good (kRun start step st w left base rows cols top pending i k) := by
  intro left base rows cols top pending i k y hk hr hleft hbase hcols hpend
  rw [kRun, kLoop]
  by_cases h0 : pending = 0
  · subst h0
    simp only [↓reduceDIte, lit0]
    have z : colRows stepR g.st 0 (abs k) i.toNat = abs k := rfl
    rw [z]
    by_cases h1 : cols = 0
    · subst h1
      simp only [↓reduceDIte, lit0, scanCols]
      by_cases h2 : left = 0
      · subst h2
        simp only [↓reduceDIte, lit0]
        exact ⟨rfl, hk⟩
      · have hl := ne_zero h2
        have hsr := stripeRows_toNat left
        have hsub : (left - stripeRows left).toNat = left.toNat - min 4 left.toNat := by
          rw [usub (by rw [hsr]; omega), hsr]
        obtain ⟨hb, hb'⟩ := hbase.resolve_left (by omega)
        have hm : (left.toNat + 8) * g.st = left.toNat * g.st + 8 * g.st := Nat.add_mul ..
        have hm1 : 1 * g.st ≤ left.toNat * g.st := Nat.mul_le_mul_right _ hl
        have h4 : (4 * st).toNat = 4 * g.st := by
          rw [USize.toNat_mul, lit4, hst]
          exact Nat.mod_eq_of_lt (Bytes.addressable (Nat.le_trans (by omega) hL))
        have hbs : (base + 4 * st).toNat = base.toNat + 4 * g.st := by
          rw [uadd (by rw [h4]; omega), h4]
        simp only [h2, ↓reduceDIte]
        have ih := kLoop_eq start step stepR colR abs Good g st w L hL hst hw hstep hstart
          (left - stripeRows left) (base + 4 * st) (stripeRows left) w base 0 0 k (y + 4) hk
          (by omega) (by omega) (by
            by_cases hz : left.toNat ≤ 4
            · left; omega
            · right
              have e : left.toNat = (left - stripeRows left).toNat + 4 := by omega
              refine ⟨by rw [hbs, hb]; simp only [Nat.add_mul]; omega, ?_⟩
              rw [hbs, Nat.add_mul]
              have : left.toNat * g.st = (left - stripeRows left).toNat * g.st + 4 * g.st := by
                rw [e, Nat.add_mul]
              omega)
          (by right; rw [hw]; refine ⟨?_, by omega⟩
              rw [hb, Nat.add_mul]; omega)
          (Or.inl lit0)
        rw [show (left.toNat + 3) / 4 = ((left - stripeRows left).toNat + 3) / 4 + 1 by omega,
          scanStripes]
        rw [hsr, hw, hb, lit0, hleft] at ih
        exact ih
    · have hc := ne_zero h1
      obtain ⟨ht, ht'⟩ := hcols.resolve_left (by omega)
      have hS := hstart k top rows hk hr ht (by omega)
      have hsub : (cols - 1).toNat = cols.toNat - 1 := by rw [usub (by rw [lit1]; omega), lit1]
      have htop : (top + 1).toNat = top.toNat + 1 := by rw [uadd (by rw [lit1]; omega), lit1]
      simp only [h1, ↓reduceDIte]
      have ih := kLoop_eq start step stepR colR abs Good g st w L hL hst hw hstep hstart
        left base rows (cols - 1) (top + 1) (start k top rows).count (start k top rows).index
        (start k top rows).ks y hS.2.1 hr hleft hbase (by rw [htop, hsub]; omega) hS.2.2
      rw [hS.1, htop, hsub] at ih
      rw [show cols.toNat = cols.toNat - 1 + 1 by omega, scanCols_succ]
      exact ih
  · have hp := ne_zero h0
    obtain ⟨hi, hi'⟩ := hpend.resolve_left (by omega)
    have hsub : (pending - 1).toNat = pending.toNat - 1 := by rw [usub (by rw [lit1]; omega), lit1]
    obtain ⟨n, hn⟩ : ∃ n, pending.toNat = n + 1 := ⟨pending.toNat - 1, by omega⟩
    rw [hn, Nat.succ_mul] at hi'
    have his : (i + st).toNat = i.toNat + g.st := by rw [uadd (by rw [hst]; omega), hst]
    have hS := hstep k i hk ⟨hi, by omega⟩
    simp only [h0, ↓reduceDIte]
    have ih := kLoop_eq start step stepR colR abs Good g st w L hL hst hw hstep hstart
      left base rows cols top (pending - 1) (i + st) (step k i) y hS.2 hr hleft hbase hcols (by
        rw [hsub, hn, his]
        by_cases hz : n = 0
        · left; omega
        · right; exact ⟨by omega, by rw [show n + 1 - 1 = n by omega]; omega⟩)
    rw [hS.1, his, hsub, hn] at ih
    rw [hn]
    exact ih
termination_by left _ _ cols _ pending => (left.toNat, cols.toNat, pending.toNat)
decreasing_by
  · have := ne_zero h2
    apply Prod.Lex.left
    rw [usub (by rw [stripeRows_toNat]; omega), stripeRows_toNat]; omega
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (pred_lt h1))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (pred_lt h0))

/-! ## Coding primitives -/

/-- Zero-coding context of a flag word (`zcCtx`). -/
@[inline] def zcU (t : ByteArray) (h : t.size = 256) (f : UInt32) : USize :=
  (t.uget f.toUInt8.toUSize (by rw [h]; exact byte_lt _)).toUSize

/-- Sign-coding entry of a flag word (`scEntry`). -/
@[inline] def scU (f : UInt32) : UInt8 :=
  scLut.uget (scIndex f).toUSize (by rw [scLut_size]; exact byte_lt _)

/-- `zcU` is `zcCtx`. -/
theorem zcU_eq (t : ByteArray) (h : t.size = 256) (f : UInt32) : (zcU t h f).toNat = zcCtx t h f := by
  unfold zcU zcCtx; rw [UInt8.toNat_toUSize]; rfl

/-- `scU` is `scEntry`. -/
theorem scU_eq (f : UInt32) : scU f = scEntry f := rfl

/-- Set the own bits of `i` and publish its significance and sign to the eight neighbours (the
flag updates of `becomeSig`). -/
@[noinline] def publish (fl : Array UInt32) (i st : USize) (neg vis : Bool) : Array UInt32 :=
  let f := rd fl i
  let fl := wr fl i ((f &&& ~~~VIS) ||| SIG ||| (if neg then NEG else 0) ||| (if vis then VIS else 0))
  let fl := orW fl (i - st - 1) SIG_SE
  let fl := orW fl (i - st) (if neg then SIG_S ||| NEG_S else SIG_S)
  let fl := orW fl (i - st + 1) SIG_SW
  let fl := orW fl (i - 1) (if neg then SIG_E ||| NEG_E else SIG_E)
  let fl := orW fl (i + 1) (if neg then SIG_W ||| NEG_W else SIG_W)
  let fl := orW fl (i + st - 1) SIG_NE
  let fl := orW fl (i + st) (if neg then SIG_N ||| NEG_N else SIG_N)
  orW fl (i + st + 1) SIG_NW

/-- The flag updates of `becomeSig` with sign `neg`. -/
def publishRef (fl : Array UInt32) (i st : Nat) (neg vis : Bool) : Array UInt32 :=
  let f := fget fl i
  let fl := fset fl i ((f &&& ~~~VIS) ||| SIG ||| (if neg then NEG else 0) ||| (if vis then VIS else 0))
  let fl := fadd fl (i - st - 1) SIG_SE
  let fl := fadd fl (i - st) (if neg then SIG_S ||| NEG_S else SIG_S)
  let fl := fadd fl (i - st + 1) SIG_SW
  let fl := fadd fl (i - 1) (if neg then SIG_E ||| NEG_E else SIG_E)
  let fl := fadd fl (i + 1) (if neg then SIG_W ||| NEG_W else SIG_W)
  let fl := fadd fl (i + st - 1) SIG_NE
  let fl := fadd fl (i + st) (if neg then SIG_N ||| NEG_N else SIG_N)
  fadd fl (i + st + 1) SIG_NW

/-- `publish` is `publishRef` at an inner index, and keeps the size. -/
theorem publish_eq {fl : Array UInt32} (h : fl.size ≤ lim) {i st : USize} {L : Nat} (hL : L ≤ lim)
    (hi : Inner L st.toNat i.toNat) (neg vis : Bool) :
    publish fl i st neg vis = publishRef fl i.toNat st.toNat neg vis ∧
      (publish fl i st neg vis).size = fl.size := by
  obtain ⟨h1, h2⟩ := hi
  have e1 : (i - st).toNat = i.toNat - st.toNat := usub (by omega)
  have e2 : (i - st - 1).toNat = i.toNat - st.toNat - 1 := by
    rw [usub (by rw [e1, lit1]; omega), e1, lit1]
  have e3 : (i - st + 1).toNat = i.toNat - st.toNat + 1 := by
    rw [uadd (by rw [e1, lit1]; omega), e1, lit1]
  have e4 : (i - 1).toNat = i.toNat - 1 := by rw [usub (by rw [lit1]; omega), lit1]
  have e5 : (i + 1).toNat = i.toNat + 1 := by rw [uadd (by rw [lit1]; omega), lit1]
  have e6 : (i + st).toNat = i.toNat + st.toNat := uadd (by omega)
  have e7 : (i + st - 1).toNat = i.toNat + st.toNat - 1 := by
    rw [usub (by rw [e6, lit1]; omega), e6, lit1]
  have e8 : (i + st + 1).toNat = i.toNat + st.toNat + 1 := by
    rw [uadd (by rw [e6, lit1]; omega), e6, lit1]
  have e : publish fl i st neg vis = publishRef fl i.toNat st.toNat neg vis := by
    unfold publish publishRef
    simp only [rd_eq h, wr_eq h, e1, e2, e3, e4, e5, e6, e7, e8, orW_eq, fadd_size, fset_size, h]
  refine ⟨e, ?_⟩
  rw [e]; simp only [publishRef, fadd_size, fset_size]

/-- Everything a pass keeps invariant. -/
def Good (k : KS) : Prop := k.r.Ok ∧ k.Sz

/-- Segment facts shared by all steps. -/
structure Seg (data : ByteArray) (stop : USize) (sn : Nat) : Prop where
  /-- The machine segment end lies in the buffer. -/
  hs : stop.toNat ≤ data.size
  /-- So does the `Nat` one. -/
  hsn : sn ≤ data.size
  /-- They are equal. -/
  e : stop.toNat = sn
  /-- The segment is addressable. -/
  hd : sn ≤ posLim

/-- One decision on a kernel state (`MQ.Dec.decode`; the decision is in `r.bit`). -/
@[inline] def decK (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (k : KS)
    (i : USize) : KS :=
  let ⟨r, fl, mags⟩ := k
  let ⟨a, c, ct, pos, cx, b⟩ := stepU data stop hs r i
  ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩

/-- `decK` on a kernel state is `MQ.Dec.step` on its decoder. -/
theorem decK_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn) (r : Regs)
    (fl mags : Array UInt32) (hk : Good ⟨r, fl, mags⟩) (i : USize) :
    ∃ r' : Regs, decK data stop S.hs ⟨r, fl, mags⟩ i = ⟨r', fl, mags⟩ ∧ Good ⟨r', fl, mags⟩ ∧
      (r.dec data sn S.hsn).step i.toNat = r'.dec data sn S.hsn := by
  have D := stepU_eq data stop S.hs sn S.hsn S.e S.hd r hk.1 i
  exact ⟨_, rfl, ⟨D.2, hk.2⟩, D.1.symm⟩

/-- `becomeSig` on a kernel state. -/
@[inline] def sigK (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (vis : Bool) (k : KS) (i : USize) : KS :=
  let e := scU (rd k.fl i)
  let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := decK data stop hs k (e >>> 1).toUSize
  ⟨⟨a, c, ct, pos, cx, b⟩, publish fl i st (b != (e &&& 1 != 0)) vis, wr mags i (rd mags i + one)⟩

/-- `sigK` is `becomeSig`, and keeps `Good`. -/
theorem sigK_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn) (g : Geo)
    {st : USize} (hst : st.toNat = g.st) {L : Nat} (hL : L ≤ lim) (one : UInt32) (vis : Bool)
    (k : KS) (hk : Good k) (i : USize) (hi : Inner L g.st i.toNat) :
    (sigK data stop S.hs st one vis k i).st data sn S.hsn =
        becomeSig g one vis (k.st data sn S.hsn) i.toNat ∧
      Good (sigK data stop S.hs st one vis k i) := by
  obtain ⟨r, fl, mags⟩ := k
  obtain ⟨hr, hf, hm⟩ := hk
  simp only at hr hf hm
  have D := stepU_eq data stop S.hs sn S.hsn S.e S.hd r hr (scEntry (fget fl i.toNat) >>> 1).toUSize
  rw [UInt8.toNat_toUSize] at D
  have hp := fun n => publish_eq hf hL (hst ▸ hi) (st := st) n vis
  simp only [sigK, decK, rd_eq hf, rd_eq hm, wr_eq hm, scU_eq, KS.st, becomeSig, MQ.Dec.decode, ← D.1]
  refine ⟨?_, D.2, ?_, ?_⟩
  · rw [(hp _).1, hst]; rfl
  · simp only [(hp _).2]; exact hf
  · simp only [fset_size]; exact hm

/-! ## Significance propagation -/

/-- `spStep` on a kernel state. One comparison tests "insignificant with a significant
neighbour": `SIG` is above the eight neighbour bits. -/
@[inline] def spK (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (g : Geo)
    (st : USize) (one : UInt32) (k : KS) (i : USize) : KS :=
  let f := rd k.fl i
  if (f &&& 0x10FF) - 1 < 0xFF then
    let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := decK data stop hs k (zcU g.zc g.hzc f)
    if b then sigK data stop hs st one true ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ i
    else ⟨⟨a, c, ct, pos, cx, b⟩, wr fl i (f ||| VIS), mags⟩
  else k

/-- A mask of two disjoint parts tests each part. -/
private theorem and_or (f a b : UInt32) : f &&& (a ||| b) = (f &&& a) ||| (f &&& b) := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases f.toBitVec.getLsbD j <;> simp

private theorem or_zero' (a : UInt32) : a ||| 0 = a := UInt32.or_zero
private theorem zero_or' (a : UInt32) : 0 ||| a = a := UInt32.zero_or

/-- A single-bit mask leaves `0` or the mask. -/
private theorem and_bit (f : UInt32) (k : Nat) (m : UInt32) (hm : m.toNat = 2 ^ k) :
    f &&& m = 0 ∨ f &&& m = m := by
  by_cases h : f.toNat / 2 ^ k % 2 = 1
  · right
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, hm]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases e : k = j
    · subst e; rw [Nat.testBit_eq_decide_div_mod_eq]; simp [h]
    · simp [e]
  · left
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, hm]
    exact Classical.byContradiction fun c => h ((and_pow_ne f.toNat k).mp c)

/-- The single comparison of `spK` is the two tests of `spStep`. -/
theorem sp_test (f : UInt32) :
    ((f &&& 0x10FF) - 1 < 0xFF) ↔ (f &&& SIG == 0 && f &&& SIG_NBRS != 0) = true := by
  have e : f &&& 0x10FF = (f &&& SIG) ||| (f &&& SIG_NBRS) := and_or f SIG SIG_NBRS
  have hn : (f &&& SIG_NBRS).toNat = f.toNat % 256 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [e, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, UInt32.lt_iff_toNat_lt, ne_eq]
  rcases and_bit f 12 SIG rfl with h | h
  · rw [h, zero_or']
    simp only [true_and]
    have hlt := (f &&& SIG_NBRS).toNat_lt
    have o1 : (1 : UInt32).toNat = 1 := rfl
    have o2 : (0xFF : UInt32).toNat = 255 := rfl
    have o0 : (0 : UInt32).toNat = 0 := rfl
    rw [← UInt32.toNat_inj, o0, o2]
    generalize f &&& SIG_NBRS = x at *
    by_cases z : x.toNat = 0
    · have : x = 0 := UInt32.toNat_inj.mp z
      subst this
      exact ⟨fun h => absurd h (by decide), fun h => absurd z h⟩
    · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
      omega
  · rw [h]
    have : 4096 ≤ (SIG ||| (f &&& SIG_NBRS)).toNat := by
      rw [UInt32.toNat_or]; exact Nat.left_le_or
    have hz : ¬ SIG = 0 := by decide
    simp only [hz, false_and, iff_false]
    have o1 : (1 : UInt32).toNat = 1 := rfl
    have o2 : (0xFF : UInt32).toNat = 255 := rfl
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
    omega

/-- `spK` is `spStep`, and keeps `Good`. -/
theorem spK_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn) (g : Geo)
    {st : USize} (hst : st.toNat = g.st) {L : Nat} (hL : L ≤ lim) (one : UInt32)
    (k : KS) (i : USize) (hk : Good k) (hi : Inner L g.st i.toNat) :
    (spK data stop S.hs g st one k i).st data sn S.hsn =
        spStep g one (k.st data sn S.hsn) i.toNat ∧ Good (spK data stop S.hs g st one k i) := by
  obtain ⟨r, fl, mags⟩ := k
  obtain ⟨hr, hf, hm⟩ := hk
  simp only at hr hf hm
  obtain ⟨r', e, D, d⟩ := decK_eq S r fl mags ⟨hr, hf, hm⟩ (zcU g.zc g.hzc (fget fl i.toNat))
  rw [zcU_eq] at d
  unfold spK spStep
  simp only [rd_eq hf, KS.st]
  by_cases c : (fget fl i.toNat &&& SIG == 0 && fget fl i.toNat &&& SIG_NBRS != 0) = true
  · have c' := (sp_test _).mpr c
    simp only [c, c', ↓reduceIte, zeroCode, MQ.Dec.decode]
    simp only [e, d]
    obtain ⟨a, c, ct, pos, cx, b⟩ := r'
    cases b
    · simp only [Regs.dec, Bool.false_eq_true, ↓reduceIte, wr_eq hf]
      refine ⟨trivial, D.1, ?_, hm⟩
      simp only [fset_size]; exact hf
    · simp only [Regs.dec, ↓reduceIte]
      exact sigK_eq S g hst hL one true ⟨⟨a, c, ct, pos, cx, true⟩, fl, mags⟩ D i hi
  · have c' : ¬ (fget fl i.toNat &&& 0x10FF) - 1 < 0xFF := fun x => c ((sp_test _).mp x)
    simp only [c, c', Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hr, hf, hm⟩

/-! ## Magnitude refinement -/

/-- `mrStep` on a kernel state. The magnitude is written back whatever the decision, so the
(near-equiprobable) refinement bit is not branched on. -/
@[inline] def mrK (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (one : UInt32)
    (k : KS) (i : USize) : KS :=
  let f := rd k.fl i
  if f &&& (SIG ||| VIS) == SIG then
    let j : USize := if f &&& REF != 0 then 16 else if f &&& SIG_NBRS != 0 then 15 else 14
    let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := decK data stop hs k j
    ⟨⟨a, c, ct, pos, cx, b⟩, wr fl i (f ||| REF), wr mags i (rd mags i + (if b then one else 0))⟩
  else k

/-- The single comparison of `mrK` is the two tests of `mrStep`. -/
theorem mr_test (f : UInt32) :
    (f &&& (SIG ||| VIS) == SIG) = (f &&& SIG != 0 && f &&& VIS == 0) := by
  rw [and_or f SIG VIS]
  rcases and_bit f 12 SIG rfl with h | h <;> rcases and_bit f 14 VIS rfl with h' | h' <;>
    rw [h, h'] <;> decide

private theorem mr_ctx (f : UInt32) :
    (if f &&& REF != 0 then (16 : USize) else if f &&& SIG_NBRS != 0 then 15 else 14).toNat =
      mrCtxOf f := by
  unfold mrCtxOf
  split
  · exact USize.toNat_ofNat_of_lt_32 (by decide)
  · split <;> exact USize.toNat_ofNat_of_lt_32 (by decide)

/-- `mrK` is `mrStep`, and keeps `Good`. -/
theorem mrK_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn)
    (one : UInt32) (k : KS) (i : USize) (hk : Good k) :
    (mrK data stop S.hs one k i).st data sn S.hsn = mrStep one (k.st data sn S.hsn) i.toNat ∧
      Good (mrK data stop S.hs one k i) := by
  obtain ⟨r, fl, mags⟩ := k
  obtain ⟨hr, hf, hm⟩ := hk
  simp only at hr hf hm
  obtain ⟨r', e, D, d⟩ := decK_eq S r fl mags ⟨hr, hf, hm⟩
    (if fget fl i.toNat &&& REF != 0 then 16 else if fget fl i.toNat &&& SIG_NBRS != 0 then 15 else 14)
  rw [mr_ctx] at d
  unfold mrK mrStep
  simp only [rd_eq hf, KS.st, mr_test]
  by_cases c : (fget fl i.toNat &&& SIG != 0 && fget fl i.toNat &&& VIS == 0) = true
  · simp only [c, ↓reduceIte, MQ.Dec.decode]
    simp only [e, d]
    obtain ⟨a, c, ct, pos, cx, b⟩ := r'
    simp only [Regs.dec, wr_eq hf, wr_eq hm, rd_eq hm]
    have hg : Good ⟨⟨a, c, ct, pos, cx, b⟩, fset fl i.toNat (fget fl i.toNat ||| REF),
        fset mags i.toNat (fget mags i.toNat + (if b then one else 0))⟩ :=
      ⟨D.1, by simp only [fset_size]; exact hf, by simp only [fset_size]; exact hm⟩
    refine ⟨?_, hg⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, UInt32.add_zero, fset_fget]
    · simp only [↓reduceIte]
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hr, hf, hm⟩

/-! ## Cleanup -/

/-- `cuStepV` on a kernel state. -/
@[inline] def cuK (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (g : Geo)
    (st : USize) (one : UInt32) (k : KS) (i : USize) : KS :=
  let f := rd k.fl i
  if f &&& (SIG ||| VIS) == 0 then
    let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := decK data stop hs k (zcU g.zc g.hzc f)
    if b then sigK data stop hs st one false ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ i
    else ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩
  else if f &&& VIS == 0 then k
  else
    let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := k
    ⟨⟨a, c, ct, pos, cx, b⟩, wr fl i (f &&& ~~~VIS), mags⟩

/-- `cuK` is `cuStepV`, and keeps `Good`. -/
theorem cuK_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn) (g : Geo)
    {st : USize} (hst : st.toNat = g.st) {L : Nat} (hL : L ≤ lim) (one : UInt32)
    (k : KS) (i : USize) (hk : Good k) (hi : Inner L g.st i.toNat) :
    (cuK data stop S.hs g st one k i).st data sn S.hsn =
        cuStepV g one (k.st data sn S.hsn) i.toNat ∧ Good (cuK data stop S.hs g st one k i) := by
  obtain ⟨r, fl, mags⟩ := k
  obtain ⟨hr, hf, hm⟩ := hk
  simp only at hr hf hm
  obtain ⟨r', e, D, d⟩ := decK_eq S r fl mags ⟨hr, hf, hm⟩ (zcU g.zc g.hzc (fget fl i.toNat))
  rw [zcU_eq] at d
  unfold cuK cuStepV
  simp only [rd_eq hf, KS.st]
  by_cases c : (fget fl i.toNat &&& (SIG ||| VIS) == 0) = true
  · simp only [c, ↓reduceIte, zeroCode, MQ.Dec.decode]
    simp only [e, d]
    obtain ⟨a, c, ct, pos, cx, b⟩ := r'
    cases b
    · simp only [Regs.dec, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, D⟩
    · simp only [Regs.dec, ↓reduceIte]
      exact sigK_eq S g hst hL one false ⟨⟨a, c, ct, pos, cx, true⟩, fl, mags⟩ D i hi
  · simp only [c, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (fget fl i.toNat &&& VIS == 0) = true
    · simp only [c2, ↓reduceIte]
      exact ⟨trivial, hr, hf, hm⟩
    · simp only [c2, Bool.false_eq_true, ↓reduceIte, wr_eq hf]
      refine ⟨trivial, hr, ?_, hm⟩
      simp only [fset_size]; exact hf

/-- The run-length test of `rlCond` on machine indices. -/
@[inline] def rlU (fl : Array UInt32) (st i rows : USize) : Bool :=
  rows == 4 && rd fl i &&& (SIG ||| VIS ||| SIG_NBRS) == 0 &&
    rd fl (i + st) &&& (SIG ||| VIS ||| SIG_NBRS) == 0 &&
    rd fl (i + st + st) &&& (SIG ||| VIS ||| SIG_NBRS) == 0 &&
    rd fl (i + st + st + st) &&& (SIG ||| VIS ||| SIG_NBRS) == 0

/-- `cleanupPrefix` on a kernel state. -/
@[inline] def cuStart (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (st : USize)
    (one : UInt32) (k : KS) (i rows : USize) : KSpan :=
  if rlU k.fl st i rows then
    let ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ := decK data stop hs k 17
    if b then
      let ⟨⟨a, c, ct, pos, cx, b1⟩, fl, mags⟩ := decK data stop hs ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩ 18
      let ⟨⟨a, c, ct, pos, cx, b0⟩, fl, mags⟩ := decK data stop hs ⟨⟨a, c, ct, pos, cx, b1⟩, fl, mags⟩ 18
      let j := if b1 then (if b0 then i + st + st + st else i + st + st) else (if b0 then i + st else i)
      let n : USize := if b1 then (if b0 then 0 else 1) else (if b0 then 2 else 3)
      ⟨n, j + st, sigK data stop hs st one false ⟨⟨a, c, ct, pos, cx, b0⟩, fl, mags⟩ j⟩
    else ⟨0, i, ⟨⟨a, c, ct, pos, cx, b⟩, fl, mags⟩⟩
  else ⟨rows, i, k⟩

private theorem lit17 : (17 : USize).toNat = 17 := USize.toNat_ofNat_of_lt_32 (by decide)
private theorem lit18 : (18 : USize).toNat = 18 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- `cuStart` followed by the row loop is the reference cleanup column `cuColV`. -/
theorem cuStart_eq {data : ByteArray} {stop : USize} {sn : Nat} (S : Seg data stop sn) (g : Geo)
    {st : USize} (hst : st.toNat = g.st) {L : Nat} (hL : L ≤ lim) (one : UInt32)
    (k : KS) (i rows : USize) (hk : Good k) (hr4 : rows.toNat ≤ 4) (hi : g.st + 1 ≤ i.toNat)
    (hi' : i.toNat + 4 * g.st + 1 ≤ L) :
    let r := cuStart data stop S.hs st one k i rows
    colRows (cuStepV g one) g.st r.count.toNat (r.ks.st data sn S.hsn) r.index.toNat =
        cuColV g one (k.st data sn S.hsn) i.toNat rows.toNat ∧
      Good r.ks ∧ Rows L g.st r.count.toNat r.index.toNat := by
  obtain ⟨r, fl, mags⟩ := k
  have hf : fl.size ≤ lim := hk.2.1
  have i1 : (i + st).toNat = i.toNat + g.st := by rw [uadd (by omega), hst]
  have i2 : (i + st + st).toNat = i.toNat + 2 * g.st := by rw [uadd (by omega), i1, hst]; omega
  have i3 : (i + st + st + st).toNat = i.toNat + 3 * g.st := by rw [uadd (by omega), i2, hst]; omega
  have i4 : (i + st + st + st + st).toNat = i.toNat + 4 * g.st := by
    rw [uadd (by omega), i3, hst]; omega
  have r4 : (rows == 4) = (rows.toNat == 4) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← USize.toNat_inj, lit4]
  have hrl : rlU fl st i rows = rlCond g (KS.st data sn S.hsn ⟨r, fl, mags⟩) i.toNat rows.toNat := by
    simp only [rlU, rlCond, colClear, KS.st, rd_eq hf, i1, i2, i3, r4, Bool.and_assoc]
  intro R
  have hR : R = cuStart data stop S.hs st one ⟨r, fl, mags⟩ i rows := rfl
  clear_value R
  unfold cuStart at hR
  simp only [hrl] at hR
  unfold cuColV cleanupPrefix
  by_cases c : rlCond g (KS.st data sn S.hsn ⟨r, fl, mags⟩) i.toNat rows.toNat = true
  · simp only [c, ↓reduceIte] at hR ⊢
    obtain ⟨r1, e1, g1, d1⟩ := decK_eq S r fl mags hk 17
    rw [lit17] at d1
    simp only [e1] at hR
    simp only [KS.st, MQ.Dec.decode, d1]
    obtain ⟨a, c, ct, pos, cx, b⟩ := r1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hR
      subst hR
      simp only [Regs.dec, Bool.not_false, ↓reduceIte, lit0]
      exact ⟨trivial, g1, Or.inl rfl⟩
    · simp only [↓reduceIte] at hR
      obtain ⟨r2, e2, g2, d2⟩ := decK_eq S _ fl mags g1 18
      rw [lit18] at d2
      simp only [e2] at hR
      obtain ⟨a2, c2, ct2, pos2, cx2, b1⟩ := r2
      simp only at hR
      obtain ⟨r3, e3, g3, d3⟩ := decK_eq S _ fl mags g2 18
      rw [lit18] at d3
      simp only [e3] at hR
      obtain ⟨a3, c3, ct3, pos3, cx3, b0⟩ := r3
      simp only at hR
      simp only [d2, d3]
      simp only [Regs.dec, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have fin : ∀ (j n : USize) (q : Nat), q ≤ 3 → n.toNat = 3 - q → j.toNat = i.toNat + q * g.st →
          (j + st).toNat = i.toNat + (q + 1) * g.st →
          R = ⟨n, j + st, sigK data stop S.hs st one false ⟨⟨a3, c3, ct3, pos3, cx3, b0⟩, fl, mags⟩ j⟩ →
          colRows (cuStepV g one) g.st R.count.toNat (R.ks.st data sn S.hsn) R.index.toNat =
              colRows (cuStepV g one) g.st (3 - q)
                (becomeSig g one false (KS.st data sn S.hsn ⟨⟨a3, c3, ct3, pos3, cx3, b0⟩, fl, mags⟩)
                  (i.toNat + q * g.st)) (i.toNat + (q + 1) * g.st) ∧
            Good R.ks ∧ Rows L g.st R.count.toNat R.index.toNat := by
        intro j n q hq hn hj hjs e
        have hq3 : q * g.st ≤ 3 * g.st := Nat.mul_le_mul_right _ hq
        have T := sigK_eq S g hst hL one false _ g3 j ⟨by omega, by omega⟩
        rw [e]
        simp only [T.1, hn, hj, hjs]
        refine ⟨trivial, T.2, ?_⟩
        by_cases z : 3 - q = 0
        · exact Or.inl z
        · right
          refine ⟨by omega, ?_⟩
          have : (q + 1) * g.st + (3 - q) * g.st = 4 * g.st := by
            rw [← Nat.add_mul, show q + 1 + (3 - q) = 4 by omega]
          omega
      cases b1 <;> cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hR ⊢
      · exact fin _ _ 0 (by omega) lit3 (by omega) (by rw [i1]; omega) hR
      · exact fin _ _ 1 (by omega) lit2 (by rw [i1]; omega) (by rw [i2]) hR
      · exact fin _ _ 2 (by omega) lit1 (by rw [i2]) (by rw [i3]) hR
      · exact fin _ _ 3 (by omega) lit0 (by rw [i3]) (by rw [i4]) hR
  · simp only [c, Bool.false_eq_true, ↓reduceIte] at hR ⊢
    subst hR
    refine ⟨rfl, hk, ?_⟩
    have := Nat.mul_le_mul_right g.st hr4
    exact Or.inr ⟨hi, by simp only; omega⟩

/-! ## Whole passes -/

/-- When a pass may use machine indices: addressable buffers, and a block whose bordered
indices (with a margin for the loop's look-ahead) are addressable. -/
def Fits (g : Geo) (s : St) : Prop :=
  s.mq.pos ≤ posLim ∧ s.mq.stop ≤ posLim ∧ s.flags.size ≤ lim ∧ s.mags.size ≤ lim ∧
  g.h ≤ lim ∧ (g.h + 9) * g.st + g.w + 1 ≤ lim

instance (g : Geo) (s : St) : Decidable (Fits g s) := by unfold Fits; infer_instance

/-- When an MQ pass may use machine registers: `Fits` and the register ranges `INITDEC`
establishes (`Regs.Ok`). -/
def MqFits (g : Geo) (s : St) : Prop :=
  Fits g s ∧ 32768 ≤ s.mq.a.toNat ∧ s.mq.a.toNat < 65536 ∧ s.mq.ct.toNat ≤ 8 ∧ s.mq.cx.size ≤ lim

instance (g : Geo) (s : St) : Decidable (MqFits g s) := by unfold MqFits; infer_instance

/-- The kernel state of a decoder state. -/
def KS.of (s : St) : KS :=
  ⟨⟨s.mq.a, s.mq.c, s.mq.ct, s.mq.pos.toUSize, s.mq.cx, s.mq.bit⟩, s.flags, s.mags⟩

private theorem Fits.seg {g : Geo} {data : ByteArray} {stop pos : Nat} {hs : stop ≤ data.size}
    {c a ct : UInt32} {cx : ByteArray} {bit : Bool} {fl mags : Array UInt32}
    (h : Fits g ⟨⟨data, stop, hs, pos, c, a, ct, cx, bit⟩, fl, mags⟩) :
    Seg data stop.toUSize stop := by
  have h6 : stop ≤ posLim := h.2.1
  have e : stop.toUSize.toNat = stop := utoNat (Nat.le_trans h6 (by decide))
  exact ⟨by rw [e]; exact hs, hs, e, h6⟩

/-- Run a kernel over the whole block. -/
@[inline] def passK
    (start : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → USize → KSpan)
    (step : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → KS)
    (g : Geo) (s : St) (h : Fits g s) : St :=
  match s, h with
  | ⟨⟨data, stop, hs, pos, c, a, ct, cx, bit⟩, fl, mags⟩, h =>
    match kLoop (start data stop.toUSize h.seg.hs) (step data stop.toUSize h.seg.hs)
        g.st.toUSize g.w.toUSize g.h.toUSize (g.st.toUSize + 1) 0 0 0 0 0
        a c ct pos.toUSize cx bit fl mags with
    | ⟨⟨a, c, ct, pos, cx, bit⟩, fl, mags⟩ =>
      ⟨⟨data, stop, hs, pos.toNat, c, a, ct, cx, bit⟩, fl, mags⟩

/-- A kernel whose steps agree with the reference column computes the reference scan. -/
theorem passK_eq
    (start : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → USize → KSpan)
    (step : (data : ByteArray) → (stop : USize) → stop.toNat ≤ data.size → KS → USize → KS)
    (g : Geo) (stepR : St → Nat → St) (colR : St → Nat → Nat → St) (Good : Nat → KS → Prop)
    (hstep : ∀ {data stop sn} (S : Seg data stop sn) k i, Good sn k → Inner lim g.st i.toNat →
      (step data stop S.hs k i).st data sn S.hsn = stepR (k.st data sn S.hsn) i.toNat ∧
        Good sn (step data stop S.hs k i))
    (hstart : ∀ {data stop sn} (S : Seg data stop sn) k i rows, Good sn k → rows.toNat ≤ 4 →
      g.st + 1 ≤ i.toNat → i.toNat + 4 * g.st + 1 ≤ lim →
      colRows stepR g.st (start data stop S.hs k i rows).count.toNat
          ((start data stop S.hs k i rows).ks.st data sn S.hsn)
          (start data stop S.hs k i rows).index.toNat = colR (k.st data sn S.hsn) i.toNat rows.toNat ∧
        Good sn (start data stop S.hs k i rows).ks ∧
        Rows lim g.st (start data stop S.hs k i rows).count.toNat
          (start data stop S.hs k i rows).index.toNat)
    (s : St) (h : Fits g s) (h0 : Good s.mq.stop (KS.of s)) : passK start step g s h = scanBlock colR g s := by
  obtain ⟨⟨data, stop, hs, pos, c, a, ct, cx, bit⟩, fl, mags⟩ := s
  have S := h.seg
  obtain ⟨h4, h6, h7, h8, h9, h10⟩ := h
  simp only at h4 h6 h7 h8 h0
  have hpl : posLim ≤ lim := by decide
  have m9 : (g.h + 9) * g.st = (g.h + 8) * g.st + g.st := Nat.succ_mul ..
  have ew : g.w.toUSize.toNat = g.w := utoNat (by omega)
  have es : g.st.toUSize.toNat = g.st := utoNat (by omega)
  have eh : g.h.toUSize.toNat = g.h := utoNat h9
  have ep : pos.toUSize.toNat = pos := utoNat (by omega)
  have eb : (g.st.toUSize + 1).toNat = g.st + 1 := by rw [uadd (by rw [es, lit1]; omega), es, lit1]
  have M := (kLoop_eq (start data stop.toUSize S.hs) (step data stop.toUSize S.hs) stepR colR
    (KS.st data stop hs) (Good stop) g g.st.toUSize g.w.toUSize lim (Nat.le_refl _) es ew
    (fun k i hk hi => hstep S k i hk hi) (fun k i rows hk hr hi hi' => hstart S k i rows hk hr hi hi')
    g.h.toUSize (g.st.toUSize + 1) 0 0 0 0 0 ⟨⟨a, c, ct, pos.toUSize, cx, bit⟩, fl, mags⟩ 0
    h0 (by rw [lit0]; omega) (by rw [eh]; omega)
    (by right; rw [eb, eh]; omega) (Or.inl lit0) (Or.inl lit0)).1
  rw [lit0, eh] at M
  have e0 : KS.st data stop hs ⟨⟨a, c, ct, pos.toUSize, cx, bit⟩, fl, mags⟩ =
      ⟨⟨data, stop, hs, pos, c, a, ct, cx, bit⟩, fl, mags⟩ := by
    simp only [KS.st, Regs.dec, ep]
  rw [e0] at M
  exact M

/-- A column start with no prefix. -/
@[inline] def plainStart (k : KS) (i rows : USize) : KSpan := ⟨rows, i, k⟩

/-- `plainStart` followed by the row loop is the plain column. -/
theorem plainStart_ok (Good : KS → Prop) (stepR : St → Nat → St) (st L : Nat) (abs : KS → St)
    (k : KS) (i rows : USize)
    (hk : Good k) (hr : rows.toNat ≤ 4) (hi : st + 1 ≤ i.toNat) (hi' : i.toNat + 4 * st + 1 ≤ L) :
    colRows stepR st (plainStart k i rows).count.toNat (abs (plainStart k i rows).ks)
        (plainStart k i rows).index.toNat = colRows stepR st rows.toNat (abs k) i.toNat ∧
      Good (plainStart k i rows).ks ∧
      Rows L st (plainStart k i rows).count.toNat (plainStart k i rows).index.toNat := by
  refine ⟨rfl, hk, Or.inr ⟨hi, ?_⟩⟩
  have := Nat.mul_le_mul_right st hr
  simp only [plainStart]; omega

/-- A column whose four row steps do nothing. -/
private theorem colRows_id (step : St → Nat → St) (st : Nat) (s : St) (i : Nat)
    (h0 : step s i = s) (h1 : step s (i + st) = s) (h2 : step s (i + 2 * st) = s)
    (h3 : step s (i + 3 * st) = s) : colRows step st 4 s i = s := by
  have e : ∀ n i, colRows step st (n + 1) s i = colRows step st n (step s i) (i + st) := fun _ _ => rfl
  rw [e, h0, e, h1, e, show i + st + st = i + 2 * st by omega, h2, e,
    show i + 2 * st + st = i + 3 * st by omega, h3]
  rfl

/-- A skipped column (four words clear of `mask`) is one whose row steps do nothing. -/
theorem colRows_skip {step : St → Nat → St} {g : Geo} {s : St} {i rows : Nat} {mask : UInt32}
    (h : (rows == 4 && colClear g s.flags i mask) = true)
    (z : ∀ j, fget s.flags j &&& mask = 0 → step s j = s) : colRows step g.st rows s i = s := by
  simp only [colClear, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact colRows_id _ _ _ _ (z _ h0) (z _ h1) (z _ h2) (z _ h3)

/-- The skip of the significance propagation pass does not change its columns. -/
theorem spCol_eq (g : Geo) (one : UInt32) :
    spCol g one = fun s i rows => colRows (spStep g one) g.st rows s i := by
  funext s i rows
  unfold spCol
  split
  · rename_i h
    refine (colRows_skip h fun j hj => ?_).symm
    simp only [spStep, hj, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- The skip of the magnitude refinement pass does not change its columns. -/
theorem mrCol_eq (g : Geo) (one : UInt32) :
    mrCol g one = fun s i rows => colRows (mrStep one) g.st rows s i := by
  funext s i rows
  unfold mrCol
  split
  · rename_i h
    refine (colRows_skip h fun j hj => ?_).symm
    simp only [mrStep, hj, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- `MqFits` gives the loop invariant of the MQ passes. -/
theorem MqFits.good {g : Geo} {s : St} (h : MqFits g s) : Good (KS.of s) := by
  obtain ⟨⟨h1, h2, h3, h4, _⟩, h5, h6, h7, h8⟩ := h
  exact ⟨⟨h5, h6, h7, by simp only [KS.of]; rw [utoNat (Nat.le_trans h1 (by decide))]; exact h1, h8⟩, h3, h4⟩

/-- The significance propagation pass on machine registers (`sigPropPass_eq_kernel`). -/
def sigPropPassK (g : Geo) (one : UInt32) (s : St) : St :=
  if h : MqFits g s then
    passK (fun _ _ _ => plainStart) (fun data stop hs => spK data stop hs g g.st.toUSize one) g s h.1
  else sigPropPass g one s

/-- The magnitude refinement pass on machine registers (`magRefPass_eq_kernel`). -/
def magRefPassK (g : Geo) (one : UInt32) (s : St) : St :=
  if h : MqFits g s then
    passK (fun _ _ _ => plainStart) (fun data stop hs => mrK data stop hs one) g s h.1
  else magRefPass g one s

/-- The cleanup pass on machine registers (`cleanupPass_eq_kernel`): as `cleanupPassV`, `VIS` is
cleared during the scan and only the border words are swept afterwards. -/
def cleanupPassK (g : Geo) (one : UInt32) (s : St) : St :=
  if h : MqFits g s ∧ g.st = g.w + 2 then
    match passK (fun data stop hs => cuStart data stop hs g.st.toUSize one)
        (fun data stop hs => cuK data stop hs g g.st.toUSize one) g s h.1.1 with
    | ⟨mq, fl, mags⟩ => ⟨mq, clearBorder g fl, mags⟩
  else cleanupPassV g one s

/-- The row stride of a fitting block is addressable. -/
theorem st_toUSize {g : Geo} {s : St} (h : Fits g s) : g.st.toUSize.toNat = g.st := by
  have := h.2.2.2.2.2
  have m9 : (g.h + 9) * g.st = (g.h + 8) * g.st + g.st := Nat.succ_mul ..
  exact utoNat (by omega)

/-- D.3.1: the compiler runs the register kernel; equal for every geometry, bit-plane and
state. -/
@[csimp] theorem sigPropPass_eq_kernel : @sigPropPass = @sigPropPassK := by
  funext g one s
  unfold sigPropPassK
  split
  · rename_i h
    rw [passK_eq _ _ g (spStep g one) (spCol g one) (fun _ => Good)
      (fun S k i hk hi => spK_eq S g (st_toUSize h.1) (Nat.le_refl _) one k i hk hi)
      (fun S k i rows hk hr hi hi' => by
        rw [spCol_eq]; exact plainStart_ok _ _ g.st lim (KS.st _ _ S.hsn) k i rows hk hr hi hi') s h.1 h.good]
    rfl
  · rfl

/-- D.3.3: the compiler runs the register kernel; equal for every geometry, bit-plane and
state. -/
@[csimp] theorem magRefPass_eq_kernel : @magRefPass = @magRefPassK := by
  funext g one s
  unfold magRefPassK
  split
  · rename_i h
    rw [passK_eq _ _ g (mrStep one) (mrCol g one) (fun _ => Good)
      (fun S k i hk _ => mrK_eq S one k i hk)
      (fun S k i rows hk hr hi hi' => by
        rw [mrCol_eq]; exact plainStart_ok _ _ g.st lim (KS.st _ _ S.hsn) k i rows hk hr hi hi') s h.1 h.good]
    rfl
  · rfl

/-- D.3.4: the compiler runs the register kernel; equal for every geometry, bit-plane and
state. -/
@[csimp] theorem cleanupPass_eq_kernel : @cleanupPass = @cleanupPassK := by
  funext g one s
  unfold cleanupPassK
  rw [cleanupPass_eq_fused]
  split
  · rename_i h
    rw [passK_eq _ _ g (cuStepV g one) (cuColV g one) (fun _ => Good)
      (fun S k i hk hi => cuK_eq S g (st_toUSize h.1.1) (Nat.le_refl _) one k i hk hi)
      (fun S k i rows hk hr hi hi' =>
        cuStart_eq S g (st_toUSize h.1.1) (Nat.le_refl _) one k i rows hk hr hi hi') s h.1.1 h.1.good]
    unfold cleanupPassV
    simp only [h.2, ↓reduceIte]
    rfl
  · rfl

/-! ## Output plane -/

open JPEG2000.Bytes

/-- The cells of `fillRow` at machine offsets: destination bytes from `o` to `e`, bordered
words from index `i`. -/
def fillCells (fl mags : Array UInt32) (e : USize) (dst : ByteArray) (o i : USize)
    (hz : dst.size < USize.size) (he : e.toNat ≤ dst.size) (h4 : (e.toNat - o.toNat) % 4 = 0) :
    ByteArray :=
  if lt : o < e then
    have l := USize.lt_iff_toNat_lt.mp lt
    have ho : o.toNat + 4 ≤ dst.size := by omega
    have no : (o + 4).toNat = o.toNat + 4 := offset_next ho hz
    let m := (rd mags i).toInt32
    let v := if rd fl i &&& NEG != 0 then -m else m
    have z := size_storeCell dst o v ho hz
    fillCells fl mags e (storeCell dst o v ho hz) (o + 4) (i + 1) (z ▸ hz) (z ▸ he) (by omega)
  else dst
termination_by e.toNat - o.toNat
decreasing_by rw [no]; omega

/-- `fillCells` keeps the size of the destination. -/
theorem size_fillCells (fl mags : Array UInt32) (e : USize) (dst : ByteArray) (o i : USize)
    (hz : dst.size < USize.size) (he : e.toNat ≤ dst.size) (h4 : (e.toNat - o.toNat) % 4 = 0) :
    (fillCells fl mags e dst o i hz he h4).size = dst.size := by
  fun_induction fillCells with
  | case1 => rename_i ih; rw [ih, size_storeCell]
  | case2 => rfl

/-- `fillCells` computes the bytes of `fillRow`. -/
theorem fillCells_eq (fl mags : Array UInt32) (hf : fl.size ≤ lim) (hm : mags.size ≤ lim)
    (e : USize) : ∀ (k : Nat) (p : Plane) (j n : Nat) (o i : USize) (hz : p.data.size < USize.size)
      (he : e.toNat ≤ p.data.size) (h4 : (e.toNat - o.toNat) % 4 = 0), o.toNat = 4 * j →
      e.toNat = 4 * (j + k) → i.toNat = n → n + k ≤ lim →
      fillCells fl mags e p.data o i hz he h4 = (fillRow fl mags k p j n).data
  | 0, p, j, n, o, i, hz, he, h4, h1, h2, h3, h5 => by
    unfold fillCells
    have lt : ¬ o < e := fun c => by have := USize.lt_iff_toNat_lt.mp c; omega
    simp only [lt, ↓reduceDIte, fillRow]
  | k + 1, p, j, n, o, i, hz, he, h4, h1, h2, h3, h5 => by
    have lt : o < e := USize.lt_iff_toNat_lt.mpr (by omega)
    have hs := p.size_eq
    have hj : j < p.width * p.height := by omega
    have ho : o.toNat + 4 ≤ p.data.size := by omega
    have no : (o + 4).toNat = o.toNat + 4 := offset_next ho hz
    have ni : (i + 1).toNat = i.toNat + 1 := by rw [uadd (by rw [lit1]; omega), lit1]
    unfold fillCells
    simp only [lt, ↓reduceDIte, fillRow, hj, rd_eq hf, rd_eq hm, h3]
    rw [← fillCells_eq fl mags hf hm e k (p.set j _ hj) (j + 1) (n + 1) (o + 4) (i + 1)
      (by rw [Plane.size_eq]; exact hs ▸ hz) (by rw [Plane.size_eq]; exact hs ▸ he) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    congr 1
    exact store_eq_set p j _ hj o h1 ho hz

/-- When a row of `k` cells may be filled at machine offsets. -/
def RowFits (fl mags : Array UInt32) (k : Nat) (p : Plane) (j i : Nat) : Prop :=
  fl.size ≤ lim ∧ mags.size ≤ lim ∧ p.data.size ≤ lim ∧ 4 * (j + k) ≤ p.data.size ∧ i + k ≤ lim

instance (fl mags : Array UInt32) (k : Nat) (p : Plane) (j i : Nat) :
    Decidable (RowFits fl mags k p j i) := by unfold RowFits; infer_instance

/-- `fillRow` keeps the plane's shape. -/
private theorem fillRow_shape (fl mags : Array UInt32) : ∀ (k : Nat) (p : Plane) (j i : Nat),
    (fillRow fl mags k p j i).width = p.width ∧ (fillRow fl mags k p j i).height = p.height
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, p, j, i => by
    simp only [fillRow]
    split
    · exact fillRow_shape fl mags k (p.set j _ _) (j + 1) (i + 1)
    · exact fillRow_shape fl mags k p (j + 1) (i + 1)

/-- `fillRow` through `fillCells` (`fillRow_eq_kernel`). -/
def fillRowK (fl mags : Array UInt32) (k : Nat) (p : Plane) (j i : Nat) : Plane :=
  if h : RowFits fl mags k p j i then
    match p, h with
    | ⟨w, ht, dst, sz⟩, h =>
      have eo : (4 * j).toUSize.toNat = 4 * j :=
        utoNat (by have : 4 * (j + k) ≤ dst.size := h.2.2.2.1; have : dst.size ≤ lim := h.2.2.1; omega)
      have ee : (4 * (j + k)).toUSize.toNat = 4 * (j + k) := utoNat (Nat.le_trans h.2.2.2.1 h.2.2.1)
      ⟨w, ht, fillCells fl mags (4 * (j + k)).toUSize dst (4 * j).toUSize i.toUSize
        (addressable h.2.2.1) (by rw [ee]; exact h.2.2.2.1) (by omega), (size_fillCells ..).trans sz⟩
  else fillRow fl mags k p j i

/-- The compiler fills output rows at machine offsets; equal for all arguments. -/
@[csimp] theorem fillRow_eq_kernel : @fillRow = @fillRowK := by
  funext fl mags k p j i
  unfold fillRowK
  split
  · rename_i h
    obtain ⟨w, ht, dst, sz⟩ := p
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only at h3 h4
    have eo : (4 * j).toUSize.toNat = 4 * j := utoNat (by omega)
    have ee : (4 * (j + k)).toUSize.toNat = 4 * (j + k) := utoNat (by omega)
    have S := fillRow_shape fl mags k ⟨w, ht, dst, sz⟩ j i
    refine Plane.ext_data S.1 S.2 ?_
    exact (fillCells_eq fl mags h1 h2 _ k ⟨w, ht, dst, sz⟩ j i _ _ (addressable h3) _ _ eo ee
      (utoNat (by omega)) h5).symm
  · rfl

/-! ## Callers in `Tier1.Decode`

A `@[csimp]` rule applies to code compiled after it, so the drivers of `Tier1.Decode` that
call the passes are compiled again here from the same definitions. -/

/-- `fillRows`, compiled with `fillRowK`. -/
def fillRowsK (g : Geo) (fl mags : Array UInt32) : Nat → Plane → Nat → Plane
  | 0, p, _ => p
  | k + 1, p, y =>
    fillRowsK g fl mags k (fillRow fl mags g.w p (y * g.w) ((y + 1) * g.st + 1)) (y + 1)

/-- `fillRows` is compiled as `fillRowsK`. -/
@[csimp] theorem fillRows_eq_kernel : @fillRows = @fillRowsK := by
  funext g fl mags k
  induction k with
  | zero => rfl
  | succ k ih => funext p y; simp only [fillRows, fillRowsK, ih]

/-- `runPass`, compiled with the register kernels. -/
def runPassK (g : Geo) (K : Nat) (s : St) (i : Nat) : St :=
  let one : UInt32 := (1 : UInt32) <<< (passPlane K i).toUInt32
  match passKind i with
  | 0 => sigPropPass g one s
  | 1 => magRefPass g one s
  | _ => cleanupPass g one s

/-- `runPass` is compiled as `runPassK`. -/
@[csimp] theorem runPass_eq_kernel : @runPass = @runPassK := rfl

/-- `runPasses`, compiled with `runPassK`. -/
def runPassesK (g : Geo) (K : Nat) : Nat → St → Nat → St
  | 0, s, _ => s
  | n + 1, s, i => runPassesK g K n (runPass g K s i) (i + 1)

/-- `runPasses` is compiled as `runPassesK`. -/
@[csimp] theorem runPasses_eq_kernel : @runPasses = @runPassesK := by
  funext g K n
  induction n with
  | zero => rfl
  | succ n ih => funext s i; simp only [runPasses, runPassesK, ih]

/-- `decodeCodeBlockExact`, compiled with the kernels. -/
def decodeCodeBlockExactK (data : ByteArray) (start stop : Nat) (w h : Nat)
    (band : JPEG2000.Tier2.Geometry.Band) (numBitPlanes zeroBitPlanes numPasses : Nat) :
    Except Error CodeBlockOut := do
  let K := numBitPlanes - zeroBitPlanes
  validate data start stop w h K numPasses
  let g : Geo := { w, h, st := w + 2, zc := zcFor band, hzc := zcFor_size band }
  let n := (w + 2) * (h + 2)
  let s : St := {
    mq := MQ.Dec.init data start stop MQ.tier1Contexts
    flags := Array.replicate n 0
    mags := Array.replicate n 0 }
  let s := runPasses g K numPasses s 0
  let plane := fillRows g s.flags s.mags h (Plane.zero w h) 0
  return { plane, flags := s.flags, codedPlanes := K, numPasses }

/-- `decodeCodeBlockExact` is compiled as `decodeCodeBlockExactK`. -/
@[csimp] theorem decodeCodeBlockExact_eq_kernel :
    @decodeCodeBlockExact = @decodeCodeBlockExactK := rfl

/-- `decodeCodeBlock`, compiled with the kernels. -/
def decodeCodeBlockK (data : ByteArray) (start stop : Nat) (w h : Nat)
    (band : JPEG2000.Tier2.Geometry.Band) (numBitPlanes zeroBitPlanes numPasses : Nat) :
    Except Error CodeBlockOut :=
  decodeCodeBlockExact data start stop w h band numBitPlanes zeroBitPlanes
    (min numPasses (3 * (numBitPlanes - zeroBitPlanes) - 2))

/-- `decodeCodeBlock` is compiled as `decodeCodeBlockK`. -/
@[csimp] theorem decodeCodeBlock_eq_kernel : @decodeCodeBlock = @decodeCodeBlockK := rfl

end JPEG2000.Tier1.Kernel
