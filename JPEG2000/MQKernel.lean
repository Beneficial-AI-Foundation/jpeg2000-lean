import JPEG2000.MQ
import JPEG2000.Bytes

/-!
# MQ decisions on machine registers (T.800 Annex C, task 8.2k)

Plan.md §4 (C2), §5.2 "MQ decoder", §6 items 1–3.

`MQ.Dec.step` reads and rewrites a heap record for every decision. The Tier-1 kernels
(`JPEG2000.Tier1.Kernel`) keep `A`, `C`, `CT`, the byte pointer (a `USize`), the contexts and
the last decision in loop variables for a whole coding pass and decode with `stepU` below:

* `lpsShift` holds, per context byte, the number of `RENORMD` shifts after an LPS (Figure
  C.18 with `A = Qe`); after an MPS it is 1 or 2, because `A − Qe ≥ 0x29FF`. The registers are
  shifted once by that amount when no byte is needed.
* `feed` runs the shifts one by one when `BYTEIN` (Figure C.19) is needed, and returns `C`,
  `CT` and the number of bytes consumed packed in one `UInt64`, so nothing is allocated.
* The LPS and MPS paths that renormalise are folded into scalar selections: near-equiprobable
  contexts then cost no mispredicted branch.

`Regs.Ok` (`0x8000 ≤ A < 0x10000`, `CT ≤ 8`, addressable buffers) is what the register form
needs; `stepU_eq` proves that under it `stepU` is `Dec.step` and preserves it.
-/

namespace JPEG2000.MQ.Kernel

open JPEG2000

/-! ## Machine-word indices -/

/-- Largest buffer size the kernels accept: indices below it never wrap in a `USize`. -/
abbrev lim : Nat := 4294967295

/-- Addition of machine indices below `lim` does not wrap. -/
theorem uadd {a b : USize} (h : a.toNat + b.toNat ≤ lim) : (a + b).toNat = a.toNat + b.toNat :=
  Bytes.offset_add h (Bytes.addressable (Nat.le_refl _))

/-- Subtraction of a smaller machine index. -/
theorem usub {a b : USize} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr h)

/-- A `Nat` up to `lim` survives the conversion. -/
theorem utoNat {n : Nat} (h : n ≤ lim) : n.toUSize.toNat = n :=
  USize.toNat_ofNat_of_lt' (Bytes.addressable h)

/-- Small literals. -/
theorem lit0 : (0 : USize).toNat = 0 := USize.toNat_ofNat_of_lt_32 (by decide)
/-- Small literals. -/
theorem lit1 : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)

/-- An index below the machine-word size of a buffer is in range. -/
theorem lt_of_lt_toUSize {i : USize} {n : Nat} (h : i < n.toUSize) : i.toNat < n :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (by
    rw [show n.toUSize.toNat = n % 2 ^ System.Platform.numBits from USize.toNat_ofNat']
    exact Nat.mod_le _ _)

/-- The machine comparison with a size up to `lim` is the `Nat` comparison. -/
theorem lt_toUSize_iff {i : USize} {n : Nat} (hn : n ≤ lim) : i < n.toUSize ↔ i.toNat < n := by
  rw [USize.lt_iff_toNat_lt, utoNat hn]

/-- State byte of context `i` (`ctxGet` with a machine index). -/
@[inline] def cxGet (cx : ByteArray) (i : USize) : UInt8 :=
  if h : i < cx.usize then cx.uget i (lt_of_lt_toUSize h) else 0

/-- Write the state byte of context `i` (`ctxSet` with a machine index). -/
@[inline] def cxSet (cx : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < cx.usize then cx.uset i v (lt_of_lt_toUSize h) else cx

/-- `cxGet` is `ctxGet` when the context array is addressable. -/
theorem cxGet_eq {cx : ByteArray} (h : cx.size ≤ lim) (i : USize) :
    cxGet cx i = ctxGet cx i.toNat := by
  unfold cxGet ctxGet
  have := lt_toUSize_iff (i := i) h
  by_cases c : i.toNat < cx.size
  · have c' : i < cx.usize := this.mpr c
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ i < cx.usize := fun x => c (this.mp x)
    simp only [c, c', ↓reduceDIte]

/-- `cxSet` is `ctxSet` when the context array is addressable. -/
theorem cxSet_eq {cx : ByteArray} (h : cx.size ≤ lim) (i : USize) (v : UInt8) :
    cxSet cx i v = ctxSet cx i.toNat v := by
  unfold cxSet ctxSet
  have := lt_toUSize_iff (i := i) h
  by_cases c : i.toNat < cx.size
  · have c' : i < cx.usize := this.mpr c
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ i < cx.usize := fun x => c (this.mp x)
    simp only [c, c', ↓reduceDIte]

/-- `ctxSet` keeps the size. -/
theorem ctxSet_size (cx : ByteArray) (i : Nat) (v : UInt8) : (ctxSet cx i v).size = cx.size := by
  unfold ctxSet; split
  · exact Array.size_set ..
  · rfl

/-- Writing back the byte just read changes nothing. -/
theorem ctxSet_get (cx : ByteArray) (i : Nat) : ctxSet cx i (ctxGet cx i) = cx := by
  unfold ctxSet ctxGet
  split
  · rename_i h
    cases cx with | mk d => exact congrArg ByteArray.mk (Array.set_getElem_self ..)
  · rfl

/-! ## `BYTEIN` and the shifts of `RENORMD` -/

/-- Byte `pos` of the segment, `0xFF` at and past `stop` (`Dec.byteAt`). -/
@[inline] def byteU (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (pos : USize) :
    UInt32 :=
  if h : pos < stop then
    (data.uget pos (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hs)).toUInt32
  else 0xFF

/-- `n` shifts of `RENORMD` with `BYTEIN` when `CT = 0`. Result: `C` in bits 0–31, `CT` in
bits 32–39, `adv` plus the number of bytes consumed from bit 40. -/
@[noinline] def feed (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) :
    Nat → UInt32 → UInt32 → USize → UInt64 → UInt64
  | 0, c, ct, _, adv => c.toUInt64 + (ct.toUInt64 <<< 32) + (adv <<< 40)
  | n + 1, c, ct, pos, adv =>
    if ct == 0 then
      let b1 := byteU data stop hs (pos + 1)
      if byteU data stop hs pos == 0xFF then
        if b1 > 0x8F then feed data stop hs n ((c + 0xFF00) <<< 1) 7 pos adv
        else feed data stop hs n ((c + (b1 <<< 9)) <<< 1) 6 (pos + 1) (adv + 1)
      else feed data stop hs n ((c + (b1 <<< 8)) <<< 1) 7 (pos + 1) (adv + 1)
    else feed data stop hs n (c <<< 1) (ct - 1) pos adv

/-- `n` shifts of `RENORMD` on `(C, CT, BP)`, as `Dec.renormS` performs them. -/
def shifts (d : Dec) : Nat → UInt32 → UInt32 → Nat → UInt32 × UInt32 × Nat
  | 0, c, ct, pos => (c, ct, pos)
  | n + 1, c, ct, pos =>
    if ct == 0 then
      let b1 := d.byteAt (pos + 1)
      if d.byteAt pos == 0xFF then
        if b1 > 0x8F then shifts d n ((c + 0xFF00) <<< 1) 7 pos
        else shifts d n ((c + (b1 <<< 9)) <<< 1) 6 (pos + 1)
      else shifts d n ((c + (b1 <<< 8)) <<< 1) 7 (pos + 1)
    else shifts d n (c <<< 1) (ct - 1) pos

private theorem and_ffff (x : UInt32) : (x &&& 0xFFFF).toNat = x.toNat % 65536 := by
  rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

/-- A single-bit mask test is a `Nat` bit test. -/
theorem and_pow_ne (x k : Nat) : x &&& 2 ^ k ≠ 0 ↔ x / 2 ^ k % 2 = 1 := by
  have t : x.testBit k = decide (x / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    apply Classical.byContradiction
    intro c
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e : k = i
    · subst e; rw [t]; simp [c]
    · simp [e]
  · intro h c
    have := congrArg (fun y => Nat.testBit y k) c
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, t, h, decide_true, Bool.and_self,
      Nat.zero_testBit] at this
    exact absurd this (by decide)

private theorem top_bit (x : UInt32) (h : x.toNat < 65536) :
    (x &&& 0x8000 != 0) = decide (32768 ≤ x.toNat) := by
  have e : (x &&& 0x8000).toNat = x.toNat &&& 2 ^ 15 := by rw [UInt32.toNat_and]; rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, ← UInt32.toNat_inj, e]
  have := and_pow_ne x.toNat 15
  change ¬ _ = 0 ↔ _
  rw [← ne_eq, this]; omega

private theorem mid_bit (x : UInt32) (h : x.toNat < 32768) :
    (x &&& 0x4000 != 0) = decide (16384 ≤ x.toNat) := by
  have e : (x &&& 0x4000).toNat = x.toNat &&& 2 ^ 14 := by rw [UInt32.toNat_and]; rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, ← UInt32.toNat_inj, e]
  have := and_pow_ne x.toNat 14
  change ¬ _ = 0 ↔ _
  rw [← ne_eq, this]; omega

private theorem shl_one (x : UInt32) : (x <<< 1).toNat = x.toNat * 2 % 4294967296 := by
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

private theorem shl_succ (x : UInt32) (n : Nat) (h : n < 31) :
    x <<< (1 : UInt32) <<< n.toUInt32 = x <<< (n + 1).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have e : ∀ m : Nat, m < 32 → m.toUInt32.toNat % 32 = m := by
    intro m hm; rw [show m.toUInt32.toNat = m % 2 ^ 32 from UInt32.toNat_ofNat']; omega
  rw [UInt32.toNat_shiftLeft, shl_one, UInt32.toNat_shiftLeft, e n (by omega), e (n + 1) (by omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]
  change x.toNat * 2 % 2 ^ 32 * 2 ^ n % 2 ^ 32 = _
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]

/-- `renormS` with enough fuel shifts `A` exactly until its top bit is set. -/
theorem renormS_shifts (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool) :
    ∀ (n fuel : Nat) (a c ct : UInt32) (pos : Nat), n < fuel + 1 → 1 ≤ n → n ≤ 15 →
      32768 ≤ a.toNat * 2 ^ n → a.toNat * 2 ^ n < 65536 →
      Dec.renormS d i ns bit fuel a c ct pos =
        { d with
          a := a <<< n.toUInt32, c := (shifts d n c ct pos).1, ct := (shifts d n c ct pos).2.1,
          pos := (shifts d n c ct pos).2.2, cx := ctxSet d.cx i ns, bit }
  | 0, _, _, _, _, _, _, h, _, _, _ => absurd h (by omega)
  | n + 1, 0, _, _, _, _, h, _, _, _, _ => absurd h (by omega)
  | n + 1, fuel + 1, a, c, ct, pos, hf, _, h15, hl, hu => by
    have e2 : a.toNat * 2 ^ (n + 1) = a.toNat * 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
    rw [e2] at hl hu
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have ha2 : a.toNat * 2 < 65536 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hu
    have ea : ((a <<< 1) &&& 0xFFFF).toNat = a.toNat * 2 := by rw [and_ffff, shl_one]; omega
    have ea' : (a <<< 1) &&& 0xFFFF = a <<< (1 : UInt32) := by
      apply UInt32.toNat_inj.mp; rw [ea, shl_one]; omega
    have hb := top_bit _ (by rw [ea]; exact ha2)
    rw [ea] at hb
    have key : ∀ (c' ct' : UInt32) (pos' : Nat),
        (if ((a <<< 1) &&& 0xFFFF) &&& 0x8000 != 0 then
          { d with a := (a <<< 1) &&& 0xFFFF, c := c', ct := ct', pos := pos', cx := ctxSet d.cx i ns, bit }
        else Dec.renormS d i ns bit fuel ((a <<< 1) &&& 0xFFFF) c' ct' pos') =
        { d with
          a := a <<< (n + 1).toUInt32, c := (shifts d n c' ct' pos').1,
          ct := (shifts d n c' ct' pos').2.1, pos := (shifts d n c' ct' pos').2.2,
          cx := ctxSet d.cx i ns, bit } := by
      intro c' ct' pos'
      rw [hb]
      cases n with
      | zero =>
        have : 32768 ≤ a.toNat * 2 := by simpa using hl
        simp only [this, decide_true, ↓reduceIte, shifts, ea']
        rfl
      | succ m =>
        have : ¬ 32768 ≤ a.toNat * 2 := by
          have : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := m); omega
          have := Nat.mul_le_mul_left (a.toNat * 2) this
          omega
        simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [renormS_shifts d i ns bit (m + 1) fuel _ c' ct' pos' (by omega) (by omega) (by omega)
          (by rw [ea]; exact hl) (by rw [ea]; exact hu), ea', shl_succ _ _ (by omega)]
    rw [Dec.renormS]
    simp only [shifts]
    by_cases h0 : (ct == 0) = true
    · simp only [h0, ↓reduceIte]
      by_cases h1 : (d.byteAt pos == 0xFF) = true
      · by_cases h2 : d.byteAt (pos + 1) > 0x8F
        · simp only [h1, h2, ↓reduceIte, decide_true, Bool.not_true, Bool.and_false, Bool.true_and,
            Bool.false_eq_true]
          exact key _ _ _
        · simp only [h1, h2, ↓reduceIte, decide_false, Bool.not_false, Bool.and_true,
            Bool.and_false, Bool.false_eq_true]
          exact key _ _ _
      · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact key _ _ _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact key _ _ _

/-- Without a byte to load the shifts collapse into one. -/
theorem shifts_fast (d : Dec) : ∀ (n : Nat) (c ct : UInt32) (pos : Nat), n ≤ ct.toNat → n < 32 →
    shifts d n c ct pos = (c <<< n.toUInt32, ct - n.toUInt32, pos)
  | 0, c, ct, pos, _, _ => by
    simp only [shifts]
    congr 1
    · exact (UInt32.shiftLeft_zero).symm
    · congr 1; exact (UInt32.sub_zero _).symm
  | n + 1, c, ct, pos, h, h32 => by
    have o1 : (1 : UInt32).toNat = 1 := rfl
    have h0 : (ct == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by simp)
    have e1 : (ct - 1).toNat = ct.toNat - 1 :=
      UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simpa using (by omega : 1 ≤ ct.toNat)))
    simp only [shifts, h0, Bool.false_eq_true, ↓reduceIte]
    rw [shifts_fast d n _ _ _ (by omega) (by omega), shl_succ _ _ (by omega)]
    congr 2
    apply UInt32.toNat_inj.mp
    have en : n.toUInt32.toNat = n := by
      rw [show n.toUInt32.toNat = n % 2 ^ 32 from UInt32.toNat_ofNat']; omega
    have en' : (n + 1).toUInt32.toNat = n + 1 := by
      rw [show (n + 1).toUInt32.toNat = (n + 1) % 2 ^ 32 from UInt32.toNat_ofNat']; omega
    have e2 := UInt32.toNat_sub_of_le (ct - 1) n.toUInt32 (UInt32.le_iff_toNat_le.mpr (by omega))
    have e3 := UInt32.toNat_sub_of_le ct (n + 1).toUInt32 (UInt32.le_iff_toNat_le.mpr (by omega))
    omega

/-- Shape of the shifted registers: `CT` stays at most 8, the byte pointer advances by at most
one per shift, and only inside the segment. -/
theorem shifts_shape (d : Dec) : ∀ (n : Nat) (c ct : UInt32) (pos : Nat), ct.toNat ≤ 8 →
    (shifts d n c ct pos).2.1.toNat ≤ 8 ∧ pos ≤ (shifts d n c ct pos).2.2 ∧
      (shifts d n c ct pos).2.2 ≤ pos + n ∧
      ((shifts d n c ct pos).2.2 = pos ∨ (shifts d n c ct pos).2.2 ≤ d.stop)
  | 0, c, ct, pos, h => ⟨h, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
  | n + 1, c, ct, pos, h => by
    have oob : ¬ pos < d.stop → d.byteAt pos = 0xFF ∧ d.byteAt (pos + 1) = 0xFF := by
      intro hp
      exact ⟨by simp only [Dec.byteAt, hp, ↓reduceDIte],
        by simp only [Dec.byteAt, show ¬ pos + 1 < d.stop by omega, ↓reduceDIte]⟩
    simp only [shifts]
    split
    · split
      · split
        · have := shifts_shape d n ((c + 0xFF00) <<< 1) 7 pos (by decide)
          omega
        · rename_i h2
          have hp : pos < d.stop := Classical.byContradiction fun hp => h2 (by rw [(oob hp).2]; decide)
          have := shifts_shape d n ((c + (d.byteAt (pos + 1) <<< 9)) <<< 1) 6 (pos + 1) (by decide)
          omega
      · rename_i h1
        have hp : pos < d.stop := Classical.byContradiction fun hp => h1 (by rw [(oob hp).1]; decide)
        have := shifts_shape d n ((c + (d.byteAt (pos + 1) <<< 8)) <<< 1) 7 (pos + 1) (by decide)
        omega
    · rename_i h0
      have h0' : ct.toNat ≠ 0 := fun e => h0 (by rw [beq_iff_eq]; exact UInt32.toNat_inj.mp e)
      have o1 : (1 : UInt32).toNat = 1 := rfl
      have e1 : (ct - 1).toNat = ct.toNat - 1 :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
      have := shifts_shape d n (c <<< 1) (ct - 1) pos (by omega)
      omega

/-- `byteU` is `Dec.byteAt`. -/
theorem byteU_eq (d : Dec) (stop : USize) (hs : stop.toNat ≤ d.data.size) (e : stop.toNat = d.stop)
    (pos : USize) : byteU d.data stop hs pos = d.byteAt pos.toNat := by
  unfold byteU Dec.byteAt
  by_cases c : pos.toNat < d.stop
  · have c' : pos < stop := USize.lt_iff_toNat_lt.mpr (by omega)
    simp only [c, c', ↓reduceDIte]; rfl
  · have c' : ¬ pos < stop := fun x => c (by have := USize.lt_iff_toNat_lt.mp x; omega)
    simp only [c, c', ↓reduceDIte]

/-- `feed` packs `shifts`. -/
theorem feed_eq (d : Dec) (stop : USize) (hs : stop.toNat ≤ d.data.size) (e : stop.toNat = d.stop) :
    ∀ (n : Nat) (c ct : UInt32) (pos : USize) (adv : UInt64), ct.toNat ≤ 8 →
      adv.toNat + n ≤ 65536 → pos.toNat + n + 1 ≤ lim →
      (feed d.data stop hs n c ct pos adv).toNat =
        (shifts d n c ct pos.toNat).1.toNat + (shifts d n c ct pos.toNat).2.1.toNat * 4294967296 +
        (adv.toNat + ((shifts d n c ct pos.toNat).2.2 - pos.toNat)) * 1099511627776
  | 0, c, ct, pos, adv, h, ha, hp => by
    have hc := c.toNat_lt
    have e1 : (ct.toUInt64 <<< 32).toNat = ct.toNat * 4294967296 := by
      rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, UInt32.toNat_toUInt64]
      change ct.toNat * 4294967296 % 18446744073709551616 = _; omega
    have e2 : (adv <<< 40).toNat = adv.toNat * 1099511627776 := by
      rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
      change adv.toNat * 1099511627776 % 18446744073709551616 = _; omega
    simp only [feed, shifts, UInt64.toNat_add, e1, e2, UInt32.toNat_toUInt64]
    omega
  | n + 1, c, ct, pos, adv, h, ha, hp => by
    have hp1 : (pos + 1).toNat = pos.toNat + 1 := by rw [uadd (by rw [lit1]; omega), lit1]
    have ha1 : (adv + 1).toNat = adv.toNat + 1 := by
      rw [UInt64.toNat_add]; change (adv.toNat + 1) % 18446744073709551616 = _; omega
    simp only [feed, shifts, byteU_eq d stop hs e, hp1]
    split
    · split
      · split
        · exact feed_eq d stop hs e n _ _ _ _ (by decide) (by omega) (by omega)
        · rw [feed_eq d stop hs e n _ _ _ _ (by decide) (by omega) (by omega), hp1, ha1]
          have := shifts_shape d n ((c + (d.byteAt (pos.toNat + 1) <<< 9)) <<< 1) 6 (pos.toNat + 1)
            (by decide)
          omega
      · rw [feed_eq d stop hs e n _ _ _ _ (by decide) (by omega) (by omega), hp1, ha1]
        have := shifts_shape d n ((c + (d.byteAt (pos.toNat + 1) <<< 8)) <<< 1) 7 (pos.toNat + 1)
          (by decide)
        omega
    · rename_i h0
      have h0' : ct.toNat ≠ 0 := fun e => h0 (by rw [beq_iff_eq]; exact UInt32.toNat_inj.mp e)
      have o1 : (1 : UInt32).toNat = 1 := rfl
      have e1 : (ct - 1).toNat = ct.toNat - 1 :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
      exact feed_eq d stop hs e n _ _ _ _ (by omega) (by omega) (by omega)

/-! ## Transitions -/

/-- `RENORMD` shift count after an LPS in packed context state `s`: the shifts that bring `Qe`
to `[0x8000, 0x10000)`. -/
def lpsShiftOf (s : Nat) : Nat := 15 - Nat.log2 (mkEntry s >>> 16).toNat

/-- `lpsShiftOf` for every context byte (computed once). -/
def lpsShift : ByteArray := ⟨Array.ofFn (n := 256) fun i => (lpsShiftOf i.val).toUInt8⟩

/-- `lpsShift` has 256 entries. -/
theorem lpsShift_size : lpsShift.size = 256 := Array.size_ofFn

/-- What a table entry guarantees: `Qe ≤ 0x5601` and the LPS shift count normalises `Qe`. -/
def EntryOk (s : Nat) : Prop :=
  1 ≤ lpsShiftOf s ∧ lpsShiftOf s ≤ 15 ∧ 32768 ≤ (mkEntry s >>> 16).toNat * 2 ^ lpsShiftOf s ∧
    (mkEntry s >>> 16).toNat * 2 ^ lpsShiftOf s < 65536 ∧ (mkEntry s >>> 16).toNat ≤ 22017

instance (s : Nat) : Decidable (EntryOk s) := by unfold EntryOk; infer_instance

private theorem entry_ok : ∀ s : Fin 256, EntryOk s.val := by decide +kernel

/-- Index bound of a context byte. -/
theorem byte_lt (s : UInt8) : s.toUSize.toNat < 256 := by
  rw [UInt8.toNat_toUSize]; exact UInt8.toNat_lt s

/-- Table entry of a context byte. -/
@[inline] def entryU (s : UInt8) : UInt32 :=
  qeTab.uget s.toUSize (by rw [qeTab_size]; exact byte_lt s)

/-- LPS shift count of a context byte. -/
@[inline] def lpsShiftU (s : UInt8) : UInt32 :=
  (lpsShift.uget s.toUSize (by rw [lpsShift_size]; exact byte_lt s)).toUInt32

/-- `entryU` is `entry`. -/
theorem entryU_eq (s : UInt8) : entryU s = entry s := rfl

/-- A table entry is `mkEntry` of its context byte. -/
theorem entry_eq (s : UInt8) : entry s = mkEntry s.toNat := by
  unfold entry; exact Array.getElem_ofFn ..

private theorem uget_data (a : ByteArray) (i : USize) (h : i.toNat < a.size) :
    a.uget i h = a.data[i.toNat]'h := by cases a; rfl

/-- `lpsShiftU` reads `lpsShiftOf`. -/
theorem lpsShiftU_eq (s : UInt8) : (lpsShiftU s) = (lpsShiftOf s.toNat).toUInt32 := by
  have h := (entry_ok ⟨s.toNat, UInt8.toNat_lt s⟩).2.1
  have e : lpsShift.uget s.toUSize (by rw [lpsShift_size]; exact byte_lt s) =
      (lpsShiftOf s.toNat).toUInt8 := by
    rw [uget_data]
    simp only [lpsShift, Array.getElem_ofFn, UInt8.toNat_toUSize]
  unfold lpsShiftU
  rw [e]
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32, show (lpsShiftOf s.toNat).toUInt8.toNat = lpsShiftOf s.toNat % 2 ^ 8
    from UInt8.toNat_ofNat', show (lpsShiftOf s.toNat).toUInt32.toNat = lpsShiftOf s.toNat % 2 ^ 32
    from UInt32.toNat_ofNat']
  simp only at h
  omega

/-! ## One decision -/

/-- The part of `MQ.Dec` that a decision changes, on machine words. -/
structure Regs where
  /-- Interval register `A`. -/
  a : UInt32
  /-- Code register `C`. -/
  c : UInt32
  /-- Bit counter `CT`. -/
  ct : UInt32
  /-- Byte pointer `BP`. -/
  pos : USize
  /-- Context states. -/
  cx : ByteArray
  /-- The last decision. -/
  bit : Bool

/-- The decoder record the registers stand for. -/
@[inline] def Regs.dec (data : ByteArray) (stop : Nat) (hs : stop ≤ data.size) (r : Regs) : Dec :=
  { data, stop, stop_le := hs, pos := r.pos.toNat, c := r.c, a := r.a, ct := r.ct, cx := r.cx,
    bit := r.bit }

/-- Largest byte pointer and segment end the kernels accept. -/
abbrev posLim : Nat := 4294967040

/-- Register ranges under which `stepU` is `Dec.step`: `INITDEC` establishes them and `DECODE`
keeps them (`stepU_eq`). -/
def Regs.Ok (r : Regs) : Prop :=
  32768 ≤ r.a.toNat ∧ r.a.toNat < 65536 ∧ r.ct.toNat ≤ 8 ∧ r.pos.toNat ≤ posLim ∧ r.cx.size ≤ lim

/-- `RENORMD` by `n` shifts: at once when `CT ≥ n`, else through `feed`. -/
@[inline] def renormU (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (bit : Bool)
    (n a c ct : UInt32) (pos : USize) (cx : ByteArray) : Regs :=
  if n ≤ ct then ⟨a <<< n, c <<< n, ct - n, pos, cx, bit⟩
  else
    let r := feed data stop hs n.toNat c ct pos 0
    ⟨a <<< n, r.toUInt32, (r >>> 32).toUInt32 &&& 0xFF, pos + (r >>> 40).toUSize, cx, bit⟩

/-- `DECODE` (Figure C.15) in context `i` on machine registers (see the module doc). -/
@[inline] def stepU (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (r : Regs)
    (i : USize) : Regs :=
  let ⟨a, c, ct, pos, cx, _⟩ := r
  let s := cxGet cx i
  let e := entryU s
  let qe := e >>> 16
  let a1 := a - qe
  let lps := decide (c >>> 16 < qe)
  let m := s &&& 1 != 0
  if !lps && a1 &&& 0x8000 != 0 then ⟨a1, c - (qe <<< 16), ct, pos, cx, m⟩
  else
    let nl := lpsShiftU s
    let nm : UInt32 := if a1 &&& 0x4000 != 0 then 1 else 2
    let swap := lps != decide (a1 < qe)
    let t := if swap then e else e >>> 8
    renormU data stop hs (m != swap) (if lps then nl else nm) (if lps then qe else a1)
      (if lps then c else c - (qe <<< 16)) ct pos (cxSet cx i t.toUInt8)

/-- `renormU` is `renormS` when `n` shifts normalise `A`. -/
theorem renormU_eq (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (sn : Nat)
    (hsn : sn ≤ data.size) (e : stop.toNat = sn) (hd : sn ≤ posLim) (r : Regs) (hr : r.Ok)
    (i : Nat) (v : UInt8) (bit : Bool) (n : Nat) (a c : UInt32)
    (h1 : 1 ≤ n) (h15 : n ≤ 15) (hl : 32768 ≤ a.toNat * 2 ^ n) (hu : a.toNat * 2 ^ n < 65536) :
    let q := renormU data stop hs bit n.toUInt32 a c r.ct r.pos (ctxSet r.cx i v)
    q.dec data sn hsn =
      Dec.renormS (r.dec data sn hsn) i v bit 16 a c r.ct r.pos.toNat ∧ q.Ok := by
  have hlim : posLim + 255 = lim := rfl
  obtain ⟨_, _, hct, hpos, hcx⟩ := hr
  have en : n.toUInt32.toNat = n := by
    rw [show n.toUInt32.toNat = n % 2 ^ 32 from UInt32.toNat_ofNat']; omega
  have ea : (a <<< n.toUInt32).toNat = a.toNat * 2 ^ n := by
    rw [UInt32.toNat_shiftLeft, en, Nat.mod_eq_of_lt (by omega : n < 32), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide))
  intro q
  rw [renormS_shifts _ i v bit n 16 a c r.ct r.pos.toNat (by omega) h1 h15 hl hu]
  by_cases hf : n.toUInt32 ≤ r.ct
  · have hf' := UInt32.le_iff_toNat_le.mp hf
    have eq : q = ⟨a <<< n.toUInt32, c <<< n.toUInt32, r.ct - n.toUInt32, r.pos,
        ctxSet r.cx i v, bit⟩ := by
      simp only [q, renormU, hf, ↓reduceIte]
    rw [eq, shifts_fast _ n _ _ _ (by omega) (by omega)]
    refine ⟨rfl, ?_, ?_, ?_, hpos, ?_⟩
    · simp only [ea]; exact hl
    · simp only [ea]; exact hu
    · have := UInt32.toNat_sub_of_le r.ct n.toUInt32 hf
      simp only [this]; omega
    · simp only [ctxSet_size]; exact hcx
  · have F := feed_eq (r.dec data sn hsn) stop hs e n c r.ct r.pos 0 hct
      (by change 0 + n ≤ 65536; omega) (by omega)
    have Sh := shifts_shape (r.dec data sn hsn) n c r.ct r.pos.toNat hct
    simp only [Regs.dec] at F Sh
    have eq : q = ⟨a <<< n.toUInt32, (feed data stop hs n c r.ct r.pos 0).toUInt32,
        (feed data stop hs n c r.ct r.pos 0 >>> 32).toUInt32 &&& 0xFF,
        r.pos + (feed data stop hs n c r.ct r.pos 0 >>> 40).toUSize, ctxSet r.cx i v, bit⟩ := by
      simp only [q, renormU, hf, ↓reduceIte, en]
    rw [eq]
    simp only [Regs.dec, Regs.Ok, ctxSet_size, ea]
    generalize feed data stop hs n c r.ct r.pos 0 = f at F
    generalize shifts _ n c r.ct r.pos.toNat = z at F Sh
    obtain ⟨c', ct', p'⟩ := z
    simp only at F Sh ⊢
    have hc' := c'.toNat_lt
    rw [show (0 : UInt64).toNat = 0 from rfl] at F
    have g1 : f.toUInt32 = c' := by
      apply UInt32.toNat_inj.mp; rw [UInt64.toNat_toUInt32, F]; omega
    have g2 : (f >>> 32).toUInt32 &&& 0xFF = ct' := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (0xFF : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, F]
      change _ / 4294967296 % 4294967296 % 256 = _
      omega
    have g3 : (r.pos + (f >>> 40).toUSize).toNat = p' := by
      have e3 : (f >>> 40).toUSize.toNat = p' - r.pos.toNat := by
        have hz : 4294967296 ≤ 2 ^ System.Platform.numBits := USize.le_size
        rw [UInt64.toNat_toUSize, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, F]
        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ?_ hz)]
        · change _ / 1099511627776 = _; omega
        · change _ / 1099511627776 < _; omega
      rw [uadd (by omega), e3]; omega
    rw [g1, g2, g3]
    exact ⟨rfl, hl, hu, Sh.1, by omega, hcx⟩

/-- **C2 on registers.** Under `Regs.Ok` the register step is `Dec.step`, and it keeps `Ok`. -/
theorem stepU_eq (data : ByteArray) (stop : USize) (hs : stop.toNat ≤ data.size) (sn : Nat)
    (hsn : sn ≤ data.size) (e : stop.toNat = sn) (hd : sn ≤ posLim) (r : Regs) (hr : r.Ok)
    (i : USize) :
    (stepU data stop hs r i).dec data sn hsn = (r.dec data sn hsn).step i.toNat ∧
      (stepU data stop hs r i).Ok := by
  have hr' := hr
  obtain ⟨ha, ha', hct, hpos, hcx⟩ := hr
  unfold stepU Dec.step
  simp only [cxGet_eq hcx, cxSet_eq hcx, entryU_eq, lpsShiftU_eq, Regs.dec]
  obtain ⟨s, hsv⟩ : ∃ s, ctxGet r.cx i.toNat = s := ⟨_, rfl⟩
  simp only [hsv]
  obtain ⟨t1, t15, tl, tu, tq⟩ := entry_ok ⟨s.toNat, UInt8.toNat_lt s⟩
  simp only [← entry_eq] at tl tu tq
  simp only at t1 t15
  generalize entry s = en at *
  generalize lpsShiftOf s.toNat = nl at *
  generalize en >>> 16 = qe at *
  have a1 : (r.a - qe).toNat = r.a.toNat - qe.toNat :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
  have hb := top_bit (r.a - qe) (by omega)
  have fin : ∀ (bit : Bool) (n : Nat) (n' a c : UInt32) (v : UInt8), n' = n.toUInt32 →
      1 ≤ n → n ≤ 15 → 32768 ≤ a.toNat * 2 ^ n → a.toNat * 2 ^ n < 65536 →
      (renormU data stop hs bit n' a c r.ct r.pos (ctxSet r.cx i.toNat v)).dec data sn hsn =
        Dec.renormS (r.dec data sn hsn) i.toNat v bit 16 a c r.ct r.pos.toNat ∧
      (renormU data stop hs bit n' a c r.ct r.pos (ctxSet r.cx i.toNat v)).Ok := by
    intro bit n n' a c v h h1 h2 h3 h4
    subst h
    exact renormU_eq data stop hs sn hsn e hd r hr' i.toNat v bit n a c h1 h2 h3 h4
  simp only [Regs.dec] at fin
  by_cases hl : r.c >>> 16 < qe
  · simp only [hl, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.true_and, Bool.true_bne]
    have := fin
    cases decide (r.a - qe < qe) <;> cases (s &&& 1 != 0) <;>
      exact fin _ nl _ qe r.c _ rfl t1 t15 tl tu
  · simp only [hl, decide_false, Bool.not_false, Bool.true_and, Bool.false_bne]
    rw [hb, a1]
    by_cases h8 : 32768 ≤ r.a.toNat - qe.toNat
    · simp only [h8, decide_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        Dec.renormS]
      rw [← hsv, ctxSet_get]
      exact ⟨rfl, by simp only [a1]; exact h8, by simp only [a1]; omega, hct, hpos, hcx⟩
    · have hm := mid_bit (r.a - qe) (by omega)
      rw [a1] at hm
      simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, hm]
      by_cases h4 : 16384 ≤ r.a.toNat - qe.toNat
      · simp only [h4, decide_true, ↓reduceIte]
        cases decide (r.a - qe < qe) <;> cases (s &&& 1 != 0) <;>
          exact fin _ 1 _ (r.a - qe) _ _ rfl (by decide) (by decide) (by rw [a1]; omega) (by rw [a1]; omega)
      · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases decide (r.a - qe < qe) <;> cases (s &&& 1 != 0) <;>
          exact fin _ 2 _ (r.a - qe) _ _ rfl (by decide) (by decide) (by rw [a1]; omega) (by rw [a1]; omega)

end JPEG2000.MQ.Kernel
