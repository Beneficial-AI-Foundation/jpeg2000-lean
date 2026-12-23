/-!
# Integers as 64-bit words (Plan.md §§5.4, 6; no T.800 clause)

The wide irreversible path keeps its samples as `Int`. Its fixed-width kernels (task 9.17:
`WideLift`, `WideICT`, `WideOutput`) move them into `UInt64` words and back. Neither conversion
allocates for values in the `Int32` range.
-/

namespace JPEG2000.WideWord

/-- The two's complement word of `x`, reduced modulo `2^64`. -/
@[inline] def toWord (x : Int) : UInt64 := x.toInt64.toUInt64

/-- The signed value of a word. -/
@[inline] def ofWord (u : UInt64) : Int := u.toInt64.toInt

/-- `toWord` is reduction modulo `2^64`. -/
theorem toWord_toNat (x : Int) : ((toWord x).toNat : Int) = x % 18446744073709551616 := by
  show (((BitVec.ofInt 64 x).toNat : Nat) : Int) = _
  rw [BitVec.toNat_ofInt]
  omega

/-- A word that is congruent to a small enough integer reads back as that integer. -/
theorem ofWord_eq {u : UInt64} {x : Int} (h : (u.toNat : Int) % 18446744073709551616 =
    x % 18446744073709551616) (lo : -9223372036854775808 ≤ x) (hi : x < 9223372036854775808) :
    ofWord u = x := by
  show u.toBitVec.toInt = x
  rw [BitVec.toInt_eq_toNat_bmod]
  show ((u.toNat : Int)).bmod 18446744073709551616 = x
  rw [Int.bmod_def]
  split <;> omega

end JPEG2000.WideWord
