/-!
# Powers of two in one machine word (Plan.md §6; T.800 B.5–B.7, E.1, G.1)

Compiled `2 ^ k` on `Nat` and `Int` allocates GMP integers, whatever the size of the result.
The geometry of a tile-component takes several such powers, and an image may declare millions of
tile-components that hold one sample or none (task 9.16). `pow2` shifts one `UInt64` instead;
`pow2_eq` proves it equal to `2 ^ k`, and the `@[csimp]` theorems next to the geometry and sample
range definitions use it.
-/

namespace JPEG2000

/-- `2 ^ k`, by a machine shift when the result is below `2 ^ 63`. -/
def pow2 (k : Nat) : Nat :=
  if k < 63 then ((1 : UInt64) <<< k.toUInt64).toNat else 2 ^ k

/-- `pow2` is the power. -/
theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := by
  unfold pow2
  split
  · rename_i h
    have lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have e : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))
    rw [UInt64.toNat_shiftLeft, e, Nat.mod_eq_of_lt (by omega : k < 64)]
    rw [show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt lt]
  · rfl

/-- `2 ^ k` as an integer. -/
def pow2I (k : Nat) : Int := Int.ofNat (pow2 k)

/-- `pow2I` is the power. -/
theorem pow2I_eq (k : Nat) : pow2I k = (2 : Int) ^ k := by
  unfold pow2I
  rw [pow2_eq]
  exact Int.natCast_pow 2 k

end JPEG2000
