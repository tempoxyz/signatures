/-
Register arithmetic of `fors_pk_from_sig::<32>`: the 32-byte block offsets `32·x` and their
bounds-check values.
-/
import Harness.Shake.Fpk16Arith

namespace Harness.Shake.Fpk32

theorem shl5_val (x : Nat) (h : 32 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< 5 = BitVec.ofNat 64 (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

theorem bfi_val (x : Nat) (h : 32 * x + 31 < 2 ^ 64) :
    31#64 ||| (BitVec.ofNat 64 x &&& 576460752303423487#64) <<< 5 = BitVec.ofNat 64 (32 * x + 31) := by
  have h1 : BitVec.ofNat 64 x &&& 576460752303423487#64 = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 576460752303423487 % 2 ^ 64 = 2 ^ 59 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1, shl5_val x (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 32 * x) (by omega), Nat.mod_eq_of_lt (a := 32 * x + 31) (by omega),
    show 31 % 2 ^ 64 = 31 from rfl, Nat.or_comm,
    show 32 * x = x <<< 5 from by rw [Nat.shiftLeft_eq]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 31 < 2 ^ 5)]

end Harness.Shake.Fpk32
