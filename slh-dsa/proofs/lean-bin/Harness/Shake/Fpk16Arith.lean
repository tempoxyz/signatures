/-
Register arithmetic of `fors_pk_from_sig::<16>`'s tree loop: the leaf index `d + (i << a)` and
the secret-key offset `16·i·(a+1)` with its bounds-check value.
-/
import Harness.Shake.Fpk16Base

namespace Harness.Shake.Fpk16

theorem amt : ∀ a < 24,
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&&
      133143986207#64)).toNat % 32 = a := by
  decide

theorem leaf_val (d : BitVec 32) (i a : Nat) (ha : a < 24) (hi : i < 2 ^ 32)
    (h : d.toNat + i * 2 ^ a < 2 ^ 32) :
    d + BitVec.setWidth 32 (BitVec.ofNat 64 i) <<<
        ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&&
          133143986207#64)).toNat % 32) =
      BitVec.ofNat 32 (d.toNat + i * 2 ^ a) := by
  rw [amt a ha]
  apply BitVec.eq_of_toNat_eq
  have h1 : i * 2 ^ a < 2 ^ 32 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h]

theorem mul_val (i b : Nat) (h : i * b < 2 ^ 64) :
    BitVec.ofNat 64 i * BitVec.ofNat 64 b = BitVec.ofNat 64 (i * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem shl4_val (x : Nat) (h : 16 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< 4 = BitVec.ofNat 64 (16 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

theorem bfi_val (x : Nat) (h : 16 * x + 15 < 2 ^ 64) :
    15#64 ||| (BitVec.ofNat 64 x &&& 1152921504606846975#64) <<< 4 = BitVec.ofNat 64 (16 * x + 15) := by
  have h1 : BitVec.ofNat 64 x &&& 1152921504606846975#64 = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 1152921504606846975 % 2 ^ 64 = 2 ^ 60 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1, shl4_val x (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 16 * x) (by omega), Nat.mod_eq_of_lt (a := 16 * x + 15) (by omega),
    show 15 % 2 ^ 64 = 15 from rfl, Nat.or_comm,
    show 16 * x = x <<< 4 from by rw [Nat.shiftLeft_eq]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 15 < 2 ^ 4)]

end Harness.Shake.Fpk16
