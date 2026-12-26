import Harness.Shake.Fpk16Tree
namespace Harness.Shake.Sign16

theorem xr_val (d j : Nat) (hd : d < 2 ^ 32) (hj : j < 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d) >>>
      ((BitVec.setWidth 32 (BitVec.ofNat 64 j)).toNat % 32)) ^^^ 4294967297#64) =
    BitVec.ofNat 32 (d / 2 ^ j ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.xor_mod_two_pow]
  have h1 : d % 2 ^ 64 % 2 ^ 32 = d := by omega
  have h2 : j % 2 ^ 64 % 2 ^ 32 % 32 = j := by omega
  rw [h1, h2]
  have h3 : d / 2 ^ j < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd
  rw [Nat.mod_eq_of_lt (a := d / 2 ^ j) (by omega), Nat.mod_eq_of_lt (a := d / 2 ^ j) h3]

theorem div_xor_lt (d j r : Nat) (hr : 0 < r) (hd : d < 2 ^ (j + r)) : d / 2 ^ j ^^^ 1 < 2 ^ r := by
  have h1 : d / 2 ^ j < 2 ^ r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.add_comm]; exact hd
  exact Nat.xor_lt_two_pow h1 (Nat.one_lt_two_pow (by omega))

theorem idx_lt (i d j r : Nat) (hr : 0 < r) (hd : d < 2 ^ (j + r)) (hI : (i + 1) * 2 ^ (j + r) ≤ 2 ^ 32) :
    i * 2 ^ r + (d / 2 ^ j ^^^ 1) < 2 ^ 32 ∧ i * 2 ^ r < 2 ^ 32 := by
  have h1 := div_xor_lt d j r hr hd
  have h2 : (i + 1) * 2 ^ r ≤ (i + 1) * 2 ^ (j + r) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.succ_mul] at h2
  omega

end Harness.Shake.Sign16
