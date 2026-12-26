/-
The checksum digits of \`wots_digits\`: \`rev\` then \`ubfx\`/\`lsr\` of \`acc << 4\` read three nibbles.
-/
import Harness.Shake.WDigBase
open Arm64

namespace Harness.Shake.WDig

theorem rev32_64_bit (v : BitVec 64) (i : Nat) :
    (Arm64.rev32_64 v).getLsbD i =
      if i < 8 then v.getLsbD (24 + i)
      else if i < 16 then v.getLsbD (8 + i)
      else if i < 24 then v.getLsbD (i - 8)
      else if i < 32 then v.getLsbD (i - 24)
      else if i < 40 then v.getLsbD (24 + i)
      else if i < 48 then v.getLsbD (8 + i)
      else if i < 56 then v.getLsbD (i - 8)
      else if i < 64 then v.getLsbD (i - 24)
      else false := by
  by_cases hlt : i < 64
  · simp only [Arm64.rev32_64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    iterate 64 (
      rcases i with _ | i
      · simp)
    omega
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ i), show ¬(i < 8) by omega,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
      show ¬(i < 40) by omega, show ¬(i < 48) by omega, show ¬(i < 56) by omega, hlt]

/-- \`rev w20, (acc << 4)\` as the binary forms it. -/
abbrev revT (v : BitVec 64) : BitVec 64 :=
  BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v) <<< 4)))))

theorem revA_bv (v : BitVec 64) :
    BitVec.setWidth 32 (revT v >>> 20 &&& 15#64) = BitVec.setWidth 32 (v >>> 8 &&& 15#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revT, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    rev32_64_bit, BitVec.getLsbD_shiftLeft]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem revB_bv (v : BitVec 64) :
    BitVec.setWidth 32 (revT v >>> 16 &&& 15#64) = BitVec.setWidth 32 (v >>> 4 &&& 15#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revT, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    rev32_64_bit, BitVec.getLsbD_shiftLeft]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem revC_bv (v : BitVec 64) :
    BitVec.setWidth 32 (revT v >>> 28) = BitVec.setWidth 32 (v &&& 15#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revT, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    rev32_64_bit, BitVec.getLsbD_shiftLeft]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem nib_shr (C k : Nat) (hC : C < 2 ^ 12) (hk : k ≤ 8) :
    BitVec.setWidth 32 (BitVec.ofNat 64 C >>> k &&& 15#64) =
      BitVec.ofNat 32 (((16 * C) >>> (k + 4)) % 16) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, h15, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (show C < 18446744073709551616 by omega), Nat.pow_succ, Nat.pow_succ,
    Nat.pow_succ, Nat.pow_succ, show 16 * C = C * (2 * 2 * 2 * 2) by omega, ← Nat.mul_assoc,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [Nat.mul_div_mul_right _ _ (by omega), Nat.mul_div_mul_right _ _ (by omega),
    Nat.mul_div_mul_right _ _ (by omega), Nat.mul_div_mul_right _ _ (by omega)]
  all_goals omega

theorem nib_lo (C : Nat) (hC : C < 2 ^ 12) :
    BitVec.setWidth 32 (BitVec.ofNat 64 C &&& 15#64) = BitVec.ofNat 32 (((16 * C) >>> 4) % 16) := by
  have := nib_shr C 0 hC (by omega)
  simpa using this

/-- The three checksum digits as the binary stores them. -/
theorem revA (C : Nat) (hC : C < 2 ^ 12) :
    BitVec.setWidth 32 (revT (BitVec.ofNat 64 C) >>> 20 &&& 15#64) =
      BitVec.ofNat 32 (((16 * C) >>> 12) % 16) := by
  rw [revA_bv, nib_shr C 8 hC (by omega)]

theorem revB (C : Nat) (hC : C < 2 ^ 12) :
    BitVec.setWidth 32 (revT (BitVec.ofNat 64 C) >>> 16 &&& 15#64) =
      BitVec.ofNat 32 (((16 * C) >>> 8) % 16) := by
  rw [revB_bv, nib_shr C 4 hC (by omega)]

theorem revC (C : Nat) (hC : C < 2 ^ 12) :
    BitVec.setWidth 32 (revT (BitVec.ofNat 64 C) >>> 28) =
      BitVec.ofNat 32 (((16 * C) >>> 4) % 16) := by
  rw [revC_bv, nib_lo C hC]

end Harness.Shake.WDig
