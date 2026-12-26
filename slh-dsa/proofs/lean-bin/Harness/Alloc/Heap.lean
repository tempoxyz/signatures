/-
The harness's bump arena (`HEAP`, `0x244638`, 16 MiB) and the arithmetic of a 4-aligned
allocation from it.
-/
import Harness.MemOps
open Arm64 ProofLib

namespace Harness.Alloc

/-- The arena: the offset cell just past it and the free tail. -/
abbrev HeapAt (off : Nat) : SepProp :=
  (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off)

/-- `off` rounded up to a multiple of 4. -/
abbrev r4 (off : Nat) : Nat := (off + 3) / 4 * 4

theorem nat_and_mask4 (n : Nat) (h : n < 2 ^ 64) :
    n &&& 18446744073709551612 = n / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hK : (18446744073709551612 : Nat) = (2 ^ 62 - 1) <<< 2 := by decide
  have hD : n / 4 * 4 = (n >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_and, hK, hD, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : 2 ≤ i
  · rw [show 2 + (i - 2) = i by omega]
    by_cases h64 : i < 64
    · simp [hi, show i - 2 < 62 by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

/-- The aligned pointer `finish_grow` computes: `(HEAP + 4 + off - 1) & -4`. -/
theorem align4 (x : BitVec 64) (hx : x.toNat < 2 ^ 64) :
    x &&& 18446744073709551612#64 = BitVec.ofNat 64 (x.toNat / 4 * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 18446744073709551612 % 2 ^ 64 = 18446744073709551612 from rfl, nat_and_mask4 _ hx]
  have : x.toNat / 4 * 4 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

theorem heap_ptr (off : Nat) (h : off < 2 ^ 32) :
    (BitVec.ofNat 64 (0x244638 + 4 + off - 1)).toNat / 4 * 4 = 0x244638 + r4 off := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold r4; omega

end Harness.Alloc
