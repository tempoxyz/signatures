import ArmSailProofs.Lanes
import ArmSailProofs.Basic

/-! Sail SHA-512 helper functions (`ROR`, `SHAchoose`, `SHAmajority`) in `Raw` form. -/

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem ROR64 (x : BitVec 64) (s : Nat) (h0 : 0 < s) (hs : s < 64) :
    ROR x s = rotr64 x s := by
  rw [ROR_eq x s h0 hs, rotr64, Nat.mod_eq_of_lt hs]

theorem choose_sail (x y z : BitVec 64) :
    (x &&& y) ^^^ (~~~x &&& z) = shaChoose64 x y z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shaChoose64, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem maj_sail (a b c : BitVec 64) :
    (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) = shaMajority64 c b a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shaMajority64, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem maj_sail' (a b c : BitVec 64) :
    (a &&& b) ^^^ (a &&& c) ^^^ (c &&& b) = shaMajority64 a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [shaMajority64, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem shr_hi (v : BitVec 128) (k : Nat) (hk : 0 < k) (hk' : k < 64) :
    (0#k ++ Sail.BitVec.extractLsb v 127 (64 + k) : BitVec (k + (127 - (64 + k) + 1))) =
      BitVec.cast (by omega) (getLane v 64 1 >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, getLane, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i < 127 - (64 + k) + 1
  · have h1 : k + i < 64 := by omega
    have h2 : 64 + k + i = 1 * 64 + (k + i) := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (k + i < 64) := by omega
    simp [h, h1]

end ArmSailProofs
