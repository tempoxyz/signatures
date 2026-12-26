/-
Arithmetic facts for `slh_verify_with::<Shake, 16>`: `toInt` one byte at a time, the tree index
as a shift pair, the leaf mask, and the FIPS 205 sizes of a valid `n = 16` parameter set.
-/
import Spec.SlhDsa
import Harness.Shake.Vfy16Code
open Arm64 ProofLib

namespace Harness.Shake.Vfy16

theorem toInt_snoc (xs : List (BitVec 8)) (b : BitVec 8) :
    Spec.toInt (xs ++ [b]) = 256 * Spec.toInt xs + b.toNat := by
  simp [Spec.toInt, List.foldl_append]

theorem take_drop_succ (l : List (BitVec 8)) (s j : Nat) (h : s + j < l.length) :
    (l.drop s).take (j + 1) = (l.drop s).take j ++ [l[s + j]] := by
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]; rfl

/-- One byte shifted into the 64-bit accumulator. -/
theorem acc_step (l : List (BitVec 8)) (s j : Nat) (h : s + j < l.length) :
    (Spec.toInt ((l.drop s).take j) % 2 ^ 64 * 256 + l[s + j].toNat) % 2 ^ 64 =
      Spec.toInt ((l.drop s).take (j + 1)) % 2 ^ 64 := by
  rw [take_drop_succ l s j h, toInt_snoc]
  omega

theorem z32 (x : Nat) (h : x < 2 ^ 32) : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_ofNat]; omega

theorem mulN (x y : Nat) (h : x * y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

theorem addN (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem add1 (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) :=
  addN i 1

theorem w32_of (x : Nat) (h : x < 2 ^ 32) : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem w64_of32 (x : Nat) (h : x < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem bneN (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (a b : BitVec 64) :
    (if (BitVec.ofNat 64 x != BitVec.ofNat 64 y) = true then a else b) = (if x = y then b else a) := by
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := by
      intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    simp [h, this]

theorem beqN (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (a b : BitVec 64) :
    (if (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = true then a else b) = (if x = y then a else b) := by
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := by
      intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    simp [h, this]

end Harness.Shake.Vfy16
