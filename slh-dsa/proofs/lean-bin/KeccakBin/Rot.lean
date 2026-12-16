/-
Rotation normal form for 64-bit lanes: push `rotateLeft` through `^^^`, `&&&`, `~~~`, merge
nested rotations, and read the stepper's `setWidth 64 ((x ++ x) >>> r)` as a rotation.
Every lemma here is an ordinary kernel-checked proof (no SAT or native evaluation).
-/
import ProofLib

namespace KeccakBin.Rot

/-- Rotation by a residue mod 64, so composed rotations normalize by `Nat` arithmetic. -/
def rotl (x : BitVec 64) (n : Nat) : BitVec 64 := x.rotateLeft (n % 64)

theorem rotl_xor (x y : BitVec 64) (n : Nat) : rotl (x ^^^ y) n = rotl x n ^^^ rotl y n := by
  ext i hi
  simp only [rotl, BitVec.getElem_xor, BitVec.getElem_rotateLeft hi]
  split <;> rfl

theorem rotl_and (x y : BitVec 64) (n : Nat) : rotl (x &&& y) n = rotl x n &&& rotl y n := by
  ext i hi
  simp only [rotl, BitVec.getElem_and, BitVec.getElem_rotateLeft hi]
  split <;> rfl

theorem rotl_not (x : BitVec 64) (n : Nat) : rotl (~~~x) n = ~~~(rotl x n) := by
  ext i hi
  simp only [rotl, BitVec.getElem_not, BitVec.getElem_rotateLeft hi]
  split <;> rfl

theorem rotl_rotl' (x : BitVec 64) (m n : Nat) : rotl (rotl x m) n = rotl x (m + n) := by
  ext i hi
  simp only [rotl, BitVec.getElem_rotateLeft hi]
  have hm := Nat.mod_lt m (show 0 < 64 by decide)
  have hn := Nat.mod_lt n (show 0 < 64 by decide)
  repeat' split
  all_goals first
    | (simp only [BitVec.getElem_rotateLeft]; repeat' split) | skip
  all_goals first | (congr 1; omega) | (exfalso; omega)

theorem rotl_mod (x : BitVec 64) (n : Nat) : rotl x (n % 64) = rotl x n := by
  simp [rotl]

theorem rotl_rotl (x : BitVec 64) (m n : Nat) : rotl (rotl x m) n = rotl x ((m + n) % 64) := by
  rw [rotl_mod, rotl_rotl']

theorem rotateLeft_eq_rotl (x : BitVec 64) (n : Nat) : x.rotateLeft n = rotl x n := by
  simp [rotl, BitVec.rotateLeft_mod_eq_rotateLeft]

theorem rotateRight_eq_rotl (x : BitVec 64) (n : Nat) :
    x.rotateRight n = rotl x ((64 - n % 64) % 64) := by
  rw [← BitVec.rotateRight_mod_eq_rotateRight]
  have hn := Nat.mod_lt n (show 0 < 64 by decide)
  rcases Nat.eq_zero_or_pos (n % 64) with h0 | hpos
  · rw [h0]
    ext i hi
    simp only [rotl, BitVec.getElem_rotateLeft hi]
    simp [BitVec.rotateRight, BitVec.rotateRightAux]
  · rw [ProofLib.rotateRight64_eq_rotateLeft64 x (n % 64) (64 - n % 64) hn (by omega) (by omega) (by omega)]
    simp [rotl, Nat.mod_eq_of_lt (show 64 - n % 64 < 64 by omega)]

theorem rotl_zero (x : BitVec 64) : rotl x 0 = x := by
  ext i hi
  simp only [rotl, BitVec.getElem_rotateLeft hi]
  split
  · exfalso; omega
  · congr 1

/-- The stepper's rendering of `ror`/`extr` with equal sources. -/
theorem setWidth_append_ushiftRight (x : BitVec 64) (r : Nat) (hr : r < 64) :
    BitVec.setWidth 64 ((x ++ x) >>> r) = rotl x (64 - r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · rw [show (64 - 0) = 64 from rfl, rotl, show 64 % 64 = 0 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi]
  · rw [ProofLib.setWidth64_append_ushiftRight_eq_rotateLeft x r (64 - r) (by omega) (by omega)]
    simp only [rotl, Nat.mod_eq_of_lt (show 64 - r < 64 by omega)]

theorem xor_left_comm (x y z : BitVec 64) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

/-- Push rotations to the leaves (merging nested rotations), then close by AC of `^^^`/`&&&`. -/
macro "lane_norm" : tactic => `(tactic| (
  try simp (config := { decide := true }) only [setWidth_append_ushiftRight, rotateLeft_eq_rotl,
    rotateRight_eq_rotl, rotl_xor, rotl_and, rotl_not, rotl_rotl, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMod, rotl_zero]
  ac_rfl))

end KeccakBin.Rot
