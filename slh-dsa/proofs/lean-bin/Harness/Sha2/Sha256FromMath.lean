/-
The arithmetic behind sha256_from's two loops: the blocks of the padded message split into the
whole blocks of msg and the one or two blocks of the padded tail buffer.
-/
import Harness.Sha2.Sha256FromBase
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF256

/-- The padded tail the code builds on the heap: the bytes after the last whole block, 0x80, the
zeros and the 8-byte bit length. -/
def padTail (pre : Nat) (msg : List (BitVec 8)) : List (BitVec 8) :=
  msg.drop (64 * (msg.length / 64)) ++ [0x80#8] ++
    List.replicate ((119 - (msg.drop (64 * (msg.length / 64))).length) % 64) 0#8 ++
    Spec.toByte (8 * (msg.length + pre)) 8

theorem blockAt_drop (p : List (BitVec 8)) (q j : Nat) :
    Spec.SHA256.blockAt p (q + j) = Spec.SHA256.blockAt (p.drop (64 * q)) j := by
  simp only [Spec.SHA256.blockAt, List.drop_drop, Nat.mul_add, Nat.add_comm]

theorem foldB_add (st : List (BitVec 32)) (p : List (BitVec 8)) (q : Nat) :
    ∀ j, foldB st p (q + j) = foldB (foldB st p q) (p.drop (64 * q)) j
  | 0 => by simp [foldB]
  | j + 1 => by
    rw [← Nat.add_assoc, foldB_succ, foldB_succ, foldB_add st p q j, blockAt_drop]

theorem blockAt_append (a b : List (BitVec 8)) (k : Nat) (h : 64 * k + 64 ≤ a.length) :
    Spec.SHA256.blockAt (a ++ b) k = Spec.SHA256.blockAt a k := by
  simp only [Spec.SHA256.blockAt]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem foldB_prefix (st : List (BitVec 32)) (a b : List (BitVec 8)) :
    ∀ q, 64 * q ≤ a.length → foldB st (a ++ b) q = foldB st a q
  | 0, _ => by simp [foldB]
  | q + 1, h => by
    rw [foldB_succ, foldB_succ, foldB_prefix st a b q (by omega), blockAt_append a b q (by omega)]

theorem padTail_length (pre : Nat) (msg : List (BitVec 8)) :
    (padTail pre msg).length % 64 = 0 ∧ 64 ≤ (padTail pre msg).length ∧
      (padTail pre msg).length ≤ 128 := by
  simp only [padTail, List.length_append, List.length_drop, List.length_cons, List.length_nil,
    List.length_replicate, Spec.toByte]
  have := Nat.div_add_mod msg.length 64
  have := Nat.mod_lt msg.length (show 64 > 0 by decide)
  simp only [List.length_map, List.length_range]
  omega

theorem sha256From_split (st : List (BitVec 32)) (pre : Nat) (msg : List (BitVec 8)) :
    digest (foldB (foldB st msg (msg.length / 64)) (padTail pre msg)
      ((padTail pre msg).length / 64)) = sha256From st pre msg := by
  have hq : 64 * (msg.length / 64) ≤ msg.length := Nat.mul_div_le _ _
  have hdrop : (padFrom pre msg).drop (64 * (msg.length / 64)) = padTail pre msg := by
    have hm : msg.length % 64 = (msg.drop (64 * (msg.length / 64))).length := by
      rw [List.length_drop]; have := Nat.div_add_mod msg.length 64; omega
    simp only [padFrom, padTail, List.append_assoc]
    rw [List.drop_append_of_le_length hq, hm, Nat.add_comm pre]
  have hlen : (padFrom pre msg).length = 64 * (msg.length / 64) + (padTail pre msg).length := by
    have : msg.length ≤ (padFrom pre msg).length := by
      simp only [padFrom, List.length_append]; omega
    rw [← hdrop, List.length_drop]; omega
  have hdiv : (padFrom pre msg).length / 64 =
      msg.length / 64 + (padTail pre msg).length / 64 := by
    rw [hlen, Nat.mul_add_div (by decide)]
  have hpre : foldB st (padFrom pre msg) (msg.length / 64) = foldB st msg (msg.length / 64) := by
    simp only [padFrom, List.append_assoc]
    exact foldB_prefix st msg _ _ hq
  simp only [sha256From]
  rw [hdiv, foldB_add, hpre, hdrop]

end Harness.Sha2.SF256
