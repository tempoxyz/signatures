/-
Shared pieces for `slhdsa::sha256::schedule` (`0x219a68`): the 64-word schedule array as word cells
with holes (`cellsO`), its bytes (`enc32`), and the bit facts tying the code's `rev`/`ror` terms to
FIPS 180-4's big-endian words and `σ0`/`σ1`.
-/
import Harness.Sha2.SchedCode
import Harness.MemOps
import Harness.Keep
import Harness.Shake.Adrs
import Spec.Sha256
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Sched

arm64_proof_prelude

/-! ## Bytes of a word array -/

/-- Little-endian bytes of a `[u32]`. -/
def enc32 (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap unpack32

@[simp] theorem enc32_length (ws : List (BitVec 32)) : (enc32 ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [enc32, List.flatMap_cons, List.length_append, unpack32_length, List.length_cons]
    rw [enc32] at ih; omega

/-- Word cells `p + 4k ↦₃₂ w` from index `k` on; `none` is a hole. -/
def cellsO (p : BitVec 64) : Nat → List (Option (BitVec 32)) → SepProp
  | _, [] => SepProp.emp
  | k, none :: l => cellsO p (k + 1) l
  | k, some w :: l => ((p + BitVec.ofNat 64 (4 * k)) ↦₃₂ w) ∗ cellsO p (k + 1) l

theorem cellsO_focus (p : BitVec 64) : ∀ (l : List (Option (BitVec 32))) (k j : Nat) (w : BitVec 32),
    l[j]? = some (some w) →
    cellsO p k l = (((p + BitVec.ofNat 64 (4 * (k + j))) ↦₃₂ w) ∗ cellsO p k (l.set j none))
  | [], _, _, _, h => by simp at h
  | x :: l, k, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [cellsO, List.set_cons_zero, Nat.add_zero]
  | x :: l, k, j + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := cellsO_focus p l (k + 1) j w h
    rw [show k + 1 + j = k + (j + 1) by omega] at ih
    cases x with
    | none => simp only [cellsO, List.set_cons_succ]; exact ih
    | some v => simp only [cellsO, List.set_cons_succ]; rw [ih, sepConj_left_comm]

theorem cellsO_enc32 (p : BitVec 64) : ∀ (ws : List (BitVec 32)) (k : Nat),
    cellsO p k (ws.map some) = ((p + BitVec.ofNat 64 (4 * k)) ↦ₛ enc32 ws)
  | [], k => by simp [cellsO, enc32, pointsToBytes_nil]
  | w :: ws, k => by
    simp only [List.map_cons, cellsO, enc32, List.flatMap_cons]
    rw [pointsToBytes_append, unpack32_length, ← pointsTo32_eq_pointsToBytes]
    rw [cellsO_enc32 p ws (k + 1), enc32]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem enc32_replicate_zero (n : Nat) : enc32 (List.replicate n 0#32) = List.replicate (4 * n) 0#8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, enc32, List.flatMap_cons, ← enc32, ih,
      show 4 * (n + 1) = 4 + 4 * n by omega, List.replicate_add]
    rfl

/-! ## Bit facts -/

/-- One message word: the code's `rev` of four little-endian loaded bytes is the big-endian word. -/
theorem be_word (a b c d : BitVec 8) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 c <<< 16) |||
      BitVec.zeroExtend 32 d <<< 24 ||| (BitVec.zeroExtend 32 a ||| BitVec.zeroExtend 32 b <<< 8)))) =
    a ++ b ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, Harness.Adrs.rev32_64_getLsbD, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem ror7 (b : BitVec 32) : BitVec.setWidth 32 ((b ++ b) >>> 7) = b.rotateRight 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem ror17 (b : BitVec 32) : BitVec.setWidth 32 ((b ++ b) >>> 17) = b.rotateRight 17 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight]
  iterate 32 (rcases i with _ | i; · simp)
  omega

/-- The word the loop stores is FIPS 180-4's `W_t`. -/
theorem sched_word (a b c d : BitVec 32) :
    (BitVec.setWidth 32 ((b ++ b) >>> 7) ^^^ b.rotateRight 18 ^^^ b >>> 3) + (a + c) +
      (BitVec.setWidth 32 ((d ++ d) >>> 17) ^^^ d.rotateRight 19 ^^^ d >>> 10) =
    Spec.SHA256.ssig1 d + c + Spec.SHA256.ssig0 b + a := by
  rw [ror7, ror17]
  simp only [Spec.SHA256.ssig0, Spec.SHA256.ssig1]
  ac_rfl

end Harness.Sha2.Sched
