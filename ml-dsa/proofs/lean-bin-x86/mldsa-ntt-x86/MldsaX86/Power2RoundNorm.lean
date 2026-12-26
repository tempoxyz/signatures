/-
Automated Janus symbolic-execution binary correctness proofs for:
7. mldsa_power2round (40 bytes, 13 instructions, FIPS 204 Algorithm 35 Power2Round)
8. mldsa_norm_reaches (17 bytes, 7 instructions, constant-time infinity-norm predicate)

Both are proved mechanically using `janus64_run` (zero manual instruction decoding or stepping).
-/
import MldsaX86.Code
import MldsaX86.Spec
import MldsaX86.Helpers
import Janus.Amd64.Tactic

namespace MldsaX86
open Janus Janus.Amd64 Janus.Amd64.Tactic

private theorem bv32_not_add_eq (x b : BitVec 32) : ~~~x + b = b - 1#32 - x := by
  have h1 : ~~~x = -x - 1#32 := by
    have hn : -x = ~~~x + 1#32 := BitVec.neg_eq_not_add x
    rw [hn, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (1#32 + -1#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
  rw [h1]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem bv32_add_neg_upper (x b : BitVec 32) :
    x + b + 4286586878#32 = x - (8380417#32 - b + 1#32) := by
  have hc : (4286586878#32 : BitVec 32) = -(8380417#32 + 1#32) := by
    apply BitVec.eq_of_toNat_eq; rfl
  rw [hc]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem bv32_and_mask_eq_shr_shl (a : BitVec 32) :
    a &&& 4294959104#32 = (a >>> 13) <<< 13 := by
  have hm : (4294959104#32 : BitVec 32) = (BitVec.allOnes 32) <<< 13 := by
    apply BitVec.eq_of_toNat_eq; rfl
  rw [hm]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.getElem_allOnes]
  by_cases h13 : i < 13
  · simp [h13]
  · have heq : 13 + (i - 13) = i := by omega
    simp only [h13, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    rw [heq, BitVec.getLsbD_eq_getElem hi]

/-- 8. Headline binary correctness theorem for `mldsa_norm_reaches` via `janus64_run`. -/
theorem mldsa_norm_reaches_correct (s0 : State) (x bound : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_normReaches)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hb : (s0.regs 6).setWidth 32 = bound)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).setWidth 32 = normReachesSpec x bound ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := Janus.Arm64.Memory.accessible_bound _ hSPacc
  janus64_run
  refine ⟨?_, ?_, ?_⟩
  · unfold normReachesSpec q
    simp only [setWidth_32_setWidth_64, setWidth_32_add_64, hx, hb]
    rw [BitVec.and_comm, bv32_not_add_eq, bv32_add_neg_upper]
  · simp [BitVec.ofNat_add]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 7. Headline binary correctness theorem for `mldsa_power2round` via `janus64_run`. -/
theorem mldsa_power2round_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_power2round)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = power2RoundSpec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := Janus.Arm64.Memory.accessible_bound _ hSPacc
  janus64_run
  refine ⟨?_, ?_, ?_⟩
  · unfold power2RoundSpec q
    simp only [setWidth_32_setWidth_64, setWidth_32_add_64, hx,
      show (4095#64).setWidth 32 = 4095#32 from rfl,
      bv32_and_mask_eq_shr_shl]
    rw [BitVec.or_comm]
    congr 2
    rw [BitVec.add_comm]
  · simp [BitVec.ofNat_add]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MldsaX86
