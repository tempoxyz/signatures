/-
`xmss_pk_from_sig::<16>`'s outer-loop head (`0x22c738` to `0x22c7f4`): the bounds check, the
signature chunk's sixteen bytes into `sp + 368`, and the digit into `x29`.
-/
import Harness.Shake.Xpk16Code
import Harness.Shake.Thash16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round

namespace Harness.Shake.Xpk16

arm64_proof_prelude

/-- The word the code assembles from eight loaded bytes. -/
abbrev pk8 (d0 d1 d2 d3 d4 d5 d6 d7 : BitVec 8) : BitVec 64 :=
  BitVec.zeroExtend 64 d2 <<< 16 ||| BitVec.zeroExtend 64 d3 <<< 24 |||
      (BitVec.zeroExtend 64 d0 ||| BitVec.zeroExtend 64 d1 <<< 8) |||
    BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.zeroExtend 64 d6 <<< 16) ||| BitVec.zeroExtend 32 d7 <<< 24 |||
          (BitVec.zeroExtend 32 d4 ||| BitVec.zeroExtend 32 d5 <<< 8)) <<< 32

set_option maxHeartbeats 4000000 in
theorem unpack_pk8 (d0 d1 d2 d3 d4 d5 d6 d7 : BitVec 8) :
    unpack64 (pk8 d0 d1 d2 d3 d4 d5 d6 d7) = [d0, d1, d2, d3, d4, d5, d6, d7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [pk8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth, hj, decide_true, Bool.true_and]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals first
      | omega
      | simp [BitVec.getLsbD_of_ge]

theorem pair_bytes (a : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8) :
    ((a ↦₆₄ pk8 d0 d1 d2 d3 d4 d5 d6 d7) ∗ ((a + 8#64) ↦₆₄ pk8 d8 d9 d10 d11 d12 d13 d14 d15)) =
      (a ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes, unpack_pk8, unpack_pk8,
    show [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] =
      [d0, d1, d2, d3, d4, d5, d6, d7] ++ [d8, d9, d10, d11, d12, d13, d14, d15] from rfl,
    pointsToBytes_append]
  rfl

/-- The registers the load leaves alone. -/
abbrev KD : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22c738` to the chain loop (`0x22c7f8`) or, for digit 15, straight to the copy (`0x22c930`). -/
theorem sload (s : State) (sigp dp z0 z1 : BitVec 64) (i lim d : Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8)
    (hi : i < lim) (hlim : lim < 2 ^ 32) (hd : d < 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c738#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hnext : ∀ s' : State, s'.pc = (if 14 < d then 0x22c930#64 else 0x22c7f8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d → KeepRegsV KD s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗
         ((s.sp + 368#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗
         ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((sigp + BitVec.ofNat 64 i <<< 4) ↦ₛ
           [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗ ((s.sp + 368#64) ↦₆₄ z0) ∗ ((s.sp + 376#64) ↦₆₄ z1) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((sigp + BitVec.ofNat 64 i <<< 4) ↦ₛ
         [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗ F) post := by
  have hcode := xpk16_hasCode
  have hne : (BitVec.ofNat 64 i == BitVec.ofNat 64 lim) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  have hne2 : (BitVec.ofNat 64 i == 0x100000000#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  have hult : (14#32).ult (BitVec.ofNat 32 d) = decide (14 < d) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]; congr 1; simp; omega
  rw [Thash16.bytes16]
  wp_sym_steps 48
  try rw [hult]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← pair_bytes, Thash16.bytes16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : 14 < d <;> simp [wp_norm, h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xpk16
