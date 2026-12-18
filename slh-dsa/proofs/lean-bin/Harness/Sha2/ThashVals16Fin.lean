/-
thash_values::<16> after the block loop (0x2195b4): the big-endian bytes of the first four
state words to out (read back from sp+8), the callee-saved registers restored, the return.
-/
import Harness.Sha2.ThashVals16Code
import Harness.Sha2.Sha256FromFin
import Harness.Sha2.ThashPair16Fin
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.ThashVals16

arm64_proof_prelude

set_option maxHeartbeats 64000000 in
/-- After the block loop, on the expanded cells: each out byte is the specified byte of a
state word, the callee-saved registers restored and the frame popped. -/
theorem fin (s : State) (S out : BitVec 64) (t0 t1 t2 t3 : BitVec 32)
    (o0 o1 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2195b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 t0)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 t1)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 t2)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 t3)
    (hnext : ∀ (s' : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8),
      d0 = t0.extractLsb' 24 8 → d1 = t0.extractLsb' 16 8 → d2 = t0.extractLsb' 8 8 → d3 = t0.extractLsb' 0 8 → d4 = t1.extractLsb' 24 8 → d5 = t1.extractLsb' 16 8 → d6 = t1.extractLsb' 8 8 → d7 = t1.extractLsb' 0 8 → d8 = t2.extractLsb' 24 8 → d9 = t2.extractLsb' 16 8 → d10 = t2.extractLsb' 8 8 → d11 = t2.extractLsb' 0 8 → d12 = t3.extractLsb' 24 8 → d13 = t3.extractLsb' 16 8 → d14 = t3.extractLsb' 8 8 → d15 = t3.extractLsb' 0 8 →
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 1008#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 8#64) ↦₆₄ out) ∗ (out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15) ∗
       ((S + 912#64) ↦₆₄ v29) ∗ ((S + 920#64) ↦₆₄ v30) ∗ ((S + 928#64) ↦₆₄ v28) ∗
       ((S + 936#64) ↦₆₄ v27) ∗ ((S + 944#64) ↦₆₄ v26) ∗ ((S + 952#64) ↦₆₄ v25) ∗
       ((S + 960#64) ↦₆₄ v24) ∗ ((S + 968#64) ↦₆₄ v23) ∗ ((S + 976#64) ↦₆₄ v22) ∗
       ((S + 984#64) ↦₆₄ v21) ∗ ((S + 992#64) ↦₆₄ v20) ∗ ((S + 1000#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 8#64) ↦₆₄ out) ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗
       ((S + 912#64) ↦₆₄ v29) ∗ ((S + 920#64) ↦₆₄ v30) ∗ ((S + 928#64) ↦₆₄ v28) ∗
       ((S + 936#64) ↦₆₄ v27) ∗ ((S + 944#64) ↦₆₄ v26) ∗ ((S + 952#64) ↦₆₄ v25) ∗
       ((S + 960#64) ↦₆₄ v24) ∗ ((S + 968#64) ↦₆₄ v23) ∗ ((S + 976#64) ↦₆₄ v22) ∗
       ((S + 984#64) ↦₆₄ v21) ∗ ((S + 992#64) ↦₆₄ v20) ∗ ((S + 1000#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := tv_hasCode
  subst hsp
  rw [Harness.Shake.Thash32.tword out o0, Harness.Shake.Thash32.tword (out + 8#64) o1]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 44
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  all_goals try simp only [db0, db8, db16, db24]
  all_goals try (simp [wp_norm]; done)

end Harness.Sha2.ThashVals16
