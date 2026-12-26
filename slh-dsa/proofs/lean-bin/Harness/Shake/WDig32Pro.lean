/-
`wots_digits::<32>`'s prologue (`0x22600c` to the loop at `0x226070`): open the 112-byte frame,
save `x19..x24, x30`, and start the digit `Vec` empty.
-/
import Harness.Shake.WDig32Code
import Harness.Shake.WDigBase
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.WDig

namespace Harness.Shake.WDig32

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem pro (s : State) (out msgp : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22600c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hnext : ∀ s' : State, s'.pc = 0x226070#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 112#64 → s'.readReg64 (.gpr 8#5) = 4#64 → s'.readReg64 (.gpr 19#5) = out →
      s'.readReg64 (.gpr 22#5) = 0#64 → s'.readReg64 (.gpr 20#5) = msgp →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 23#5) = 0#64 →
      s'.readReg64 (.gpr 24#5) = 0#64 → KeepRegs [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp - 112#64 + 24#64) ↦₆₄ 0#64) ∗ ((s.sp - 112#64 + 32#64) ↦₆₄ 4#64) ∗
          ((s.sp - 112#64 + 40#64) ↦₆₄ 0#64) ∗ ((s.sp - 112#64 + 48#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
          ((s.sp - 112#64 + 64#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
          ((s.sp - 112#64 + 72#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
          ((s.sp - 112#64 + 80#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
          ((s.sp - 112#64 + 88#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
          ((s.sp - 112#64 + 96#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
          ((s.sp - 112#64 + 104#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 112#64 + 24#64) ↦₆₄ a0) ∗ ((s.sp - 112#64 + 32#64) ↦₆₄ a1) ∗
        ((s.sp - 112#64 + 40#64) ↦₆₄ a2) ∗ ((s.sp - 112#64 + 48#64) ↦₆₄ a3) ∗
        ((s.sp - 112#64 + 64#64) ↦₆₄ a4) ∗ ((s.sp - 112#64 + 72#64) ↦₆₄ a5) ∗
        ((s.sp - 112#64 + 80#64) ↦₆₄ a6) ∗ ((s.sp - 112#64 + 88#64) ↦₆₄ a7) ∗
        ((s.sp - 112#64 + 96#64) ↦₆₄ a8) ∗ ((s.sp - 112#64 + 104#64) ↦₆₄ a9) ∗ F) post := by
  have hcode := wdig32_hasCode
  wp_sym_steps 14
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.WDig32
