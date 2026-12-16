/-
thash_values::<16>'s prologue, 0x2190c0 to the return from memset at 0x219100: the frame opened,
the callee-saved registers stored, out saved at sp + 8 and the buffer sp + 38 .. sp + 656 zeroed.
-/
import Harness.Sha2.ThashVals16Code
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pro (hms : MemsetOk) (s : State) (out seed a bp q : BitVec 64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2190c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = seed)
    (hx2 : s.readReg64 (.gpr 2#5) = a) (hx3 : s.readReg64 (.gpr 3#5) = bp)
    (hnext : ∀ s1 : State, s1.pc = 0x219100#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 1008#64 → s1.readReg64 (.gpr 20#5) = seed →
      s1.readReg64 (.gpr 21#5) = bp → s1.readReg64 (.gpr 22#5) = a →
      s1.readReg64 (.gpr 23#5) = s.sp - 1008#64 + 16#64 →
      calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 1008#64 + 38#64) ↦ₛ List.replicate 618 0#8) ∗
         ((s.sp - 1008#64 + 8#64) ↦₆₄ out) ∗
         ((s.sp - 1008#64 + 912#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 1008#64 + 920#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 1008#64 + 928#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ((s.sp - 1008#64 + 936#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 1008#64 + 944#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 1008#64 + 952#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 1008#64 + 960#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 1008#64 + 968#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 1008#64 + 976#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 1008#64 + 984#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 1008#64 + 992#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 1008#64 + 1000#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 1008#64 + 38#64) 618 ∗
         ((s.sp - 1008#64 + 8#64) ↦₆₄ q) ∗
         ((s.sp - 1008#64 + 912#64) ↦₆₄ d0) ∗
         ((s.sp - 1008#64 + 920#64) ↦₆₄ d1) ∗
         ((s.sp - 1008#64 + 928#64) ↦₆₄ d2) ∗
         ((s.sp - 1008#64 + 936#64) ↦₆₄ d3) ∗
         ((s.sp - 1008#64 + 944#64) ↦₆₄ d4) ∗
         ((s.sp - 1008#64 + 952#64) ↦₆₄ d5) ∗
         ((s.sp - 1008#64 + 960#64) ↦₆₄ d6) ∗
         ((s.sp - 1008#64 + 968#64) ↦₆₄ d7) ∗
         ((s.sp - 1008#64 + 976#64) ↦₆₄ d8) ∗
         ((s.sp - 1008#64 + 984#64) ↦₆₄ d9) ∗
         ((s.sp - 1008#64 + 992#64) ↦₆₄ d10) ∗
         ((s.sp - 1008#64 + 1000#64) ↦₆₄ d11) ∗
         F) post := by
  have hcode := tv_hasCode
  subst hx0 hx1 hx2 hx3
  wp_sym_steps 16
  refine call_memset hms _ (s.sp - 1008#64 + 38#64) 0#8 618 (by decide) _ 0x219100#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine hnext sf hpcf hrunf half hspf c20 c21 c22 ?_ cv
  rw [c23]; bv_omega

end Harness.Sha2.ThashVals16
