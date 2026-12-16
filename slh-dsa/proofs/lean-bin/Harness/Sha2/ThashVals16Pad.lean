/-
thash_values::<16>, 0x219498 to 0x2194c8: the seed state loaded into the working registers and the
SHA-256 padding (0x80 and the 16-bit length 0x1430 big-endian) stored to the buffer.
-/
import Harness.Sha2.ThashVals16Blk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem pad (s : State) (S seed : BitVec 64) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 32) (z0 : BitVec 8)
    (z1 : BitVec 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219498#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx20 : s.readReg64 (.gpr 20#5) = seed)
    (hnext : ∀ s' : State, s'.pc = 0x2194c8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * 0) →
      s'.readReg64 (.gpr 19#5) = 0x200708#64 → s'.readReg64 (.gpr 28#5) = S + 656#64 →
      StV s' [h0, h1, h2, h3, h4, h5, h6, h7] → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((seed + 64#64) ↦₃₂ h0) ∗ ((seed + 68#64) ↦₃₂ h1) ∗ ((seed + 72#64) ↦₃₂ h2) ∗
         ((seed + 76#64) ↦₃₂ h3) ∗ ((seed + 80#64) ↦₃₂ h4) ∗ ((seed + 84#64) ↦₃₂ h5) ∗
         ((seed + 88#64) ↦₃₂ h6) ∗ ((seed + 92#64) ↦₃₂ h7) ∗
         ((S + 598#64) ↦₈ 0x80#8) ∗ ((S + 654#64) ↦₁₆ 0x3014#16) ∗ F) post) :
    SepWP Harness.Text.textProg target s
        (((seed + 64#64) ↦₃₂ h0) ∗ ((seed + 68#64) ↦₃₂ h1) ∗ ((seed + 72#64) ↦₃₂ h2) ∗
         ((seed + 76#64) ↦₃₂ h3) ∗ ((seed + 80#64) ↦₃₂ h4) ∗ ((seed + 84#64) ↦₃₂ h5) ∗
         ((seed + 88#64) ↦₃₂ h6) ∗ ((seed + 92#64) ↦₃₂ h7) ∗
         ((S + 598#64) ↦₈ z0) ∗ ((S + 654#64) ↦₁₆ z1) ∗ F) post := by
  have hcode := tv_hasCode
  subst hsp hx20
  wp_sym_steps 12
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [StV_lit]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.ThashVals16
