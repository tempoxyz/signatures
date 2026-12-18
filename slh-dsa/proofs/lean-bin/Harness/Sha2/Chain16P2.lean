import Harness.Sha2.Chain16Round
import Harness.MemOps
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- The schedule copied to the round buffer, the state words loaded. -/
theorem p2 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hbs : bs.length = 256)
    (a b c d e f g h : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218aa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x218ad8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 10#5) = 0#64 → RegsC s' (a, b, c, d, e, f, g, h) →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 a → s'.readReg64 (.gpr 30#5) = BitVec.setWidth 64 b →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 c → s'.readReg64 (.gpr 7#5) = BitVec.setWidth 64 d →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 0xc0#64) ↦ₛ bs) ∗ ((s.sp + 0x1c0#64) ↦ₛ bs) ∗
         ((s.sp + 0x3c#64) ↦₃₂ b) ∗ ((s.sp + 0x40#64) ↦₃₂ c) ∗ ((s.sp + 0x44#64) ↦₃₂ d) ∗
         ((s.sp + 0x48#64) ↦₃₂ a) ∗ ((s.sp + 0x4c#64) ↦₃₂ h) ∗ ((s.sp + 0x50#64) ↦₃₂ g) ∗
         ((s.sp + 0x54#64) ↦₃₂ f) ∗ ((s.sp + 0x58#64) ↦₃₂ e) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 0xc0#64) 256 ∗ ((s.sp + 0x1c0#64) ↦ₛ bs) ∗
         ((s.sp + 0x3c#64) ↦₃₂ b) ∗ ((s.sp + 0x40#64) ↦₃₂ c) ∗ ((s.sp + 0x44#64) ↦₃₂ d) ∗
         ((s.sp + 0x48#64) ↦₃₂ a) ∗ ((s.sp + 0x4c#64) ↦₃₂ h) ∗ ((s.sp + 0x50#64) ↦₃₂ g) ∗
         ((s.sp + 0x54#64) ↦₃₂ f) ∗ ((s.sp + 0x58#64) ↦₃₂ e) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 4
  rw [show memRegion (s.sp + 0xc0#64) 256 = memRegion (s.sp + 0xc0#64) bs.length by rw [hbs]]
  refine call_memcpy hmc _ (s.sp + 192#64) (s.sp + 448#64) bs (by omega) _ 0x218ab0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  wp_sym_steps 10
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun1, hsp1]
  all_goals first
    | (unfold State.spAligned at *; simpa [wp_norm] using hal1)
    | (unfold RegsC; simp [wp_norm])
    | (refine ⟨fun r hr => ?_, ?_, ?_⟩
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
         rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at * <;> simp [*]
       · simp [wp_norm] at cfp ⊢; exact cfp
       · simp [wp_norm] at cv ⊢; exact cv)

end Harness.Sha2.Chain16
