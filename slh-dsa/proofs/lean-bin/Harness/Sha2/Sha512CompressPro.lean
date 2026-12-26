/-
`compress_portable`'s prologue: registers saved, frame opened, the schedule tail zeroed by `memset`.
-/
import Harness.Sha2.Sha512CompressLoadsChain
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem pro (hms : MemsetOk) (s : State) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (z c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 len)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 off)
    (hnext : ∀ s1 : State, s1.pc = 0x220e18#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 1376#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len →
      s1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off →
      s1.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 2#5) →
      KeepRegs [24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 1376#64 + 800#64) ↦ₛ List.replicate 512 0#8) ∗ ((s.sp - 1376#64) ↦₆₄ 0#64) ∗
         ((s.sp - 1376#64 + 1312#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 1376#64 + 1320#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 1376#64 + 1328#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 1376#64 + 1336#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 1376#64 + 1344#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 1376#64 + 1352#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 1376#64 + 1360#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 1376#64 + 1368#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 1376#64 + 800#64) 512 ∗ ((s.sp - 1376#64) ↦₆₄ z) ∗
       ((s.sp - 1376#64 + 1312#64) ↦₆₄ c0) ∗ ((s.sp - 1376#64 + 1320#64) ↦₆₄ c1) ∗
       ((s.sp - 1376#64 + 1328#64) ↦₆₄ c2) ∗ ((s.sp - 1376#64 + 1336#64) ↦₆₄ c3) ∗
       ((s.sp - 1376#64 + 1344#64) ↦₆₄ c4) ∗ ((s.sp - 1376#64 + 1352#64) ↦₆₄ c5) ∗
       ((s.sp - 1376#64 + 1360#64) ↦₆₄ c6) ∗ ((s.sp - 1376#64 + 1368#64) ↦₆₄ c7) ∗ F) post := by
  have hcode := c512_hasCode
  have u128 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 128#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 19
  refine call_memset hms _ (s.sp - 1376#64 + 800#64) 0#8 512 (by decide) _ 0x220e18#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KeepRegs.of_calleeSaved (rs := [24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs
  obtain ⟨c19, c20, c21, c22, c23, _⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c22]; simp [wp_norm]
  · rw [c23]; simp [wp_norm]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

end Harness.Sha2.C512
