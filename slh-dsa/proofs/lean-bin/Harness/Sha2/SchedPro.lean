/-
`sched`'s prologue (registers saved, frame opened, `W[16..64]` zeroed by `memset`) and
epilogue (the 256-byte array copied out by `memcpy`, registers restored, return).
-/
import Harness.Sha2.SchedLoads
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Sched

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- Entry to the return from `memset`. -/
theorem pro (hms : MemsetOk) (s : State) (c0 c1 c2 c3 c4 c5 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219a68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x219a9c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 304#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 1#5) →
      KeepRegs [23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 304#64 + 64#64) ↦ₛ List.replicate 192 0#8) ∗
         ((s.sp - 304#64 + 256#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 304#64 + 264#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 304#64 + 272#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 304#64 + 280#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 304#64 + 288#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 304#64 + 296#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 304#64 + 64#64) 192 ∗
       ((s.sp - 304#64 + 256#64) ↦₆₄ c0) ∗ ((s.sp - 304#64 + 264#64) ↦₆₄ c1) ∗
       ((s.sp - 304#64 + 272#64) ↦₆₄ c2) ∗ ((s.sp - 304#64 + 280#64) ↦₆₄ c3) ∗
       ((s.sp - 304#64 + 288#64) ↦₆₄ c4) ∗ ((s.sp - 304#64 + 296#64) ↦₆₄ c5) ∗ F) post := by
  have hcode := sched_hasCode
  wp_sym_steps 13
  refine call_memset hms _ (s.sp - 304#64 + 64#64) 0#8 192 (by decide) _ 0x219a9c#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KeepRegs.of_calleeSaved (rs := [23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs
  obtain ⟨c19, c20, c21, c22, _⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c22]; simp [wp_norm]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

set_option maxHeartbeats 8000000 in
/-- From the loop exit: the array copied to `out`, the registers restored, the return. -/
theorem epi (hmc : MemcpyOk) (s : State) (b out : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 256)
    (v29 v30 v22 v21 v20 v19 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219e6c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 304#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 Reg.fp = v29 → KeepRegsV [23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ bs) ∗ (b ↦ₛ bs) ∗
         ((b + 256#64) ↦₆₄ v29) ∗ ((b + 264#64) ↦₆₄ v30) ∗ ((b + 272#64) ↦₆₄ v22) ∗
         ((b + 280#64) ↦₆₄ v21) ∗ ((b + 288#64) ↦₆₄ v20) ∗ ((b + 296#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 256 ∗ (b ↦ₛ bs) ∗
       ((b + 256#64) ↦₆₄ v29) ∗ ((b + 264#64) ↦₆₄ v30) ∗ ((b + 272#64) ↦₆₄ v22) ∗
       ((b + 280#64) ↦₆₄ v21) ∗ ((b + 288#64) ↦₆₄ v20) ∗ ((b + 296#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := sched_hasCode
  subst hsp
  wp_sym_steps 4
  rw [show memRegion out 256 = memRegion out bs.length by rw [hbs]]
  refine call_memcpy hmc _ out s.sp bs (by omega) _ 0x219e7c#64 target post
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
  simp only [wp_norm] at hsp1
  wp_sym_steps 5
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun1]
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at * <;> simp [*]
  · simp [wp_norm] at cv ⊢; exact cv

end Harness.Sha2.Sched
