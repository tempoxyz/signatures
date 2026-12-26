/-
sha512_from's prologue: the frame opened, the registers saved, the state copied to sp+0x40.
-/
import Harness.Sha2.Sha512FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

theorem call_memcpy_n (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (n : Nat) (hn : bs.length = n) (hn64 : n < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 n)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst n ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hn
  exact call_memcpy hmc s dst src bs hn64 F ret target post hpc hrun hal hlr hx0 hx1 hx2 hnext

set_option maxHeartbeats 8000000 in
/-- Entry to the return from memcpy. -/
theorem pro (hmc : MemcpyOk) (s : State) (stp : BitVec 64) (st : List (BitVec 64)) (hst : st.length = 8)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221860#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = stp)
    (hnext : ∀ s1 : State, s1.pc = 0x221894#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 272#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 3#5) →
      KeepRegs [23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 272#64 + 64#64) ↦ₛ enc64 st) ∗ (stp ↦ₛ enc64 st) ∗
         ((s.sp - 272#64 + 192#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 272#64 + 200#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 272#64 + 208#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 272#64 + 216#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 272#64 + 224#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 272#64 + 232#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 272#64 + 240#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 272#64 + 248#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 272#64 + 256#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 272#64 + 264#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 272#64 + 64#64) 64 ∗ (stp ↦ₛ enc64 st) ∗
       ((s.sp - 272#64 + 192#64) ↦₆₄ c0) ∗ ((s.sp - 272#64 + 200#64) ↦₆₄ c1) ∗
       ((s.sp - 272#64 + 208#64) ↦₆₄ c2) ∗ ((s.sp - 272#64 + 216#64) ↦₆₄ c3) ∗
       ((s.sp - 272#64 + 224#64) ↦₆₄ c4) ∗ ((s.sp - 272#64 + 232#64) ↦₆₄ c5) ∗
       ((s.sp - 272#64 + 240#64) ↦₆₄ c6) ∗ ((s.sp - 272#64 + 248#64) ↦₆₄ c7) ∗
       ((s.sp - 272#64 + 256#64) ↦₆₄ c8) ∗ ((s.sp - 272#64 + 264#64) ↦₆₄ c9) ∗ F) post := by
  have hcode := sf_hasCode
  wp_sym_steps 13
  refine call_memcpy_n hmc _ (s.sp - 272#64 + 64#64) stp (enc64 st) 64 (enc64_len8 st hst)
    (by decide) _ 0x221894#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx1]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c22]; simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [c23]; simp [wp_norm]
      · rw [c24]; simp [wp_norm]
      · rw [c25]; simp [wp_norm]
      · rw [c26]; simp [wp_norm]
      · rw [c27]; simp [wp_norm]
      · rw [c28]; simp [wp_norm]
    · rw [cfp]; simp [wp_norm]
    · rw [cv]; simp [wp_norm]

end Harness.Sha2.SF
