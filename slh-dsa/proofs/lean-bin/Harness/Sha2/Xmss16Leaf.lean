/-
The leaf case of `xmss_node_with::<Sha2, 16>` (`z = 0`, 0x218ccc): the WOTS+ public key of key
pair `i` under a `WOTS_HASH` address.
-/
import Harness.Sha2.Xmss16Calls
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Xmss16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem leaf (hw : subroutine_ok Harness.Text.textProg 0x219e98#64 wotsSpec)
    (s : State) (sk pk : List (BitVec 8)) (hsk : sk.length = 16)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218ccc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x218ce8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KX s s' →
      SepWP Harness.Text.textProg target s'
        ((s.readReg64 (.gpr 0#5) ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32)
            (s.readReg64 (.gpr 5#5)) 0 ((s.readReg64 (.gpr 2#5)).truncate 32)) ∗
         Ad (s.sp + 32#64) ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) 0#32
           ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 ∗
         ((s.readReg64 (.gpr 4#5) + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
         RoX ∗ stackFrameAt s.sp wotsFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 0#5)) 16 ∗ Ad (s.sp + 32#64) o1 o0 o2 o3 o4 o5 ∗
       ((s.readReg64 (.gpr 4#5) + 64#64) ↦ₛ enc32 (seedSt pk)) ∗ (s.readReg64 (.gpr 1#5) ↦ₛ sk) ∗
       RoX ∗ stackFrameAt s.sp wotsFrame ∗ F) post := by
  have hcode := xmss_hasCode
  simp only [Ad]
  wp_sym_steps 7
  refine sepWP_of_pre_eq ?_ (call_wots hw _ (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 1#5))
    (s.readReg64 (.gpr 4#5)) (s.sp + 32#64) sk pk ((s.readReg64 (.gpr 6#5)).truncate 32)
    (s.readReg64 (.gpr 5#5)) 0#32 ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 hsk
    (TreeTyp ∗ PairLen ∗ F) 0x218ce8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, Ad, RoX]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  have hk := keep_cs hcs1
  refine sepWP_of_pre_eq ?_ (hnext s1 hpc1 hrun1 hal1 (by simpa [wp_norm] using hsp1) ?_)
  · simp only [xmssS, RoX]
    ac_rfl
  · refine KeepRegs.trans ?_ hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Xmss16
