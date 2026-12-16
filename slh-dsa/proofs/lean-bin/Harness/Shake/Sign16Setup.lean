/-
`slh_sign_internal_with::<Shake, 16>`: the hypertree loop setup (`0x22a770` to `0x22a794`): the
layer counter, the leaf index, the tree-index mask and the loop's pointer registers.
-/
import Harness.Shake.Sign16Code
import Harness.Shake.Xpk16Load
open Arm64 ProofLib KeccakBin KeccakBin.Round

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the setup keeps. -/
abbrev KSU : List (BitVec 5) := [22#5, 24#5, 26#5, 28#5]

set_option maxHeartbeats 8000000 in
theorem lsetup (s : State) (z0 z1 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a770#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a794#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 23#5) = 0#64 → s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 19#5) = s.sp + 448#64 → s'.readReg64 (.gpr 20#5) = s.sp + 176#64 →
      s'.readReg64 (.gpr 21#5) = s.sp + 400#64 →
      s'.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 Reg.fp = s.readReg64 Reg.fp →
      KeepRegsV KSU s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ (s.readReg64 Reg.fp &&& 0x3f#64)) ∗
         ((s.sp + 32#64) ↦₆₄ ~~~(s.readReg64 (.gpr 21#5))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ z0) ∗ ((s.sp + 32#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp [wp_norm]
  · simp only [KSU, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- `0x22abc0`: `b 0x22abd0` after the `xmss_pk_from_sig` call. -/
theorem lbr (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22abc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22abd0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 Reg.fp = s.readReg64 Reg.fp →
      (∀ r : BitVec 5, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign16_hasCode
  wp_sym_steps 1
  exact hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (fun r => by simp [wp_norm]) (by simp [wp_norm])

end Harness.Shake.Sign16
