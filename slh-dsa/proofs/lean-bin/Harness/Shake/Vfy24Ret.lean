/-
`slh_verify_with::<Shake, 24>`'s final compare: `memcmp(sp + 0x80, sp + 0x30, 24)` at `0x2330c4`,
`x0 = 1` exactly when it returns `0`, and the epilogue at `0x232d8c`.
-/
import Harness.Shake.Vfy24Pro
import Harness.Shake.VfyMemcmp
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Sponge.Finish
  Harness.Shake.VfyGen
open Harness.Shake.Vfy16 (saved272)

namespace Harness.Shake.Vfy24

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- `0x2330c4`: `memcmp(sp + 0x80, sp + 0x30, 24)`, `x0 = 1` exactly when it returns `0`, and
the epilogue. -/
theorem vcmp (hmc : MemcmpOk) (s : State) (node root : List (BitVec 8)) (hnode : node.length = 24)
    (hroot : root.length = 24) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2330c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) = (if node = root then 1#64 else 0#64) →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 128#64) ↦ₛ node) ∗ ((s.sp + 48#64) ↦ₛ root) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 128#64) ↦ₛ node) ∗ ((s.sp + 48#64) ↦ₛ root) ∗ F) post := by
  have hcode := vfy24_hasCode
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcmp hmc _ (s.sp + 128#64) (s.sp + 48#64) node root
    (by rw [hnode]; decide) (by rw [hnode, hroot])
    (Saved (s.sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) 0x2330d4#64 x30 post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcs hr
  wp_sym_steps 3
  have hs : sf.sp = s.sp := by rw [hspf]; simp [wp_norm]
  have hres : (if (BitVec.setWidth 32 (sf.readReg64 (Reg.gpr 0#5)) != 0#32) = true then 0#64 else 1#64) =
      (if node = root then 1#64 else 0#64) := by
    rw [BitVec.truncate_eq_setWidth] at hr
    by_cases hq : node = root
    · simp [hr.mpr hq, hq]
    · have : BitVec.setWidth 32 (sf.readReg64 (.gpr 0#5)) ≠ 0#32 := fun e => hq (hr.mp e)
      simp [this, hq]
  rw [hres]
  refine sepWP_of_pre_eq ?_ (vepi _ x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    (((s.sp + 128#64) ↦ₛ node) ∗ ((s.sp + 48#64) ↦ₛ root) ∗ F) post (by simp [wp_norm])
    (by simp [wp_norm, hrunf]) (by unfold State.spAligned at *; simpa [wp_norm] using half) ?_)
  · simp only [wp_norm, hs]; ac_rfl
  intro s' h1 h2 h3 h0 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 hv
  refine cast (congrArg (post _) (by simp only [wp_norm, hs])) (hnext s' h1 h2
    (by rw [h3]; simp [wp_norm, hs]) (by rw [h0]; simp [wp_norm]) h19 h20 h21 h22 h23 h24 h25 h26
    h27 h28 h29 ?_)
  rw [hv]; simp only [wp_norm]; rw [hcs.2.2.2.2.2.2.2.2.2.2.2]; simp [wp_norm]

end Harness.Shake.Vfy24
