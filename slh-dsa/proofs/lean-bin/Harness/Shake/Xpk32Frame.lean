/-
`xmss_pk_from_sig::<32>`'s frame: the epilogue (`0x231b60`), the copy of the root to `out`
(`0x231b50`), and the transition from the outer loop to the climb (`0x2318cc` to `0x231b10`).
-/
import Harness.Shake.Xpk32Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (Saved TreeTyp)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem saved_eq (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 816#64) ↦₆₄ x29) ∗ ((sp + 824#64) ↦₆₄ x30) ∗ ((sp + 832#64) ↦₆₄ x28) ∗
       ((sp + 840#64) ↦₆₄ x27) ∗ ((sp + 848#64) ↦₆₄ x26) ∗ ((sp + 856#64) ↦₆₄ x25) ∗
       ((sp + 864#64) ↦₆₄ x24) ∗ ((sp + 872#64) ↦₆₄ x23) ∗ ((sp + 880#64) ↦₆₄ x22) ∗
       ((sp + 888#64) ↦₆₄ x21) ∗ ((sp + 896#64) ↦₆₄ x20) ∗ ((sp + 904#64) ↦₆₄ x19)) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 912#64 - 96#64 = sp + 816#64 from by bv_omega,
    show sp + 912#64 - 88#64 = sp + 824#64 from by bv_omega,
    show sp + 912#64 - 80#64 = sp + 832#64 from by bv_omega,
    show sp + 912#64 - 72#64 = sp + 840#64 from by bv_omega,
    show sp + 912#64 - 64#64 = sp + 848#64 from by bv_omega,
    show sp + 912#64 - 56#64 = sp + 856#64 from by bv_omega,
    show sp + 912#64 - 48#64 = sp + 864#64 from by bv_omega,
    show sp + 912#64 - 40#64 = sp + 872#64 from by bv_omega,
    show sp + 912#64 - 32#64 = sp + 880#64 from by bv_omega,
    show sp + 912#64 - 24#64 = sp + 888#64 from by bv_omega,
    show sp + 912#64 - 16#64 = sp + 896#64 from by bv_omega,
    show sp + 912#64 - 8#64 = sp + 904#64 from by bv_omega]

/-- The epilogue: close the 912-byte frame, restore, return. -/
theorem pepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231b60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 912#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk32_hasCode
  have hS := saved_eq s.sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- `0x231b50`: the root copied to `out = [sp + 8]`, then the epilogue. -/
theorem xexit (hmc : MemcpyOk) (s : State) (out : BitVec 64) (node : List (BitVec 8))
    (hnode : node.length = 32) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231b50#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 912#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((out ↦ₛ node) ∗ ((s.sp + 784#64) ↦ₛ node) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗ F))) :
    SepWP Harness.Text.textProg x30 s
      (memRegion out 32 ∗ ((s.sp + 784#64) ↦ₛ node) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗
       Saved (s.sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 4
  rw [← hnode]
  refine call_memcpy hmc _ out (s.sp + 784#64) node (by omega)
    (((s.sp + 8#64) ↦₆₄ out) ∗ Saved (s.sp + 912#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)
    0x231b60#64 x30 post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (pepi sf x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    ((out ↦ₛ node) ∗ ((sf.sp + 784#64) ↦ₛ node) ∗ ((sf.sp + 8#64) ↦₆₄ out) ∗ F) post hpcf hrunf half ?_)
  · ac_rfl
  intro s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev
  rw [hspf] at hsp' ⊢
  exact hnext s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (ev.trans cv)

set_option maxHeartbeats 16000000 in
/-- `0x2318cc` to the climb loop: `finish` of the public-key sponge into the node, then the
climb's registers. -/
theorem pmid (hmc : MemcpyOk) (s : State) (L : Sponge.Lanes) (hL : L.length = 25) (k : Nat)
    (hk : k < 136) (sigp : BitVec 64) (hp siglen : Nat) (hp0 : 0 < hp) (hhp : hp < 2 ^ 32)
    (hsl1 : 2176 ≤ siglen) (hsl : siglen < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2318cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = s.sp + 304#64)
    (hnext : ∀ s' : State, s'.pc = 0x231b10#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = 2#64 → s'.readReg64 (.gpr 20#5) = 0#64 →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 29#5) = s.sp + 576#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((siglen - 2144) / 32) →
      s'.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (2144 + 32 * 0) →
      KeepRegsV [21#5, 22#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 784#64) ↦ₛ Sponge.finishRef L k 32) ∗ memRegion (s.sp + 96#64) 208 ∗
         memRegion (s.sp + 576#64) 208 ∗ ((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 784#64) 32 ∗ ((s.sp + 96#64) ↦₆₄* L) ∗
       ((s.sp + 96#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗ memRegion (s.sp + 576#64) 208 ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (pnode hmc s L hL k hk
    (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
     ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F)
    target post hpc hrun hal hx27 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  rw [← hsp1]
  refine sepWP_of_pre_eq ?_ (xinit s1 sigp hp siglen hp0 hhp hsl1 hsl
    (((s1.sp + 784#64) ↦ₛ Sponge.finishRef L k 32) ∗ memRegion (s1.sp + 96#64) 208 ∗
     memRegion (s1.sp + 576#64) 208 ∗ rc ∗ stackFrameAt s1.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 e19 e20 e25 e28 e29 e24 e23 hk2
  rw [hsp1]
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp1) e19 e20 e25 e28
    (by rw [e29, hsp1]) e24 e23 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h <;> subst h
  · exact (hk2.1 21#5 (by decide)).trans (hk1.1 21#5 (by decide))
  · exact (hk2.1 22#5 (by decide)).trans (hk1.1 22#5 (by decide))
  · exact (hk2.1 26#5 (by decide)).trans (hk1.1 26#5 (by decide))

end Harness.Shake.Xpk32
