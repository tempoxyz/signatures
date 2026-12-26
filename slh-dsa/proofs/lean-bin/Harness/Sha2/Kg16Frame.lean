/-
`slh_keygen_internal_with::<Sha2, 16>` (0x229e64)'s straight-line pieces: the prologue up to the
`seed_ctx` call, the argument setup of the `xmss_node` call, the six 16-byte `memcpy` calls that
assemble `SK` and `PK`, and the epilogue.
-/
import Harness.Sha2.Kg16Code
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SeedCtx16Spec
import Harness.Keep
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Kg16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- The seven registers the prologue saves, below the entry `sp` (`sp - 56` is padding). -/
def Saved7 (sp x19 x20 x21 x22 x23 x24 x30 : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 48#64) ↦₆₄ x24) ∗ ((sp - 40#64) ↦₆₄ x23) ∗
  ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗ ((sp - 16#64) ↦₆₄ x20) ∗
  ((sp - 8#64) ↦₆₄ x19)

/-- What the prologue leaves alone. -/
abbrev KP : List (BitVec 5) := [25#5, 26#5, 27#5, 28#5]

/-- What a call leaves alone. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

theorem keep_cs {a b : State} (h : CalleeSavedPreserved a b) : KeepRegs KC a b :=
  KeepRegs.of_calleeSaved (by decide) h

set_option maxHeartbeats 16000000 in
/-- `0x229e64` to the call of `seed_ctx`: save, open the 192-byte frame, `x0 = sp`,
`x1 = PK.seed`. -/
theorem kpro (s : State) (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229e64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x216568#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 192#64 → s1.readReg64 .lr = 0x229ea0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 192#64 → s1.readReg64 (.gpr 1#5) = 0x1244662#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 22#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      (s1.readReg64 (.gpr 23#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 24#5) = 0x1244652#64 → KeepRegs KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved7 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 64#64) ↦₆₄ w0) ∗ ((s.sp - 48#64) ↦₆₄ w1) ∗ ((s.sp - 40#64) ↦₆₄ w2) ∗
       ((s.sp - 32#64) ↦₆₄ w3) ∗ ((s.sp - 24#64) ↦₆₄ w4) ∗ ((s.sp - 16#64) ↦₆₄ w5) ∗
       ((s.sp - 8#64) ↦₆₄ w6) ∗ F) post := by
  have hcode := kg_hasCode
  wp_sym_steps 15
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved7, sepConj_assoc]
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x229ea0` to the call of `xmss_node`: `x0 = sp + 0x70`, `x1 = x21`, `w2 = 0`, `w3 = w22`,
`x4 = sp`, `x5 = 0`, `w6 = w23`. -/
theorem kmid (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ea0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x218c14#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x229ec0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 0x70#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 21#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 22#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 23#5)).truncate 32 →
      KeepRegs KC s s1 → SepWP Harness.Text.textProg target s1 F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := kg_hasCode
  wp_sym_steps 8
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
  simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

theorem saved192 (sp x19 x20 x21 x22 x23 x24 x30 : BitVec 64) :
    Saved7 (sp + 192#64) x19 x20 x21 x22 x23 x24 x30 =
      (((sp + 128#64) ↦₆₄ x30) ∗ ((sp + 144#64) ↦₆₄ x24) ∗ ((sp + 152#64) ↦₆₄ x23) ∗
       ((sp + 160#64) ↦₆₄ x22) ∗ ((sp + 168#64) ↦₆₄ x21) ∗ ((sp + 176#64) ↦₆₄ x20) ∗
       ((sp + 184#64) ↦₆₄ x19)) := by
  simp only [Saved7]
  rw [show sp + 192#64 - 64#64 = sp + 128#64 from by bv_omega,
    show sp + 192#64 - 48#64 = sp + 144#64 from by bv_omega,
    show sp + 192#64 - 40#64 = sp + 152#64 from by bv_omega,
    show sp + 192#64 - 32#64 = sp + 160#64 from by bv_omega,
    show sp + 192#64 - 24#64 = sp + 168#64 from by bv_omega,
    show sp + 192#64 - 16#64 = sp + 176#64 from by bv_omega,
    show sp + 192#64 - 8#64 = sp + 184#64 from by bv_omega]

/-- The epilogue at `0x229f20`: restore, close the frame, return. -/
theorem kepi (s : State) (x19 x20 x21 x22 x23 x24 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229f20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 192#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 → KeepRegs KP s s' →
      post s' (Saved7 (s.sp + 192#64) x19 x20 x21 x22 x23 x24 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved7 (s.sp + 192#64) x19 x20 x21 x22 x23 x24 x30 ∗ F) post := by
  have hcode := kg_hasCode
  rw [saved192]
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved192]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
  simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]

set_option maxHeartbeats 4000000 in
/-- `0x229ec0`: `memcpy((s.readReg64 (.gpr 20#5)), (s.readReg64 (.gpr 21#5)), 16)`. -/
theorem cp1 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ec0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x229ed0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) bs (by omega) F 0x229ed0#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

set_option maxHeartbeats 4000000 in
/-- `0x229ed0`: `memcpy((s.readReg64 (.gpr 20#5) + 16#64), (s.readReg64 (.gpr 24#5)), 16)`. -/
theorem cp2 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ed0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 16#64 = dst) (hs : s.readReg64 (.gpr 24#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x229ee0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 16#64) (s.readReg64 (.gpr 24#5)) bs (by omega) F 0x229ee0#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

set_option maxHeartbeats 4000000 in
/-- `0x229ee0`: `memcpy((s.readReg64 (.gpr 20#5) + 32#64), (s.readReg64 (.gpr 24#5) + 16#64), 16)`. -/
theorem cp3 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ee0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 32#64 = dst) (hs : s.readReg64 (.gpr 24#5) + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x229ef0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 32#64) (s.readReg64 (.gpr 24#5) + 16#64) bs (by omega) F 0x229ef0#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

set_option maxHeartbeats 4000000 in
/-- `0x229ef0`: `memcpy((s.readReg64 (.gpr 20#5) + 48#64), (s.sp + 112#64), 16)`. -/
theorem cp4 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ef0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 48#64 = dst) (hs : s.sp + 112#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x229f00#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 48#64) (s.sp + 112#64) bs (by omega) F 0x229f00#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

set_option maxHeartbeats 4000000 in
/-- `0x229f00`: `memcpy((s.readReg64 (.gpr 19#5)), (s.readReg64 (.gpr 24#5) + 16#64), 16)`. -/
theorem cp5 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229f00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) = dst) (hs : s.readReg64 (.gpr 24#5) + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x229f10#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 24#5) + 16#64) bs (by omega) F 0x229f10#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

set_option maxHeartbeats 4000000 in
/-- `0x229f10`: `memcpy((s.readReg64 (.gpr 19#5) + 16#64), (s.sp + 112#64), 16)`. -/
theorem cp6 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229f10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) + 16#64 = dst) (hs : s.sp + 112#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x229f20#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs KC s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5) + 16#64) (s.sp + 112#64) bs (by omega) F 0x229f20#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf
    (keep_cs ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩)

end Harness.Sha2.Kg16
