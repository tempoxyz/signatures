/-
`wots_pk_gen` (0x219e98)'s straight-line pieces: the prologue to the `sk_blocks` call, the
argument setup of the `chain_blocks_portable` and `thash_values` calls (with the `WOTS_PK`
address it builds at `sp + 0x10c0`), the epilogue, and call wrappers for the three callees.
-/
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Wots16Code
import Harness.Sha2.Chain16Spec
import Harness.Sha2.ThashVals16Spec
import Harness.Keep
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Sha2.Wots16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- The five registers the prologue saves, below the entry `sp` (`sp - 40` is padding). -/
def Saved5 (sp x29 x30 x21 x20 x19 : BitVec 64) : SepProp :=
  ((sp - 48#64) ↦₆₄ x29) ∗ ((sp - 32#64) ↦₆₄ x30) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

/-- What the routine's own code leaves alone. -/
abbrev KW : List (BitVec 5) := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- What a call leaves alone. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

theorem keep_cs {a b : State} (h : CalleeSavedPreserved a b) : KeepRegs KC a b :=
  KeepRegs.of_calleeSaved (by decide) h

set_option maxHeartbeats 16000000 in
/-- `0x219e98` to the call of `sk_blocks`. -/
theorem wpro (s : State) (w0 w1 w2 w3 w4 w5 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219e98#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x217f2c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 4368#64 → s1.readReg64 .lr = 0x219ec0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 4368#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 0#5) → KeepRegs KW s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved5 s.sp (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 19#5)) ∗ ((s.sp - 4144#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 48#64) ↦₆₄ w0) ∗ ((s.sp - 32#64) ↦₆₄ w1) ∗ ((s.sp - 24#64) ↦₆₄ w2) ∗
       ((s.sp - 16#64) ↦₆₄ w3) ∗ ((s.sp - 8#64) ↦₆₄ w4) ∗ ((s.sp - 4144#64) ↦₆₄ w5) ∗ F) post := by
  have hcode := wots_hasCode
  wp_sym_steps 10
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved5, sepConj_assoc]
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [KW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

theorem wpro_m (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219e98#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x217f2c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 4368#64 → s1.readReg64 .lr = 0x219ec0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 4368#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 0#5) → KeepRegs KW s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved5 s.sp (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 19#5)) ∗ memRegion (s.sp - 4144#64) 8 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 48#64) 8 ∗ memRegion (s.sp - 32#64) 8 ∗ memRegion (s.sp - 24#64) 8 ∗
       memRegion (s.sp - 16#64) 8 ∗ memRegion (s.sp - 8#64) 8 ∗ memRegion (s.sp - 4144#64) 8 ∗ F) post := by
  rw [memRegion_eight (s.sp - 48#64), memRegion_eight (s.sp - 32#64), memRegion_eight (s.sp - 24#64),
    memRegion_eight (s.sp - 16#64), memRegion_eight (s.sp - 8#64), memRegion_eight (s.sp - 4144#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => ?_
  refine wpro s _ _ _ _ _ _ F target post hpc hrun hal ?_
  intro s1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  exact SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))
    (hnext s1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)

set_option maxHeartbeats 16000000 in
/-- `0x219ec0` to the call of `chain_blocks_portable(x20 + 64, sp, 35, zeros, 67, fifteens, 67)`. -/
theorem wmid1 (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219ec0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x2185f0#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x219ee8#64 →
      s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 20#5) + 64#64 → s1.readReg64 (.gpr 1#5) = s.sp →
      s1.readReg64 (.gpr 2#5) = 35#64 → s1.readReg64 (.gpr 3#5) = 0x2002f0#64 →
      s1.readReg64 (.gpr 4#5) = 67#64 → s1.readReg64 (.gpr 5#5) = 0x2003fc#64 →
      s1.readReg64 (.gpr 6#5) = 67#64 → KeepRegs KC s s1 →
      SepWP Harness.Text.textProg target s1 F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := wots_hasCode
  wp_sym_steps 10
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
  simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x219ee8` to the call of `thash_values(x21, x20, sp + 0x10c0, sp)`, building
`WOTS_PK` from the caller's address at `x19`. -/
theorem wmid2 (s : State) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (v0 : BitVec 64) (v1 v2 v3 v4 v5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219ee8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x2190c0#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x219f28#64 →
      s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 21#5) →
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 20#5) →
      s1.readReg64 (.gpr 2#5) = s.sp + 4288#64 → s1.readReg64 (.gpr 3#5) = s.sp →
      KeepRegs KC s s1 →
      SepWP Harness.Text.textProg target s1
        (Ad (s.readReg64 (.gpr 19#5)) layer tree typ kp w2 w3 ∗
         ((s.sp + 4288#64) ↦₆₄ tree) ∗ ((s.sp + 4296#64) ↦₃₂ layer) ∗ ((s.sp + 4300#64) ↦₃₂ 1#32) ∗
         ((s.sp + 4304#64) ↦₃₂ kp) ∗ ((s.sp + 4308#64) ↦₃₂ 0#32) ∗ ((s.sp + 4312#64) ↦₃₂ 0#32) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (Ad (s.readReg64 (.gpr 19#5)) layer tree typ kp w2 w3 ∗
       ((s.sp + 4288#64) ↦₆₄ v0) ∗ ((s.sp + 4296#64) ↦₃₂ v1) ∗ ((s.sp + 4300#64) ↦₃₂ v2) ∗
       ((s.sp + 4304#64) ↦₃₂ v3) ∗ ((s.sp + 4308#64) ↦₃₂ v4) ∗ ((s.sp + 4312#64) ↦₃₂ v5) ∗ F)
      post := by
  have hcode := wots_hasCode
  simp only [Ad, sepConj_assoc]
  wp_sym_steps 16
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Ad, sepConj_assoc]
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

theorem saved4368 (sp x29 x30 x21 x20 x19 : BitVec 64) :
    Saved5 (sp + 4368#64) x29 x30 x21 x20 x19 =
      (((sp + 4320#64) ↦₆₄ x29) ∗ ((sp + 4336#64) ↦₆₄ x30) ∗ ((sp + 4344#64) ↦₆₄ x21) ∗
       ((sp + 4352#64) ↦₆₄ x20) ∗ ((sp + 4360#64) ↦₆₄ x19)) := by
  simp only [Saved5]
  rw [show sp + 4368#64 - 48#64 = sp + 4320#64 from by bv_omega,
    show sp + 4368#64 - 32#64 = sp + 4336#64 from by bv_omega,
    show sp + 4368#64 - 24#64 = sp + 4344#64 from by bv_omega,
    show sp + 4368#64 - 16#64 = sp + 4352#64 from by bv_omega,
    show sp + 4368#64 - 8#64 = sp + 4360#64 from by bv_omega]

/-- The epilogue at `0x219f28`: close the frame, restore, return. -/
theorem wepi (s : State) (x29 x30 x21 x20 x19 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219f28#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 4368#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 Reg.fp = x29 → KeepRegsV KW s s' →
      post s' (Saved5 (s.sp + 4368#64) x29 x30 x21 x20 x19 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved5 (s.sp + 4368#64) x29 x30 x21 x20 x19 ∗ F) post := by
  have hcode := wots_hasCode
  rw [saved4368]
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved4368]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
  simp only [KW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

theorem call_skb (h : subroutine_ok Harness.Text.textProg 0x217f2c#64 skbSpec)
    (s : State) (out skp seed a : BitVec 64) (sk : List (BitVec 8)) (st : List (BitVec 32))
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (hsk : sk.length = 16) (hst : st.length = 8)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217f2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = skp) (hx2 : s.readReg64 (.gpr 2#5) = seed)
    (hx3 : s.readReg64 (.gpr 3#5) = a)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ (skRes st layer tree typ kp sk ++ List.replicate 2048 0#8)) ∗ (skp ↦ₛ sk) ∗
          ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗ KTab ∗
          Harness.Adrs.Tables ∗ Zeros ∗ Ones ∗ stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 4288 ∗ (skp ↦ₛ sk) ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗
        Ad a layer tree typ kp w2 w3 ∗ KTab ∗ Harness.Adrs.Tables ∗ Zeros ∗ Ones ∗
        stackFrameAt s.sp skbFrame ∗ F) post := by
  refine SepWP.call_subroutine_frame h
    (x := (out, skp, seed, a, sk, st, layer, tree, typ, kp, w2, w3)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [skbSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hsk, hst⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [skbSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [skbSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [skbSpec, sepConj_assoc]

theorem zerosL_length : zerosL.length = 67 := by simp [zerosL]
theorem fifteensL_length : fifteensL.length = 67 := by simp [fifteensL]

theorem skb_split816 (sp : BitVec 64) :
    stackFrameAt sp skbFrame = stackFrameAt sp 816 ∗ stackFrameAt (sp - BitVec.ofNat 64 816) 4496 :=
  stackFrameAt_split sp 816 4496

theorem skb_split1312 (sp : BitVec 64) :
    stackFrameAt sp skbFrame = stackFrameAt sp 1312 ∗ stackFrameAt (sp - BitVec.ofNat 64 1312) 4000 :=
  stackFrameAt_split sp 1312 4000

theorem call_chain (h : subroutine_ok Harness.Text.textProg 0x2185f0#64 Chain16.chainSpec)
    (s : State) (stp bp : BitVec 64) (st : List (BitVec 32)) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2185f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = stp)
    (hx1 : s.readReg64 (.gpr 1#5) = bp) (hx2 : s.readReg64 (.gpr 2#5) = 35#64)
    (hx3 : s.readReg64 (.gpr 3#5) = 0x2002f0#64) (hx4 : s.readReg64 (.gpr 4#5) = 67#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 0x2003fc#64) (hx6 : s.readReg64 (.gpr 6#5) = 67#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ chainOut st bs zerosL fifteensL 35) ∗ Zeros ∗ Fifteens ∗ KTab ∗
          stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((stp ↦ₛ enc32 st) ∗ (bp ↦ₛ bs) ∗ Zeros ∗ Fifteens ∗ KTab ∗ stackFrameAt s.sp skbFrame ∗ F)
      post := by
  rw [skb_split816, sepConj_assoc]
  refine SepWP.call_subroutine_frame h
    (x := (stp, st, bp, bs, 35, 0x2002f0#64, zerosL, 0x2003fc#64, fifteensL))
    (F := stackFrameAt (s.sp - BitVec.ofNat 64 816) 4496 ∗ F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Chain16.chainSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2, hx3, by rw [hx4, zerosL_length], hx5,
      by rw [hx6, fifteensL_length], hst, by rw [hbs], by rw [zerosL_length]; omega,
      by rw [fifteensL_length]; omega, by omega, by rw [zerosL_length]; omega,
      by rw [fifteensL_length]; omega⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [Chain16.chainSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Chain16.chainSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [Chain16.chainSpec, skb_split816, sepConj_assoc]

theorem call_tv (h : subroutine_ok Harness.Text.textProg 0x2190c0#64 ThashVals16.thashValsSpec)
    (s : State) (out seed a bp : BitVec 64) (st : List (BitVec 32)) (layer : BitVec 32)
    (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (bs : List (BitVec 8))
    (hst : st.length = 8) (hbs : bs.length = 2240)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2190c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = seed) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hx3 : s.readReg64 (.gpr 3#5) = bp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ (sha256From st 64 (valsMsg (adc layer tree typ kp w2 w3) bs)).take 16) ∗
          ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
          KTab ∗ Harness.Adrs.Tables ∗ ThashVals16.Tab2 ∗ stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗ ((seed + 64#64) ↦ₛ enc32 st) ∗ Ad a layer tree typ kp w2 w3 ∗
        (bp ↦ₛ bs) ∗ KTab ∗ Harness.Adrs.Tables ∗ ThashVals16.Tab2 ∗ stackFrameAt s.sp skbFrame ∗ F)
      post := by
  rw [skb_split1312, sepConj_assoc]
  refine SepWP.call_subroutine_frame h
    (x := (out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs))
    (F := stackFrameAt (s.sp - BitVec.ofNat 64 1312) 4000 ∗ F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [ThashVals16.thashValsSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hst, hbs⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [ThashVals16.thashValsSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [ThashVals16.thashValsSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [ThashVals16.thashValsSpec, skb_split1312, sepConj_assoc]

end Harness.Sha2.Wots16
