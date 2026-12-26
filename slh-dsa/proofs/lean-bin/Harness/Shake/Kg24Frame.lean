/-
`slh_keygen_internal::<24>` (`0x2321ec`): the prologue (the 24-byte copy of `PK.seed` from the
global at `0x1244672` onto the stack, read as 12 halfwords, and the arguments of
`xmss_node::<24>`), the six 24-byte `memcpy` calls that assemble `SK` and `PK`, and the epilogue.
-/
import Harness.Shake.Kg24Code
import Harness.Shake.Kg16Frame
import Harness.Shake.Xmss24Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Kg16 (lo4 gather_hw Saved6 KP keep_cs)

namespace Harness.Shake.Kg24

arm64_proof_prelude

theorem len24 (l : List (BitVec 8)) (h : l.length = 24) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
        c20, c21, c22, c23] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, rfl⟩

theorem split24 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
    c19 c20 c21 c22 c23 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗ ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) ∗
        ((p + 16#64) ↦ₛ [c16, c17, c18, c19, c20, c21, c22, c23]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23] = [c0, c1, c2, c3, c4, c5, c6, c7] ++ ([c8, c9, c10, c11, c12, c13, c14, c15] ++
      [c16, c17, c18, c19, c20, c21, c22, c23]) from rfl, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- `PK.seed` at `0x1244672`, as the prologue reads it: 12 halfwords. -/
def Seed24 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : BitVec 16) : SepProp :=
  (0x1244672#64 ↦₁₆ h0) ∗ (0x1244674#64 ↦₁₆ h1) ∗ (0x1244676#64 ↦₁₆ h2) ∗ (0x1244678#64 ↦₁₆ h3) ∗ (0x124467a#64 ↦₁₆ h4) ∗ (0x124467c#64 ↦₁₆ h5) ∗ (0x124467e#64 ↦₁₆ h6) ∗ (0x1244680#64 ↦₁₆ h7) ∗ (0x1244682#64 ↦₁₆ h8) ∗ (0x1244684#64 ↦₁₆ h9) ∗ (0x1244686#64 ↦₁₆ h10) ∗ (0x1244688#64 ↦₁₆ h11)

theorem seed_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : BitVec 8) :
    (0x1244672#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]) =
      Seed24 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12) (b15 ++ b14) (b17 ++ b16) (b19 ++ b18) (b21 ++ b20) (b23 ++ b22) := by
  simp only [Seed24, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

theorem sw16 (h : BitVec 16) : BitVec.setWidth 32 (BitVec.zeroExtend 64 h) = BitVec.zeroExtend 32 h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_setWidth]

set_option maxHeartbeats 32000000 in
/-- `0x2321ec` to the call of `xmss_node::<24>`: save, open the 96-byte frame, copy `PK.seed`
to `sp`, `x0 = sp + 24`, `x1 = SK.seed`, `w2 = 0`, `w3 = h'`, `x4 = sp`, `x5 = 0`, `w6 = d - 1`. -/
theorem kpro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : BitVec 16)
    (w0 w1 w2 w3 w4 w5 v0 v1 v2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x22eb08#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 96#64 → s1.readReg64 .lr = 0x232298#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 72#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 96#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = 0x1244672#64 →
      s1.readReg64 (.gpr 22#5) = 0x124465a#64 →
      s1.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 2#5) → KeepRegsV KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 96#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 88#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗ ((s.sp - 80#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗
         Seed24 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 48#64) ↦₆₄ w0) ∗
       ((s.sp - 40#64) ↦₆₄ w1) ∗
       ((s.sp - 32#64) ↦₆₄ w2) ∗
       ((s.sp - 24#64) ↦₆₄ w3) ∗
       ((s.sp - 16#64) ↦₆₄ w4) ∗
       ((s.sp - 8#64) ↦₆₄ w5) ∗
       ((s.sp - 96#64) ↦₆₄ v0) ∗
       ((s.sp - 88#64) ↦₆₄ v1) ∗
       ((s.sp - 80#64) ↦₆₄ v2) ∗ Seed24 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ∗ F)
      post := by
  have hcode := kg24_hasCode
  simp only [Seed24]
  wp_sym_steps 43
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved6, Seed24, lo4, sepConj_assoc]
    try simp only [sw16]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- `kpro` from the uninitialised frame. -/
theorem kpro_m (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x22eb08#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 96#64 → s1.readReg64 .lr = 0x232298#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 72#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 96#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = 0x1244672#64 →
      s1.readReg64 (.gpr 22#5) = 0x124465a#64 →
      s1.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 2#5) → KeepRegsV KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 96#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 88#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗ ((s.sp - 80#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗
         Seed24 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 48#64) 8 ∗
       memRegion (s.sp - 40#64) 8 ∗
       memRegion (s.sp - 32#64) 8 ∗
       memRegion (s.sp - 24#64) 8 ∗
       memRegion (s.sp - 16#64) 8 ∗
       memRegion (s.sp - 8#64) 8 ∗
       memRegion (s.sp - 96#64) 8 ∗
       memRegion (s.sp - 88#64) 8 ∗
       memRegion (s.sp - 80#64) 8 ∗ Seed24 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ∗ F)
      post := by
  rw [memRegion_eight (s.sp - 48#64), memRegion_eight (s.sp - 40#64), memRegion_eight (s.sp - 32#64), memRegion_eight (s.sp - 24#64), memRegion_eight (s.sp - 16#64), memRegion_eight (s.sp - 8#64), memRegion_eight (s.sp - 96#64), memRegion_eight (s.sp - 88#64), memRegion_eight (s.sp - 80#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => ?_
  exact kpro s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ _ _ _ _ _ _ _ _ F target post hpc hrun hal hnext

theorem savedF (sp x19 x20 x21 x22 x23 x30 : BitVec 64) :
    Saved6 (sp + 96#64) x19 x20 x21 x22 x23 x30 =
      (((sp + 48#64) ↦₆₄ x30) ∗ ((sp + 56#64) ↦₆₄ x23) ∗ ((sp + 64#64) ↦₆₄ x22) ∗
       ((sp + 72#64) ↦₆₄ x21) ∗ ((sp + 80#64) ↦₆₄ x20) ∗ ((sp + 88#64) ↦₆₄ x19)) := by
  simp only [Saved6]
  rw [show sp + 96#64 - 48#64 = sp + 48#64 from by bv_omega, show sp + 96#64 - 40#64 = sp + 56#64 from by bv_omega, show sp + 96#64 - 32#64 = sp + 64#64 from by bv_omega, show sp + 96#64 - 24#64 = sp + 72#64 from by bv_omega, show sp + 96#64 - 16#64 = sp + 80#64 from by bv_omega, show sp + 96#64 - 8#64 = sp + 88#64 from by bv_omega]

/-- The epilogue at `0x2322f8`: restore, close the frame, return. -/
theorem kepi (s : State) (x19 x20 x21 x22 x23 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 96#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → KeepRegsV KP s s' →
      post s' (Saved6 (s.sp + 96#64) x19 x20 x21 x22 x23 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved6 (s.sp + 96#64) x19 x20 x21 x22 x23 x30 ∗ F) post := by
  have hcode := kg24_hasCode
  rw [savedF]
  wp_sym_steps 5
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [savedF]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 4000000 in
/-- `0x232298`: `memcpy(x0 = x20, x1 = x23, 24)`. -/
theorem cp1 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232298#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) = dst) (hs : s.readReg64 (.gpr 23#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322a8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 23#5)) bs (by omega) F 0x2322a8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2322a8`: `memcpy(x0 = x20 + 24, x1 = x22, 24)`. -/
theorem cp2 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 24#64 = dst) (hs : s.readReg64 (.gpr 22#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322b8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 24#64) (s.readReg64 (.gpr 22#5)) bs (by omega) F 0x2322b8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2322b8`: `memcpy(x0 = x20 + 48, x1 = x21, 24)`. -/
theorem cp3 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 48#64 = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322c8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 48#64) (s.readReg64 (.gpr 21#5)) bs (by omega) F 0x2322c8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2322c8`: `memcpy(x0 = x20 + 72, x1 = s.sp + 24, 24)`. -/
theorem cp4 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 72#64 = dst) (hs : s.sp + 24#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322d8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 72#64) (s.sp + 24#64) bs (by omega) F 0x2322d8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2322d8`: `memcpy(x0 = x19, x1 = x21, 24)`. -/
theorem cp5 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322e8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 21#5)) bs (by omega) F 0x2322e8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2322e8`: `memcpy(x0 = x19 + 24, x1 = s.sp + 24, 24)`. -/
theorem cp6 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 24)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2322e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) + 24#64 = dst) (hs : s.sp + 24#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x2322f8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 24 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg24_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5) + 24#64) (s.sp + 24#64) bs (by omega) F 0x2322f8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

end Harness.Shake.Kg24
