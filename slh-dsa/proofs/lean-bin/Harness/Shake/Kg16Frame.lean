/-
`slh_keygen_internal::<16>` (`0x2320f0`): the prologue (the 16-byte copy of `PK.seed` from the
global at `0x1244662` onto the stack, read as eight halfwords, and the arguments of
`xmss_node::<16>`), the six 16-byte `memcpy` calls that assemble `SK` and `PK`, and the epilogue.
-/
import Harness.Shake.Kg16Code
import Harness.Shake.Xmss16Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Shake.Start16

namespace Harness.Shake.Kg16

arm64_proof_prelude

theorem len16 (l : List (BitVec 8)) (h : l.length = 16) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩

theorem split16 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗
        ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] =
    [c0, c1, c2, c3, c4, c5, c6, c7] ++ [c8, c9, c10, c11, c12, c13, c14, c15] from rfl,
    pointsToBytes_append]; rfl

/-- `PK.seed` at `0x1244662`, as the prologue reads it: eight halfwords. -/
def Seed16 (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) : SepProp :=
  (0x1244662#64 ↦₁₆ h0) ∗ (0x1244664#64 ↦₁₆ h1) ∗ (0x1244666#64 ↦₁₆ h2) ∗ (0x1244668#64 ↦₁₆ h3) ∗
  (0x124466a#64 ↦₁₆ h4) ∗ (0x124466c#64 ↦₁₆ h5) ∗ (0x124466e#64 ↦₁₆ h6) ∗ (0x1244670#64 ↦₁₆ h7)

theorem seed_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (0x1244662#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      Seed16 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12)
        (b15 ++ b14) := by
  simp only [Seed16, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

/-- The 64-bit word the prologue builds from four halfwords. -/
abbrev lo4 (h0 h1 h2 h3 : BitVec 16) : BitVec 64 :=
  BitVec.zeroExtend 64 h0 ||| BitVec.zeroExtend 64 h1 <<< 16 |||
    BitVec.setWidth 64 (BitVec.zeroExtend 32 h2 ||| BitVec.zeroExtend 32 h3 <<< 16) <<< 32

set_option maxHeartbeats 8000000 in
theorem gather_hw (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    unpack64 (lo4 (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6)) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [lo4, unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    iterate 8 (
      rcases j with _ | j
      · simp
        try (rw [BitVec.getElem_append]; simp))
    omega

/-- The registers the prologue saves, below the entry `sp`. -/
def Saved6 (sp x19 x20 x21 x22 x23 x30 : BitVec 64) : SepProp :=
  ((sp - 48#64) ↦₆₄ x30) ∗ ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗
  ((sp - 24#64) ↦₆₄ x21) ∗ ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

/-- What the prologue leaves alone. -/
abbrev KP : List (BitVec 5) := [24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

theorem keep_cs {a b : State} (h : CalleeSavedPreserved a b) : KeepRegsV KP a b := by
  obtain ⟨-, -, -, -, -, c24, c25, c26, c27, c28, cfp, cv⟩ := h
  refine ⟨fun r hr => ?_, trivial, cv⟩
  simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h <;> subst h
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact cfp

set_option maxHeartbeats 16000000 in
/-- `0x2320f0` to the call of `xmss_node::<16>`: save, open the 80-byte frame, copy `PK.seed`
to `sp`, `x0 = sp + 16`, `x1 = SK.seed`, `w2 = 0`, `w3 = h'`, `x4 = sp`, `x5 = 0`, `w6 = d - 1`. -/
theorem kpro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (w0 w1 w2 w3 w4 w5 v0 v1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2320f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x22c1d8#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 80#64 → s1.readReg64 .lr = 0x232178#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 64#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 80#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = 0x1244662#64 →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 23#5) = 0x1244652#64 → KeepRegsV KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 80#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 72#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         Seed16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 48#64) ↦₆₄ w0) ∗ ((s.sp - 40#64) ↦₆₄ w1) ∗ ((s.sp - 32#64) ↦₆₄ w2) ∗
       ((s.sp - 24#64) ↦₆₄ w3) ∗ ((s.sp - 16#64) ↦₆₄ w4) ∗ ((s.sp - 8#64) ↦₆₄ w5) ∗
       ((s.sp - 80#64) ↦₆₄ v0) ∗ ((s.sp - 72#64) ↦₆₄ v1) ∗ Seed16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F)
      post := by
  have hcode := kg16_hasCode
  simp only [Seed16]
  wp_sym_steps 34
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved6, Seed16, lo4, sepConj_assoc]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- `kpro` from the uninitialised frame. -/
theorem kpro_m (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2320f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x22c1d8#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 80#64 → s1.readReg64 .lr = 0x232178#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 64#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 80#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = 0x1244662#64 →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 23#5) = 0x1244652#64 → KeepRegsV KP s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 80#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 72#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         Seed16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 48#64) 8 ∗ memRegion (s.sp - 40#64) 8 ∗ memRegion (s.sp - 32#64) 8 ∗
       memRegion (s.sp - 24#64) 8 ∗ memRegion (s.sp - 16#64) 8 ∗ memRegion (s.sp - 8#64) 8 ∗
       memRegion (s.sp - 80#64) 8 ∗ memRegion (s.sp - 72#64) 8 ∗ Seed16 h0 h1 h2 h3 h4 h5 h6 h7 ∗ F)
      post := by
  rw [memRegion_eight (s.sp - 48#64), memRegion_eight (s.sp - 40#64), memRegion_eight (s.sp - 32#64),
    memRegion_eight (s.sp - 24#64), memRegion_eight (s.sp - 16#64), memRegion_eight (s.sp - 8#64),
    memRegion_eight (s.sp - 80#64), memRegion_eight (s.sp - 72#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => ?_
  exact kpro s h0 h1 h2 h3 h4 h5 h6 h7 _ _ _ _ _ _ _ _ F target post hpc hrun hal hnext

theorem saved80 (sp x19 x20 x21 x22 x23 x30 : BitVec 64) :
    Saved6 (sp + 80#64) x19 x20 x21 x22 x23 x30 =
      (((sp + 32#64) ↦₆₄ x30) ∗ ((sp + 40#64) ↦₆₄ x23) ∗ ((sp + 48#64) ↦₆₄ x22) ∗
       ((sp + 56#64) ↦₆₄ x21) ∗ ((sp + 64#64) ↦₆₄ x20) ∗ ((sp + 72#64) ↦₆₄ x19)) := by
  simp only [Saved6]
  rw [show sp + 80#64 - 48#64 = sp + 32#64 from by bv_omega,
    show sp + 80#64 - 40#64 = sp + 40#64 from by bv_omega,
    show sp + 80#64 - 32#64 = sp + 48#64 from by bv_omega,
    show sp + 80#64 - 24#64 = sp + 56#64 from by bv_omega,
    show sp + 80#64 - 16#64 = sp + 64#64 from by bv_omega,
    show sp + 80#64 - 8#64 = sp + 72#64 from by bv_omega]

/-- The epilogue at `0x2321d8`: restore, close the frame, return. -/
theorem kepi (s : State) (x19 x20 x21 x22 x23 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 80#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → KeepRegsV KP s s' →
      post s' (Saved6 (s.sp + 80#64) x19 x20 x21 x22 x23 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s (Saved6 (s.sp + 80#64) x19 x20 x21 x22 x23 x30 ∗ F) post := by
  have hcode := kg16_hasCode
  rw [saved80]
  wp_sym_steps 5
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved80]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 4000000 in
/-- `0x232178`: `memcpy(x0 = x20, x1 = x22, 16)`. -/
theorem cp1 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232178#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) = dst) (hs : s.readReg64 (.gpr 22#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x232188#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 22#5)) bs (by omega) F 0x232188#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x232188`: `memcpy(x0 = x20 + 16#64, x1 = x23, 16)`. -/
theorem cp2 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232188#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 16#64 = dst) (hs : s.readReg64 (.gpr 23#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x232198#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 16#64) (s.readReg64 (.gpr 23#5)) bs (by omega) F 0x232198#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x232198`: `memcpy(x0 = x20 + 32#64, x1 = x21, 16)`. -/
theorem cp3 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232198#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 32#64 = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2321a8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 32#64) (s.readReg64 (.gpr 21#5)) bs (by omega) F 0x2321a8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2321a8`: `memcpy(x0 = x20 + 48#64, x1 = s.sp + 16#64, 16)`. -/
theorem cp4 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 48#64 = dst) (hs : s.sp + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x2321b8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 20#5) + 48#64) (s.sp + 16#64) bs (by omega) F 0x2321b8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2321b8`: `memcpy(x0 = x19, x1 = x21, 16)`. -/
theorem cp5 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = 0x2321c8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 21#5)) bs (by omega) F 0x2321c8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `0x2321c8`: `memcpy(x0 = x19 + 16#64, x1 = s.sp + 16#64, 16)`. -/
theorem cp6 (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2321c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) + 16#64 = dst) (hs : s.sp + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = 0x2321d8#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  have hcode := kg16_hasCode
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (s.readReg64 (.gpr 19#5) + 16#64) (s.sp + 16#64) bs (by omega) F 0x2321d8#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

end Harness.Shake.Kg16
