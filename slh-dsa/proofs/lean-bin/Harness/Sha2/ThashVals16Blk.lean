/-
thash_values::<16>'s block loop (0x2194c8): for each of the ten 64-byte blocks of the buffer at
sp+16, the schedule into sp+0x290, the 64 rounds, and the add-back into the state words w25, w24,
w23, w22, w26, w27, w29, w20.
-/
import Harness.Sha2.ThashVals16Round
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.ThashVals16

arm64_proof_prelude

/-- The state words in the registers thash_values keeps them in between blocks. -/
def StV (s : State) (w : List (BitVec 32)) : Prop :=
  s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (w.getD 0 0) ∧
  s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 (w.getD 1 0) ∧
  s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (w.getD 2 0) ∧
  s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (w.getD 3 0) ∧
  s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (w.getD 4 0) ∧
  s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (w.getD 5 0) ∧
  s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (w.getD 6 0) ∧
  s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (w.getD 7 0)

theorem StV_lit (s : State) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    StV s [a0, a1, a2, a3, a4, a5, a6, a7] =
    (s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 a0 ∧
     s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 a1 ∧
     s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 a2 ∧
     s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 a3 ∧
     s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 a4 ∧
     s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 a5 ∧
     s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 a6 ∧
     s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 a7) := rfl

set_option maxHeartbeats 16000000 in
/-- One pass of the block loop: the buffer block at 64 k. -/
theorem blk_body (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (s : State) (buf : List (BitVec 8)) (st : List (BitVec 32)) (k : Nat)
    (hk : k < 10) (hbl : buf.length = 640) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2194c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * k))
    (hx19 : s.readReg64 (.gpr 19#5) = 0x200708#64)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 656#64)
    (hr : StV s st)
    (hnext : ∀ s' : State, s'.pc = (if k + 1 < 10 then 0x2194c8#64 else 0x2195b4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * (k + 1)) →
      StV s' (Spec.SHA256.compress st ((buf.drop (64 * k)).take 64)) →
      KeepRegsV [19#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 656#64) 256 ∗ ((s.sp + 16#64) ↦ₛ buf) ∗
         KTab ∗ stackFrameAt s.sp 304 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 256 ∗ ((s.sp + 16#64) ↦ₛ buf) ∗
       KTab ∗ stackFrameAt s.sp 304 ∗ F) post := by
  have hcode := tv_hasCode
  have hlen : buf.length < 2 ^ 64 := by omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list8 st hst
  rw [StV_lit] at hr
  obtain ⟨r25, r24, r23, r22, r26, r27, r29, r20⟩ := hr
  wp_sym_steps 5
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_sched hs _ (s.sp + 656#64) (s.sp + 16#64) buf (64 * k)
    (by omega) hlen (KTab ∗ F) 0x2194dc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC, State.sp_setPState, State.sp_writeReg64, reduceCtorEq, ite_false]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbl]
  · simp [wp_norm, hx21]
  intro s1 h1pc h1run h1al h1sp hcs1
  simp only [wp_norm] at h1sp
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  obtain ⟨a1, fp1, v1⟩ := k1
  have q19 := a1 19#5 (by decide)
  have q20 := a1 20#5 (by decide)
  have q21 := a1 21#5 (by decide)
  have q22 := a1 22#5 (by decide)
  have q23 := a1 23#5 (by decide)
  have q24 := a1 24#5 (by decide)
  have q25 := a1 25#5 (by decide)
  have q26 := a1 26#5 (by decide)
  have q27 := a1 27#5 (by decide)
  have q28 := a1 28#5 (by decide)
  simp only [wp_norm, hx19, hx28, hx21, r20, r22, r23, r24, r25, r26, r27] at q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 fp1
  rw [r29] at fp1
  have hW := schedule_length ((buf.drop (64 * k)).take 64)
  have hc := cellsO_enc32 (s.sp + 656#64) (Spec.SHA256.schedule ((buf.drop (64 * k)).take 64)) 0
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hc
  rw [← hc]
  wp_sym_steps 9
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (round_loop (s.sp + 656#64)
    (Spec.SHA256.schedule ((buf.drop (64 * k)).take 64)) hW (w0, w1, w2, w3, w4, w5, w6, w7) 64 0 _
    (((s.sp + 16#64) ↦ₛ buf) ∗ stackFrameAt s.sp 304 ∗ F) target post (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC, State.sp_setPState, State.sp_writeReg64, reduceCtorEq, ite_false]
    generalize KTab = A
    generalize cellsO (s.sp + 656#64) 0 _ = B
    generalize ((s.sp + 16#64) ↦ₛ buf) = C
    generalize stackFrameAt s.sp 304 = G
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
  · simp [wp_norm, q19]
  · simp [wp_norm, q28, h1sp]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm, rounds, q20, q22, q23, q24, q25, q26, q27, fp1]
  intro s2 h2pc h2run h2al h2sp h2r h2x14 h2x12 k2
  obtain ⟨g15, g16, g9, g10, g17, g18, g8, g11⟩ := h2r
  generalize hR : rounds (Spec.SHA256.schedule ((buf.drop (64 * k)).take 64)) (w0, w1, w2, w3, w4, w5, w6, w7) 64 = R at g15 g16 g9 g10 g17 g18 g8 g11 h2x14 h2x12
  obtain ⟨a2, fp2, v2⟩ := k2
  have p19 := a2 19#5 (by decide)
  have p20 := a2 20#5 (by decide)
  have p21 := a2 21#5 (by decide)
  have p22 := a2 22#5 (by decide)
  have p23 := a2 23#5 (by decide)
  have p24 := a2 24#5 (by decide)
  have p25 := a2 25#5 (by decide)
  have p26 := a2 26#5 (by decide)
  have p27 := a2 27#5 (by decide)
  have p28 := a2 28#5 (by decide)
  simp only [wp_norm, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28] at p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 fp2
  try simp only [wp_norm] at fp2
  try rw [fp1] at fp2
  simp only [wp_norm] at h2sp
  rw [hc]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (n := 256)
      (by rw [enc32_length, hW])))) ?_
  wp_sym_steps 11
  refine SF256.pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · generalize KTab = A
    generalize memRegion (s.sp + 656#64) 256 = B
    generalize ((s.sp + 16#64) ↦ₛ buf) = C
    generalize stackFrameAt s.sp 304 = G
    ac_rfl
  · simp only [wp_norm]
    have hu : (BitVec.ofNat 64 (64 * k)).ult 576#64 = decide (k + 1 < 10) := by
      rw [show (576#64 : BitVec 64) = BitVec.ofNat 64 576 from rfl, ult_iff _ _ (by omega) (by omega)]
      simp only [decide_eq_decide]; omega
    by_cases h : k + 1 < 10 <;> simp [h, hu]
  · simp [wp_norm, h2run]
  · unfold State.spAligned at *; simpa [wp_norm, h2sp, h1sp] using hal
  · simp [wp_norm, h2sp, h1sp]
  · have e64 : BitVec.ofNat 64 (64 * k) + 64#64 = BitVec.ofNat 64 (64 * (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp [wp_norm, e64]
  · rw [compress_eq w0 w1 w2 w3 w4 w5 w6 w7 _ R hR, StV_lit]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm, p19, p28, hx19, hx28]
    · simp [wp_norm] at v1 v2 ⊢; rw [v2, v1]


set_option maxHeartbeats 4000000 in
/-- The whole block loop: from block k on, compress every block of the buffer. -/
theorem blk_loop (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (sp0 : BitVec 64) (buf : List (BitVec 8)) (st : List (BitVec 32))
    (hbl : buf.length = 640) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (n : Nat) :
    ∀ (k : Nat) (s : State), k + 1 + n = 10 →
    s.pc = 0x2194c8#64 → s.status = .Running → s.spAligned = true → s.sp = sp0 →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * k) →
    s.readReg64 (.gpr 19#5) = 0x200708#64 →
    s.readReg64 (.gpr 28#5) = sp0 + 656#64 →
    StV s (foldB st buf k) →
    (∀ s' : State, s'.pc = 0x2195b4#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      StV s' (foldB st buf 10) →
      KeepRegsV [19#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (sp0 + 656#64) 256 ∗ ((sp0 + 16#64) ↦ₛ buf) ∗
         KTab ∗ stackFrameAt sp0 304 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (sp0 + 656#64) 256 ∗ ((sp0 + 16#64) ↦ₛ buf) ∗
       KTab ∗ stackFrameAt sp0 304 ∗ F) post := by
  induction n with
  | zero =>
    intro k s hn hpc hrun hal hsp hx21 hx19 hx28 hr hnext
    rw [← hsp]
    refine blk_body hs s buf (foldB st buf k) k (by omega) hbl (foldB_length _ _ hst k) F target post
      hpc hrun hal hx21 hx19 (hx28.trans (by rw [hsp])) hr ?_
    intro s' hpc' hrun' hal' hsp' hx21' hr' hk'
    have hc1 : ¬ (k + 1 < 10) := by omega
    rw [if_neg hc1] at hpc'
    rw [foldB_blk] at hr'
    have e : k + 1 = 10 := by omega
    rw [hsp]
    exact hnext s' hpc' hrun' hal' (hsp'.trans hsp) (by rw [← e]; exact hr') hk'
  | succ n ih =>
    intro k s hn hpc hrun hal hsp hx21 hx19 hx28 hr hnext
    rw [← hsp]
    refine blk_body hs s buf (foldB st buf k) k (by omega) hbl (foldB_length _ _ hst k) F target post
      hpc hrun hal hx21 hx19 (hx28.trans (by rw [hsp])) hr ?_
    intro s' hpc' hrun' hal' hsp' hx21' hr' hk'
    have hc1 : k + 1 < 10 := by omega
    rw [if_pos hc1] at hpc'
    rw [foldB_blk] at hr'
    rw [hsp]
    refine ih (k + 1) s' (by omega) hpc' hrun' hal' (hsp'.trans hsp) hx21'
      ((hk'.1 19#5 (by decide)).trans hx19) ((hk'.1 28#5 (by decide)).trans hx28) hr' ?_
    intro s'' hpc'' hrun'' hal'' hsp'' hr'' hk''
    exact hnext s'' hpc'' hrun'' hal'' hsp'' hr'' (hk'.trans hk'')

end Harness.Sha2.ThashVals16
