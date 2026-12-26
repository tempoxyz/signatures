/-
sha512_from's second loop (0x221a04): compress the padded tail buffer's blocks (one or two) into
the state copy at sp+0x40, through sp+0x80 and memcpy.
-/
import Harness.Sha2.Sha512FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- One pass: compress the buffer block at off. -/
theorem l2_body (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (s : State) (mp : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 64)) (off : Nat)
    (hoff : off + 128 ≤ msg.length) (hlen2 : msg.length + 256 < 2 ^ 64) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221a04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 off)
    (hx21 : s.readReg64 (.gpr 21#5) = mp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ s' : State, s'.pc = (if off + 128 < msg.length then 0x221a04#64 else 0x221a38#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (off + 128) →
      KeepRegs [19#5, 21#5, 22#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 128#64) 64 ∗
         ((s.sp + 64#64) ↦ₛ enc64 (Spec.SHA512.compress st ((msg.drop off).take 128))) ∗
         (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 128#64) 64 ∗ ((s.sp + 64#64) ↦ₛ enc64 st) ∗
        (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  have hcode := sf_hasCode
  have hlen : msg.length < 2 ^ 64 := by omega
  have e128 : BitVec.ofNat 64 off + 128#64 = BitVec.ofNat 64 (off + 128) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  wp_sym_steps 6
  refine call_c512 hc _ (s.sp + 128#64) (s.sp + 64#64) mp st msg off hoff hlen hst F 0x221a1c#64
    target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 h1pc h1run h1al h1sp hcs1
  simp only [wp_norm] at h1sp
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (enc64_len8 st hst)))) ?_
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 64#64) (s.sp + 128#64)
    (enc64 (Spec.SHA512.compress st ((msg.drop off).take 128))) (by simp) _ 0x221a2c#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm] using h1al
  · simp [wp_norm]
  · simp [wp_norm, h1sp]
  · simp [wp_norm, h1sp]
  · simp [wp_norm]
  intro s2 h2pc h2run h2al h2sp hcs2 _
  simp only [wp_norm] at h2sp
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (enc64_len8 _ (compress_length _ _))))) ?_
  have k1 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) hcs1
  have k2 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 22#5, 27#5, 28#5]) (by decide) hcs2
  have e20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 off := by
    rw [k2.1 20#5 (by decide)]; simp only [wp_norm]; rw [k1.1 20#5 (by decide)]; simp [wp_norm, hx20]
  have e22 : s2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length := by
    rw [k2.1 22#5 (by decide)]; simp only [wp_norm]; rw [k1.1 22#5 (by decide)]; simp [wp_norm, hx22]
  wp_sym_steps 3
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · simp only [wp_norm, e128]
    rw [ult_iff _ _ (by omega) hlen]
    by_cases h : off + 128 < msg.length <;> simp [h]
  · simp [wp_norm, h2run]
  · unfold State.spAligned at *; simpa [wp_norm, h2sp, h1sp] using hal
  · simp [wp_norm, h2sp, h1sp]
  · simp [wp_norm, e128]
  · obtain ⟨a1, b1, c1⟩ := k1
    obtain ⟨a2, b2, c2⟩ := k2
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have h1 := a1 r (by rcases hr with h | h | h | h | h <;> simp [h])
      have h2 := a2 r (by rcases hr with h | h | h | h | h <;> simp [h])
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h1 h2 ⊢ <;> rw [h2, h1]
    · simp [wp_norm] at b1 b2 ⊢; rw [b2, b1]
    · simp [wp_norm] at c1 c2 ⊢; rw [c2, c1]

set_option maxHeartbeats 4000000 in
/-- The whole second loop: from block k on, compress every block of the buffer. -/
theorem l2_loop (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (mp sp0 : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 64))
    (hlen2 : msg.length + 256 < 2 ^ 64) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (n : Nat) :
    ∀ (k : Nat) (s : State), msg.length = 128 * (k + 1 + n) →
    s.pc = 0x221a04#64 → s.status = .Running → s.spAligned = true → s.sp = sp0 →
    s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (128 * k) →
    s.readReg64 (.gpr 21#5) = mp →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length →
    (∀ s' : State, s'.pc = 0x221a38#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      KeepRegs [19#5, 21#5, 22#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (sp0 + 128#64) 64 ∗
         ((sp0 + 64#64) ↦ₛ enc64 (foldB st msg (msg.length / 128))) ∗
         (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt sp0 1376 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (sp0 + 128#64) 64 ∗ ((sp0 + 64#64) ↦ₛ enc64 (foldB st msg k)) ∗
        (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt sp0 1376 ∗ F) post := by
  induction n with
  | zero =>
    intro k s hn hpc hrun hal hsp hx20 hx21 hx22 hnext
    rw [← hsp]
    refine l2_body hc hmc s mp msg (foldB st msg k) (128 * k) (by omega) hlen2
      (foldB_length _ _ hst k) F target post hpc hrun hal hx20 hx21 hx22 ?_
    intro s' hpc' hrun' hal' hsp' hx20' hk'
    have hc1 : ¬ (128 * k + 128 < msg.length) := by omega
    rw [if_neg hc1] at hpc'
    rw [hsp, foldB_blk]
    refine pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp) hk')
    rw [show msg.length / 128 = k + 1 by omega]
  | succ n ih =>
    intro k s hn hpc hrun hal hsp hx20 hx21 hx22 hnext
    rw [← hsp]
    refine l2_body hc hmc s mp msg (foldB st msg k) (128 * k) (by omega) hlen2
      (foldB_length _ _ hst k) F target post hpc hrun hal hx20 hx21 hx22 ?_
    intro s' hpc' hrun' hal' hsp' hx20' hk'
    have hc1 : 128 * k + 128 < msg.length := by omega
    rw [if_pos hc1] at hpc'
    rw [hsp, foldB_blk]
    refine ih (k + 1) s' (by omega) hpc' hrun' hal' (hsp'.trans hsp)
      (by rw [hx20', Nat.mul_succ]) ((hk'.1 21#5 (by decide)).trans hx21)
      ((hk'.1 22#5 (by decide)).trans hx22) ?_
    intro s'' hpc'' hrun'' hal'' hsp'' hk''
    exact hnext s'' hpc'' hrun'' hal'' hsp'' (hk'.trans hk'')

end Harness.Sha2.SF
