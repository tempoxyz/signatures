/-
sha256_from's tail copy (0x21a2e4 … 0x21a314): a fresh Vec<u8> in sp+0x40 (capacity, pointer,
length), w4 spilled to sp+0x24, the message's partial last block copied in (do_reserve +
memcpy), and grow_one when it is full.
-/
import Harness.Sha2.Sha256FromZero
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256

arm64_proof_prelude

theorem call_memcpy_n (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (n : Nat) (hn : bs.length = n) (hn64 : n < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 n)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst n ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hn
  exact call_memcpy hmc s dst src bs hn64 F ret target post hpc hrun hal hlr hx0 hx1 hx2 hnext

/-- The registers kept across the tail copy (besides fp). -/
abbrev KR : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 8000000 in
/-- 0x21a6a8: grow_one on the full Vec, reload w4 and its pointer, back to 0x21a314. -/
theorem rem_grow (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (w : BitVec 32) (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a6a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hd : data.length = cap) (hv : VI off0 cap cap off ptr) (hc : cap < 240)
    (hnext : ∀ s' : State, s'.pc = 0x21a314#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 10#5) = newPtr1 off →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      VI off0 (ncOf1 cap) cap (off + ncOf1 cap) (newPtr1 off) → cap < ncOf1 cap →
      SepWP Harness.Text.textProg target s'
        (VB S off0 (ncOf1 cap) (newPtr1 off) (off + ncOf1 cap) data ∗ stackFrameAt S 112 ∗
          ((S + 36#64) ↦₃₂ w) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ R) post := by
  have hcode := sf256_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  rw [vb_full _ _ _ _ _ _ hd]
  have hnc1 : cap < ncOf1 cap := by unfold ncOf1; split <;> omega
  have hnc2 : 2 * cap ≤ ncOf1 cap := by unfold ncOf1; split <;> omega
  have hnc3 : ncOf1 cap ≤ 480 := by unfold ncOf1; split <;> omega
  wp_sym_steps 2
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_goU8 hg _ (s.sp + 64#64) ptr cap off data hd
    (by omega) (by omega) (by omega)
    (memRegion (newPtr1 off0) (off - off0 - cap) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R)
    0x21a6b0#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show s.sp + 64#64 + 8#64 = s.sp + 72#64 by bv_omega]
    simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 h1pc h1run h1al h1sp hcs1
  simp only [wp_norm] at h1sp
  refine SepWP.weaken_pre (P' := VB s.sp off0 (ncOf1 cap) (newPtr1 off) (off + ncOf1 cap) data ∗
      stackFrameAt s.sp 112 ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R)
    (Entails.trans (Entails.of_eq ?_) (vb_grown s.sp ptr off0 cap off (ncOf1 cap)
      data hd (by omega) v2 (by omega) v6 (stackFrameAt s.sp 112) (((s.sp + 36#64) ↦₃₂ w) ∗ R))) ?_
  · simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false]
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  unfold VB
  wp_sym_steps 3
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨by omega, by omega, by omega, by omega, v5,
    Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩ hnc1)
  · rfl
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
  · simp [wp_norm, h1sp]
  · simp [wp_norm]
  · simp [wp_norm]
  obtain ⟨a1, b1, c1⟩ := k1
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have h1 := a1 r (by rcases hr with h | h | h | h | h | h | h | h | h | h <;> simp [h])
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wp_norm] at h1 ⊢ <;> rw [h1]
  · simp [wp_norm] at b1 ⊢; rw [b1]
  · simp [wp_norm] at c1 ⊢; rw [c1]

set_option maxHeartbeats 16000000 in
/-- From 0x21a2e4 to 0x21a314: the Vec holds the tail msg[off..], with room for one more byte. -/
theorem rem_phase (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S mp : BitVec 64) (msg : List (BitVec 8)) (off off0 : Nat) (w : BitVec 32)
    (c0 c1 c2 c4 : BitVec 64) (c3 : BitVec 32)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a2e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 off)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w)
    (hoff : off ≤ msg.length) (hrem : msg.length - off < 64) (hlen : msg.length < 2 ^ 63)
    (hoff0 : off0 + 2048 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (cap off' : Nat) (ptr c4' : BitVec 64),
      s'.pc = 0x21a314#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (msg.length - off) →
      s'.readReg64 (.gpr 10#5) = ptr →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs KR s s' →
      VI off0 cap (msg.length - off) off' ptr → msg.length - off < cap →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap ptr off' (msg.drop off) ∗
          ((S + 80#64) ↦₆₄ BitVec.ofNat 64 (msg.length - off)) ∗ stackFrameAt S 112 ∗
          ((S + 36#64) ↦₃₂ w) ∗ ((S + 16#64) ↦₆₄ c4') ∗ ((S + 48#64) ↦₆₄ mp) ∗
          (mp ↦ₛ msg) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (((S + 64#64) ↦₆₄ c0) ∗ ((S + 72#64) ↦₆₄ c1) ∗ ((S + 80#64) ↦₆₄ c2) ∗ HeapAt off0 ∗
        stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ c3) ∗ ((S + 16#64) ↦₆₄ c4) ∗
        ((S + 48#64) ↦₆₄ mp) ∗ (mp ↦ₛ msg) ∗ R) post := by
  have hcode := sf256_hasCode
  subst hsp
  have e : BitVec.ofNat 64 msg.length - BitVec.ofNat 64 off = BitVec.ofNat 64 (msg.length - off) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hdl : (msg.drop off).length = msg.length - off := by simp
  have hsplit : (mp ↦ₛ msg) =
      (mp ↦ₛ msg.take off) ∗ ((mp + BitVec.ofNat 64 off) ↦ₛ msg.drop off) := by
    have := pointsToBytes_append mp (msg.take off) (msg.drop off)
    rwa [List.take_append_drop, List.length_take, Nat.min_eq_left hoff] at this
  by_cases h0 : msg.length = off
  · subst h0
    simp only [Nat.sub_self] at e hdl ⊢
    wp_sym_steps 12
    have hve := vb_empty s.sp off0 hoff0
    refine pre_eq ?_ (rem_grow hg _ s.sp off0 0 off0 1#64 [] w
      (((s.sp + 80#64) ↦₆₄ 0#64) ∗ ((s.sp + 16#64) ↦₆₄ c4) ∗ ((s.sp + 48#64) ↦₆₄ mp) ∗
        (mp ↦ₛ msg) ∗ R) target post ?_ ?_ ?_ ?_ rfl hve.1 (by omega) ?_)
    · rw [hve.2]; simp only [sepConj_assoc]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    intro s' h1pc h1run h1al h1sp h1x10 h1x4 k1 hv1 hc1
    have k0 : KeepRegs KR s s' := by
      refine KeepRegs.trans ?_ (KeepRegs.mono (by decide) k1)
      refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    have h24 : s'.readReg64 (.gpr 24#5) = 0#64 := by rw [k1.1 24#5 (by decide)]; simp [wp_norm]
    refine pre_eq ?_ (hnext s' (ncOf1 0) (off0 + ncOf1 0) (newPtr1 off0) c4 h1pc h1run h1al h1sp
      (by simpa using h24) h1x10 h1x4 k0 (by simpa using hv1) (by simpa using hc1))
    simp only [List.drop_length, BitVec.ofNat_eq_ofNat, Nat.sub_self]
    ac_rfl
  · have hr0 : 0 < msg.length - off := by omega
    have hc : (BitVec.ofNat 64 msg.length != BitVec.ofNat 64 off) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply h0
      have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    have hnc1 : msg.length - off ≤ rnc1 0 (msg.length - off) 0 := by unfold rnc1; split <;> split <;> omega
    have hnc2 : rnc1 0 (msg.length - off) 0 ≤ 64 := by unfold rnc1; split <;> split <;> omega
    wp_sym_steps 14
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 64#64) 1#64 0 0
      (msg.length - off) off0 [] rfl (by omega) (by omega) (by omega) (by omega)
      (((s.sp + 80#64) ↦₆₄ 0#64) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ ((s.sp + 16#64) ↦₆₄ c4) ∗
        ((s.sp + 48#64) ↦₆₄ mp) ∗ (mp ↦ₛ msg) ∗ R) 0x21a670#64 target post
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s.sp + 64#64 + 8#64 = s.sp + 72#64 by bv_omega]
      simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false, pointsToBytes_nil,
        emp_sepConj, BitVec.ofNat_eq_ofNat]
      ac_rfl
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
    try simp only [wp_norm] at h1sp
    have k1 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
    have h21 := k1.1 21#5 (by decide)
    have h24 := k1.1 24#5 (by decide)
    simp only [wp_norm, hx21] at h21 h24
    refine SepWP.weaken_pre (P' := memRegion (newPtr1 off0) (msg.length - off) ∗
        ((mp + BitVec.ofNat 64 off) ↦ₛ msg.drop off) ∗
        (((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (rnc1 0 (msg.length - off) 0)) ∗
         ((s.sp + 72#64) ↦₆₄ newPtr1 off0) ∗
         memRegion (newPtr1 off0 + BitVec.ofNat 64 (msg.length - off))
           (rnc1 0 (msg.length - off) 0 - (msg.length - off)) ∗
         HeapAt (off0 + rnc1 0 (msg.length - off) 0) ∗ stackFrameAt s.sp 112 ∗
         ((s.sp + 80#64) ↦₆₄ 0#64) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ ((s.sp + 16#64) ↦₆₄ c4) ∗
         ((s.sp + 48#64) ↦₆₄ mp) ∗ (mp ↦ₛ msg.take off) ∗ R)) (Entails.of_eq ?_) ?_
    · rw [show s.sp + 64#64 + 8#64 = s.sp + 72#64 by bv_omega]
      simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false, pointsToBytes_nil,
        emp_sepConj, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.sub_zero, Nat.sub_self,
        memRegion_zero]
      rw [memRegion_split' (b := newPtr1 off0) (n := msg.length - off)
        (k := rnc1 0 (msg.length - off) 0 - (msg.length - off)) (by omega) rfl (by omega)]
      rw [hsplit]
      simp only [sepConj_assoc]
      ac_rfl
    wp_sym_steps 7
    refine call_memcpy_n hmc _ (newPtr1 off0) (mp + BitVec.ofNat 64 off) (msg.drop off)
      (msg.length - off) hdl (by omega) _ 0x21a68c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
    intro s2 h2pc h2run h2al h2sp hcs2 h2x0
    try simp only [wp_norm] at h2sp
    have k2 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5])
      (by decide) hcs2
    have h222 := k2.1 22#5 (by decide)
    have h224 := k2.1 24#5 (by decide)
    simp only [wp_norm, h24] at h222 h224
    have kA : KeepRegs KR s s2 := by
      refine KeepRegs.trans ?_ (KeepRegs.trans (KeepRegs.mono (by decide) k1)
        (KeepRegs.trans ?_ (KeepRegs.mono (by decide) k2)))
      · (
        refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm])
      · (
        refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm])
    obtain ⟨nc, hnc⟩ : ∃ nc, nc = rnc1 0 (msg.length - off) 0 := ⟨_, rfl⟩
    rw [← hnc] at hnc1 hnc2 ⊢
    by_cases hlt : msg.length - off < 8
    · have hn8 : nc = 8 := by rw [hnc]; unfold rnc1; split <;> split <;> omega
      clear hnc; subst hn8
      have hc2 : (BitVec.ofNat 64 (msg.length - off) != 8#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      wp_sym_steps 7
      refine pre_eq ?_ (hnext _ 8 (off0 + 8) (newPtr1 off0) (newPtr1 off0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ⟨by omega, by omega, by omega, by omega, hoff0, Or.inr ⟨by omega, by simp⟩⟩ hlt)
      · unfold VB; rw [hsplit, hdl]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, memRegion_zero, sepConj_emp,
          emp_sepConj, sepConj_assoc]
        ac_rfl
      · simp [wp_norm]
      · simp [wp_norm, h2run]
      · unfold State.spAligned at *; simpa [wp_norm, h2sp, h1sp] using hal
      · simp [wp_norm, h2sp, h1sp]
      · simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
      · refine KeepRegs.trans kA ?_
        refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · have hnr : nc = msg.length - off := by rw [hnc]; unfold rnc1; split <;> split <;> omega
      clear hnc; subst hnr
      wp_sym_steps 7
      refine pre_eq ?_ (rem_grow hg _ s.sp off0 (msg.length - off) (off0 + (msg.length - off))
        (newPtr1 off0) (msg.drop off) w
        (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (msg.length - off)) ∗
          ((s.sp + 16#64) ↦₆₄ newPtr1 off0) ∗ ((s.sp + 48#64) ↦₆₄ mp) ∗
          ((mp + BitVec.ofNat 64 off) ↦ₛ msg.drop off) ∗ (mp ↦ₛ msg.take off) ∗ R)
        target post ?_ ?_ ?_ ?_ hdl
        ⟨by omega, by omega, by omega, by omega, hoff0, Or.inr ⟨by omega, by simp⟩⟩
        (by omega) ?_)
      · unfold VB; rw [hdl]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, memRegion_zero, sepConj_emp,
          emp_sepConj, sepConj_assoc]
        ac_rfl
      · simp [wp_norm]
      · simp [wp_norm, h2run]
      · unfold State.spAligned at *; simpa [wp_norm, h2sp, h1sp] using hal
      · simp [wp_norm, h2sp, h1sp]
      intro s' h3pc h3run h3al h3sp h3x10 h3x4 k3 hv3 hc3
      refine pre_eq ?_ (hnext s' _ _ _ (newPtr1 off0) h3pc h3run h3al h3sp ?_ h3x10 h3x4 ?_ hv3 hc3)
      · rw [hsplit]; simp only [sepConj_assoc]; ac_rfl
      · rw [k3.1 24#5 (by decide)]; simp [wp_norm]
      · refine KeepRegs.trans kA (KeepRegs.trans ?_ (KeepRegs.mono (by decide) k3))
        refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.SF256
