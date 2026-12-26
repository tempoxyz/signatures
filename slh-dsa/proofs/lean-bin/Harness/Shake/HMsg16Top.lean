/-
`h_msg::<16>`'s prologue (registers saved, sponge zeroed) and its tail (the sponge copied and
squeezed into the output, registers restored).
-/
import Harness.Shake.HMsg16Alloc
import Harness.Shake.HMsg16Loops
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps

namespace Harness.Shake.HMsg16

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
/-- Entry to the return from `memset`: ten registers saved below the caller's `sp`, the frame
opened, the arguments moved to callee-saved registers and the sponge at the new `sp` zeroed. -/
theorem pro (hms : MemsetOk) (s : State)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b2dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x22b328#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 512#64 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 6#5) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 5#5) →
      s1.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 26#5) = s.sp - 512#64 →
      KeepRegs [27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 512#64) ↦ₛ List.replicate 208 0#8) ∗
         ((s.sp - 96#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s.sp - 88#64) ↦₆₄ c1) ∗
         ((s.sp - 80#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ ((s.sp - 72#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 64#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗ ((s.sp - 56#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ ((s.sp - 40#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 512#64) 208 ∗
       ((s.sp - 96#64) ↦₆₄ c0) ∗ ((s.sp - 88#64) ↦₆₄ c1) ∗ ((s.sp - 80#64) ↦₆₄ c2) ∗
       ((s.sp - 72#64) ↦₆₄ c3) ∗ ((s.sp - 64#64) ↦₆₄ c4) ∗ ((s.sp - 56#64) ↦₆₄ c5) ∗
       ((s.sp - 48#64) ↦₆₄ c6) ∗ ((s.sp - 40#64) ↦₆₄ c7) ∗ ((s.sp - 32#64) ↦₆₄ c8) ∗
       ((s.sp - 24#64) ↦₆₄ c9) ∗ ((s.sp - 16#64) ↦₆₄ c10) ∗ ((s.sp - 8#64) ↦₆₄ c11) ∗ F) post := by
  have hcode := hMsg16_hasCode
  have e1 : s.sp - 96#64 + 16#64 = s.sp - 80#64 := by bv_omega
  have e2 : s.sp - 96#64 + 24#64 = s.sp - 72#64 := by bv_omega
  have e3 : s.sp - 96#64 + 32#64 = s.sp - 64#64 := by bv_omega
  have e4 : s.sp - 96#64 + 40#64 = s.sp - 56#64 := by bv_omega
  have e5 : s.sp - 96#64 + 48#64 = s.sp - 48#64 := by bv_omega
  have e6 : s.sp - 96#64 + 56#64 = s.sp - 40#64 := by bv_omega
  have e7 : s.sp - 96#64 + 64#64 = s.sp - 32#64 := by bv_omega
  have e8 : s.sp - 96#64 + 72#64 = s.sp - 24#64 := by bv_omega
  have e9 : s.sp - 96#64 + 80#64 = s.sp - 16#64 := by bv_omega
  have e10 : s.sp - 96#64 + 88#64 = s.sp - 8#64 := by bv_omega
  have e11 : s.sp - 96#64 - 416#64 = s.sp - 512#64 := by bv_omega
  wp_sym_steps 19
  refine call_memset hms _ (s.sp - 512#64) 0#8 208 (by decide) _ 0x22b328#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KeepRegs.of_calleeSaved (rs := [27#5, 28#5]) (by decide) hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, _⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c22]; simp [wp_norm]
  · rw [c23]; simp [wp_norm]
  · rw [c24]; simp [wp_norm]
  · rw [c25]; simp [wp_norm]
  · rw [c26]; simp [wp_norm]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

/-- The sponge as the 208 bytes `memcpy` copies. -/
theorem sponge_bytes (p : BitVec 64) (L : Sponge.Lanes) (hL : L.length = 25) (v : BitVec 64) :
    (p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ v) = (p ↦ₛ unpackL (L ++ [v])) := by
  rw [← pointsToWords64_eq_pointsToBytes, pointsToWords64_append, hL]
  simp [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

theorem sponge_bytes_length (L : Sponge.Lanes) (hL : L.length = 25) (v : BitVec 64) :
    (unpackL (L ++ [v])).length = 208 := by
  rw [unpackL_length, List.length_append, hL]; rfl

/-- The saved registers, `b + 416` to `b + 512`. -/
abbrev Saved (b v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) : SepProp :=
  ((b + 416#64) ↦₆₄ v29) ∗ ((b + 424#64) ↦₆₄ vpad) ∗ ((b + 432#64) ↦₆₄ v30) ∗
  ((b + 440#64) ↦₆₄ v27) ∗ ((b + 448#64) ↦₆₄ v26) ∗ ((b + 456#64) ↦₆₄ v25) ∗
  ((b + 464#64) ↦₆₄ v24) ∗ ((b + 472#64) ↦₆₄ v23) ∗ ((b + 480#64) ↦₆₄ v22) ∗
  ((b + 488#64) ↦₆₄ v21) ∗ ((b + 496#64) ↦₆₄ v20) ∗ ((b + 504#64) ↦₆₄ v19)

set_option maxHeartbeats 16000000 in
/-- From the allocation on: the `Vec` written, the sponge copied to `sp + 208` and squeezed
into the buffer by `finish`, the registers restored. -/
theorem epi (hmc : MemcpyOk) (s : State) (b vec ptr : BitVec 64) (m : Nat) (hm : m < 2 ^ 64)
    (L : Sponge.Lanes) (hL : L.length = 25) (k : Nat) (hk : k < 136)
    (w0 w1 w2 v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b500#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b) (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m)
    (hx20 : s.readReg64 (.gpr 20#5) = vec) (hx21 : s.readReg64 (.gpr 21#5) = ptr)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 512#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 Reg.fp = v29 →
      s'.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ ptr) ∗
         ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (ptr ↦ₛ Sponge.finishRef L k m) ∗
         (∃∗ L' : Sponge.Lanes, ⌜L'.length = 25⌝ ∗ ((b + 208#64) ↦₆₄* L')) ∗
         ((b + 208#64 + 200#64) ↦₆₄ BitVec.ofNat 64 k) ∗
         (b ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt b 208 ∗
         Saved b v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((b ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ memRegion (b + 208#64) 208 ∗
       (vec ↦₆₄ w0) ∗ ((vec + 8#64) ↦₆₄ w1) ∗ ((vec + 16#64) ↦₆₄ w2) ∗ memRegion ptr m ∗ rc ∗
       stackFrameAt b 208 ∗ Saved b v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F)
      post := by
  have hcode := hMsg16_hasCode
  subst hsp
  have hbl := sponge_bytes_length L hL (BitVec.ofNat 64 k)
  wp_sym_steps 6
  refine sepWP_of_pre_eq (P' := memRegion (s.sp + 208#64)
      (unpackL (L ++ [BitVec.ofNat 64 k])).length ∗ (s.sp ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
      ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ ptr) ∗
       ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗ memRegion ptr m ∗ rc ∗ stackFrameAt s.sp 208 ∗
       Saved s.sp v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F)) ?_ ?_
  · rw [hbl]; simp only [Saved]; ac_rfl
  refine call_memcpy hmc _ (s.sp + 208#64) s.sp _ (by omega) _ 0x22b518#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbl]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1
  wp_sym_steps 4
  rw [← sponge_bytes (s.sp + 208#64) _ hL]
  refine sepWP_of_pre_eq ?_ (call_finish _ s.sp (s.sp + 208#64) ptr L k m hL hk hm
    ((s.sp ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ (vec ↦₆₄ BitVec.ofNat 64 m) ∗
     ((vec + 8#64) ↦₆₄ ptr) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
     Saved s.sp v29 vpad v30 v27 v26 v25 v24 v23 v22 v21 v20 v19 ∗ F)
    0x22b528#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hsp1]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx21]
  · simp [wp_norm, hx19]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  try simp only [wp_norm] at hsp2
  unfold Saved
  have f1 : s.sp + 416#64 + 16#64 = s.sp + 432#64 := by bv_omega
  have f2 : s.sp + 416#64 + 24#64 = s.sp + 440#64 := by bv_omega
  have f3 : s.sp + 416#64 + 32#64 = s.sp + 448#64 := by bv_omega
  have f4 : s.sp + 416#64 + 40#64 = s.sp + 456#64 := by bv_omega
  have f5 : s.sp + 416#64 + 48#64 = s.sp + 464#64 := by bv_omega
  have f6 : s.sp + 416#64 + 56#64 = s.sp + 472#64 := by bv_omega
  have f7 : s.sp + 416#64 + 64#64 = s.sp + 480#64 := by bv_omega
  have f8 : s.sp + 416#64 + 72#64 = s.sp + 488#64 := by bv_omega
  have f9 : s.sp + 416#64 + 80#64 = s.sp + 496#64 := by bv_omega
  have f10 : s.sp + 416#64 + 88#64 = s.sp + 504#64 := by bv_omega
  have f11 : s.sp + 416#64 + 96#64 = s.sp + 512#64 := by bv_omega
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold Saved; ac_rfl
  all_goals try simp [wp_norm, hrun2]
  · simp only [wp_norm] at d28 c28 ⊢; rw [d28, c28]
  · simp only [wp_norm] at dv cv ⊢; rw [dv, cv]

end Harness.Shake.HMsg16
