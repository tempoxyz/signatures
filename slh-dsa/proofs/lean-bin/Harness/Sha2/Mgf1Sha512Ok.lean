/-
slhdsa::hash::mgf1_sha512 (0x222f30): its contract mgf1Spec and mgf1_ok, from the prologue,
the empty case, the block loop (Mgf1Sha512Loop), the final truncating copy and the epilogue.
-/
import Harness.Sha2.Mgf1Sha512Loop
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.Mgf
open Harness.Sha2.SF Harness.Sha2.C512

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- 0x222f30 to the cbnz on len: the frame opened, x19..x30 saved, `t` = Vec::new(). -/
theorem pro (s : State) (len : Nat) (hlen : len < 2 ^ 64)
    (a0 a1 a2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222f30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 len)
    (hnext : ∀ s1 : State, s1.pc = (if len = 0 then 0x222f60#64 else 0x222f9c#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp - 208#64 →
      s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len →
      KeepRegsV [0#5, 1#5, 2#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 208#64) ↦₆₄ 0#64) ∗ ((s.sp - 208#64 + 8#64) ↦₆₄ 1#64) ∗
         ((s.sp - 208#64 + 16#64) ↦₆₄ 0#64) ∗
         ((s.sp - 208#64 + 112#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 208#64 + 120#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 208#64 + 128#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ((s.sp - 208#64 + 136#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 208#64 + 144#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 208#64 + 152#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 208#64 + 160#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 208#64 + 168#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 208#64 + 176#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 208#64 + 184#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 208#64 + 192#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 208#64 + 200#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 208#64) ↦₆₄ a0) ∗ ((s.sp - 208#64 + 8#64) ↦₆₄ a1) ∗
       ((s.sp - 208#64 + 16#64) ↦₆₄ a2) ∗
       ((s.sp - 208#64 + 112#64) ↦₆₄ c0) ∗ ((s.sp - 208#64 + 120#64) ↦₆₄ c1) ∗
       ((s.sp - 208#64 + 128#64) ↦₆₄ c2) ∗ ((s.sp - 208#64 + 136#64) ↦₆₄ c3) ∗
       ((s.sp - 208#64 + 144#64) ↦₆₄ c4) ∗ ((s.sp - 208#64 + 152#64) ↦₆₄ c5) ∗
       ((s.sp - 208#64 + 160#64) ↦₆₄ c6) ∗ ((s.sp - 208#64 + 168#64) ↦₆₄ c7) ∗
       ((s.sp - 208#64 + 176#64) ↦₆₄ c8) ∗ ((s.sp - 208#64 + 184#64) ↦₆₄ c9) ∗
       ((s.sp - 208#64 + 192#64) ↦₆₄ c10) ∗ ((s.sp - 208#64 + 200#64) ↦₆₄ c11) ∗ F) post := by
  have hcode := Mgf_hasCode
  wp_sym_steps 11
  have hkv : ∀ s1 : State, s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      calleeSavedVRegs s1 = calleeSavedVRegs s → KeepRegsV [0#5, 1#5, 2#5] s s1 := by
    intro s1 h0 h1 h2 hv
    refine ⟨fun r hr => ?_, trivial, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  by_cases h0 : len = 0
  · subst h0
    wp_sym_steps 1
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
    · simp [wp_norm]
    · simp [wp_norm]
    · exact hkv _ (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
  · have hne : BitVec.ofNat 64 len ≠ 0#64 := by
      intro h; apply h0; have := congrArg BitVec.toNat h; simp at this; omega
    wp_sym_steps 1
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm, hne, h0]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
    · simp [wp_norm]
    · simp [wp_norm]
    · exact hkv _ (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])

set_option maxHeartbeats 16000000 in
/-- 0x222f6c to the return: `t`'s (cap, ptr) and len stored to the returned Vec, the callee-saved
registers restored and the frame popped. -/
theorem epi (s : State) (S rv cv pv r0 r1 r2 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (len : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222f6c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx0 : s.readReg64 (.gpr 0#5) = rv) (hx20 : s.readReg64 (.gpr 20#5) = 0#64)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = S + 208#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 48#64) ↦₆₄ cv) ∗ ((S + 56#64) ↦₆₄ pv) ∗ (rv ↦₆₄ cv) ∗ ((rv + 8#64) ↦₆₄ pv) ∗
         ((rv + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
         ((S + 112#64) ↦₆₄ v29) ∗ ((S + 120#64) ↦₆₄ v30) ∗
         ((S + 128#64) ↦₆₄ v28) ∗ ((S + 136#64) ↦₆₄ v27) ∗
         ((S + 144#64) ↦₆₄ v26) ∗ ((S + 152#64) ↦₆₄ v25) ∗
         ((S + 160#64) ↦₆₄ v24) ∗ ((S + 168#64) ↦₆₄ v23) ∗
         ((S + 176#64) ↦₆₄ v22) ∗ ((S + 184#64) ↦₆₄ v21) ∗
         ((S + 192#64) ↦₆₄ v20) ∗ ((S + 200#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 48#64) ↦₆₄ cv) ∗ ((S + 56#64) ↦₆₄ pv) ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗
         ((rv + 16#64) ↦₆₄ r2) ∗
         ((S + 112#64) ↦₆₄ v29) ∗ ((S + 120#64) ↦₆₄ v30) ∗
         ((S + 128#64) ↦₆₄ v28) ∗ ((S + 136#64) ↦₆₄ v27) ∗
         ((S + 144#64) ↦₆₄ v26) ∗ ((S + 152#64) ↦₆₄ v25) ∗
         ((S + 160#64) ↦₆₄ v24) ∗ ((S + 168#64) ↦₆₄ v23) ∗
         ((S + 176#64) ↦₆₄ v22) ∗ ((S + 184#64) ↦₆₄ v21) ∗
         ((S + 192#64) ↦₆₄ v20) ∗ ((S + 200#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := Mgf_hasCode
  subst hsp hx0
  wp_sym_steps 12
  exact hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])

theorem split_take (a : BitVec 64) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ bs.drop k) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [pointsToBytes_append, List.length_take, Nat.min_eq_left hk]

theorem rnc1_bounds (len : Nat) : len ≤ rnc1 0 len 0 ∧ rnc1 0 len 0 ≤ len + 8 := by
  unfold rnc1; split <;> split <;> omega

set_option maxHeartbeats 16000000 in
/-- 0x2230c0 to the epilogue: the returned Vec reserved for len bytes and the first len bytes of
the stream copied in. -/
theorem endp (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S tptr c0 c1 c2 : BitVec 64) (bs : List (BitVec 8)) (len off : Nat) (G : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2230c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hx23 : s.readReg64 (.gpr 23#5) = tptr)
    (hbs : len ≤ bs.length) (hlen : len < 2 ^ 20) (hoff : off + len + 8 ≤ 0x1000000)
    (hnext : ∀ s' : State, s'.pc = 0x222f6c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 26#5) →
      s'.readReg64 (.gpr 20#5) = 0#64 → s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len →
      KeepRegsV [21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((S + 48#64) ↦₆₄ BitVec.ofNat 64 (rnc1 0 len 0)) ∗ ((S + 56#64) ↦₆₄ newPtr1 off) ∗
         ((S + 64#64) ↦₆₄ 0#64) ∗ memRegion (S + 72#64) 40 ∗ (newPtr1 off ↦ₛ bs.take len) ∗
         HeapAt (off + rnc1 0 len 0) ∗ stackFrameAt S 112 ∗ anyHeap ∗ G) post) :
    SepWP Harness.Text.textProg target s
      (((S + 48#64) ↦₆₄ c0) ∗ ((S + 56#64) ↦₆₄ c1) ∗ ((S + 64#64) ↦₆₄ c2) ∗
       memRegion (S + 72#64) 40 ∗ (tptr ↦ₛ bs) ∗ HeapAt off ∗ stackFrameAt S 112 ∗ G) post := by
  have hcode := Mgf_hasCode
  obtain ⟨hn1, hn2⟩ := rnc1_bounds len
  subst hsp
  wp_sym_steps 9
  refine SF.pre_eq ?_ (call_dr1 hdr _ (s.sp + 48#64) 1#64 0 0 len off [] rfl (by decide)
    (by omega) (by omega) (by omega)
    (((s.sp + 64#64) ↦₆₄ 0#64) ∗ memRegion (s.sp + 72#64) 40 ∗ (tptr ↦ₛ bs) ∗ G)
    0x2230e4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq, ite_false,
      pointsToBytes_nil, emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 h1pc h1run h1al h1sp hcs1
  try simp only [wp_norm] at h1sp
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setPState, State.sp_setMem,
    reduceCtorEq, ite_false, Nat.sub_self, Nat.sub_zero, memRegion_zero, emp_sepConj, sepConj_emp,
    pointsToBytes_nil, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_take tptr bs len hbs, memRegion_split_le (newPtr1 off) len (rnc1 0 len 0) hn1 (by omega)]
  wp_sym_steps 5
  refine pf (f2 (by sep_focus)) (call_memcpy_n hmc _ (newPtr1 off) tptr (bs.take len) len
    (by simp [List.length_take]; omega) (by omega) _ 0x2230f8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm] using h1al
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [show (Reg.x1) = Reg.gpr 1#5 from rfl]
    simp [wp_norm, k1.1 23#5 (by decide), hx23]
  · simp [wp_norm, k1.1 19#5 (by decide), hx19]
  intro s2 h2pc h2run h2al h2sp hcs2 _
  simp only [wp_norm] at h2sp
  have k2 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs2
  wp_sym_steps 2
  refine SepWP.weaken_pre ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · refine ent2 (A := tptr ↦ₛ List.take len bs) (B := (tptr + BitVec.ofNat 64 len) ↦ₛ List.drop len bs)
      (by sep_focus) (entails_anyHeap _) ?_
    refine ent2 (A := anyHeap) (B := memRegion (newPtr1 off + BitVec.ofNat 64 len) (rnc1 0 len 0 - len))
      (by sep_focus) (entails_anyHeap _) ?_
    sep_entail
  · simp [wp_norm]
  · simp [wp_norm, h2run]
  · unfold State.spAligned at *; simpa [wp_norm] using h2al
  · simp [wp_norm, h2sp, h1sp]
  · simp [wp_norm, k2.1 26#5 (by decide), k1.1 26#5 (by decide)]
  · simp [wp_norm, k2.1 20#5 (by decide)]
  · simp [wp_norm, k2.1 19#5 (by decide), k1.1 19#5 (by decide), hx19]
  · refine KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k1.toV)
      (KeepRegsV.trans ?_ (KeepRegsV.trans (KeepRegsV.mono (by decide) k2.toV) ?_))) <;>
    · refine ⟨fun r hr => ?_, trivial, by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

theorem mr96 (a : BitVec 64) :
    memRegion a 96 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7, ∃∗ c8, ∃∗ c9, ∃∗ c10, ∃∗ c11,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) ∗ ((a + 64#64) ↦₆₄ c8) ∗ ((a + 72#64) ↦₆₄ c9) ∗ ((a + 80#64) ↦₆₄ c10) ∗ ((a + 88#64) ↦₆₄ c11) := by
  rw [memRegion_uncons _ (n := 96) (by decide) (by decide), show (96 : Nat) - 8 = 88 from rfl,
    memRegion_uncons _ (n := 88) (by decide) (by decide), show (88 : Nat) - 8 = 80 from rfl,
    memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem mr96S (S : BitVec 64) :
    memRegion (S + 112#64) 96 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7, ∃∗ c8, ∃∗ c9, ∃∗ c10, ∃∗ c11,
      ((S + 112#64) ↦₆₄ c0) ∗ ((S + 120#64) ↦₆₄ c1) ∗ ((S + 128#64) ↦₆₄ c2) ∗ ((S + 136#64) ↦₆₄ c3) ∗ ((S + 144#64) ↦₆₄ c4) ∗ ((S + 152#64) ↦₆₄ c5) ∗ ((S + 160#64) ↦₆₄ c6) ∗ ((S + 168#64) ↦₆₄ c7) ∗ ((S + 176#64) ↦₆₄ c8) ∗ ((S + 184#64) ↦₆₄ c9) ∗ ((S + 192#64) ↦₆₄ c10) ∗ ((S + 200#64) ↦₆₄ c11) := by
  rw [mr96]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem cells96S (S c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : BitVec 64) :
    (((S + 112#64) ↦₆₄ c0) ∗ ((S + 120#64) ↦₆₄ c1) ∗ ((S + 128#64) ↦₆₄ c2) ∗ ((S + 136#64) ↦₆₄ c3) ∗ ((S + 144#64) ↦₆₄ c4) ∗ ((S + 152#64) ↦₆₄ c5) ∗ ((S + 160#64) ↦₆₄ c6) ∗ ((S + 168#64) ↦₆₄ c7) ∗ ((S + 176#64) ↦₆₄ c8) ∗ ((S + 184#64) ↦₆₄ c9) ∗ ((S + 192#64) ↦₆₄ c10) ∗ ((S + 200#64) ↦₆₄ c11)) ⊢ memRegion (S + 112#64) 96 := by
  rw [mr96S]
  exact Entails.sepExists_right c0 (Entails.sepExists_right c1 (Entails.sepExists_right c2 (Entails.sepExists_right c3 (Entails.sepExists_right c4 (Entails.sepExists_right c5 (Entails.sepExists_right c6 (Entails.sepExists_right c7 (Entails.sepExists_right c8 (Entails.sepExists_right c9 (Entails.sepExists_right c10 (Entails.sepExists_right c11 (Entails.refl _))))))))))))

theorem mr64S (S : BitVec 64) :
    memRegion (S + 48#64) 64 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ((S + 48#64) ↦₆₄ c0) ∗ ((S + 56#64) ↦₆₄ c1) ∗
      ((S + 64#64) ↦₆₄ c2) ∗ memRegion (S + 72#64) 40 := by
  rw [memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl]
  simp only [sepExists_sepConj_right, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells64S (S c0 c1 c2 : BitVec 64) :
    (((S + 48#64) ↦₆₄ c0) ∗ ((S + 56#64) ↦₆₄ c1) ∗ ((S + 64#64) ↦₆₄ c2) ∗ memRegion (S + 72#64) 40)
      ⊢ memRegion (S + 48#64) 64 := by
  rw [mr64S]
  exact Entails.sepExists_right c0 (Entails.sepExists_right c1 (Entails.sepExists_right c2
    (Entails.refl _)))

theorem frame1856 (sp : BitVec 64) :
    stackFrameAt sp 1856 = memRegion (sp - 208#64) 24 ∗ memRegion (sp - 208#64 + 24#64) 24 ∗
      memRegion (sp - 208#64 + 48#64) 64 ∗ memRegion (sp - 208#64 + 112#64) 96 ∗
      stackFrameAt (sp - 208#64) 1648 := by
  rw [show stackFrameAt sp 1856 = _ from stackFrameAt_split sp 208 1648,
    stackFrameAt_eq_memRegion sp 208 (by decide),
    memRegion_split_le _ 24 208 (by decide) (by decide),
    memRegion_split_le (_ + _) 24 (208 - 24) (by decide) (by decide),
    memRegion_split_le (_ + _ + _) 64 (208 - 24 - 24) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem frame1648_112 (S : BitVec 64) :
    stackFrameAt S 1648 = stackFrameAt S 112 ∗ stackFrameAt (S - BitVec.ofNat 64 112) 1536 :=
  stackFrameAt_split S 112 1536

theorem mgf1_eq (seed : List (BitVec 8)) (len : Nat) :
    Spec.mgf1 Spec.sha512 64 seed len = (T seed ((len + 63) / 64)).take len := by
  simp only [Spec.mgf1, T]; rw [show len + 64 - 1 = len + 63 by omega]

set_option maxHeartbeats 16000000 in
/-- The loop from its first iteration: `t` empty. -/
theorem loop0 (hsf : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S seedp : BitVec 64) (seed : List (BitVec 8)) (len off : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222fc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 seed.length)
    (hx21 : s.readReg64 (.gpr 21#5) = seedp)
    (hx24 : s.readReg64 (.gpr 24#5) = 0x2002b0#64)
    (hx28 : s.readReg64 (.gpr 28#5) = 1#64)
    (hx22 : s.readReg64 (.gpr 22#5) = 0#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 1#64)
    (hx27 : s.readReg64 (.gpr 27#5) = 0#64)
    (hsl : seed.length < 2 ^ 24) (hlen : len < 2 ^ 20) (hpos : 0 < len)
    (hbud : off + ((len + 63) / 64) * (3 * seed.length + 1432) + len + 4096 ≤ 0x1000000)
    (hfin : ∀ (s' : State) (tptr : BitVec 64) (tcap off' : Nat),
      s'.pc = 0x2230c0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 23#5) = tptr →
      KeepRegsV [19#5, 20#5, 21#5, 24#5, 26#5, 28#5] s s' →
      64 * ((len + 63) / 64) ≤ tcap → tcap ≤ 128 * ((len + 63) / 64) →
      off' ≤ off + ((len + 63) / 64) * (3 * seed.length + 1048) + 2 * tcap →
      SepWP Harness.Text.textProg target s'
        (LP S tptr seedp seed ((len + 63) / 64) tcap off' F) post) :
    SepWP Harness.Text.textProg target s (LP S 1#64 seedp seed 0 0 off F) post := by
  subst hsp
  exact loop hsf hdr hmc s seedp seed len off F target post hx19 hx20 hx21 hx24 hx28 hsl hlen hbud
    hfin ((len + 63) / 64) 0 s 1#64 0 off (by omega) (by omega) hpc hrun hal rfl
    (by simpa using hx22) hx23 (by simpa using hx27) ⟨fun _ _ => rfl, trivial, rfl⟩
    (by omega) (by omega) (by omega)

set_option maxHeartbeats 16000000 in
/-- 0x222f60 (len = 0) to the return: the empty Vec returned. -/
theorem zcase (s : State) (S rv r0 r1 r2 d0 d1 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222f60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx0 : s.readReg64 (.gpr 0#5) = rv)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 0)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = S + 208#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 48#64) ↦₆₄ 0#64) ∗ ((S + 56#64) ↦₆₄ 1#64) ∗ (rv ↦₆₄ 0#64) ∗ ((rv + 8#64) ↦₆₄ 1#64) ∗
         ((rv + 16#64) ↦₆₄ BitVec.ofNat 64 0) ∗ ((S + 112#64) ↦₆₄ v29) ∗ ((S + 120#64) ↦₆₄ v30) ∗ ((S + 128#64) ↦₆₄ v28) ∗ ((S + 136#64) ↦₆₄ v27) ∗ ((S + 144#64) ↦₆₄ v26) ∗ ((S + 152#64) ↦₆₄ v25) ∗ ((S + 160#64) ↦₆₄ v24) ∗ ((S + 168#64) ↦₆₄ v23) ∗ ((S + 176#64) ↦₆₄ v22) ∗ ((S + 184#64) ↦₆₄ v21) ∗ ((S + 192#64) ↦₆₄ v20) ∗ ((S + 200#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 48#64) ↦₆₄ d0) ∗ ((S + 56#64) ↦₆₄ d1) ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗
         ((rv + 16#64) ↦₆₄ r2) ∗ ((S + 112#64) ↦₆₄ v29) ∗ ((S + 120#64) ↦₆₄ v30) ∗ ((S + 128#64) ↦₆₄ v28) ∗ ((S + 136#64) ↦₆₄ v27) ∗ ((S + 144#64) ↦₆₄ v26) ∗ ((S + 152#64) ↦₆₄ v25) ∗ ((S + 160#64) ↦₆₄ v24) ∗ ((S + 168#64) ↦₆₄ v23) ∗ ((S + 176#64) ↦₆₄ v22) ∗ ((S + 184#64) ↦₆₄ v21) ∗ ((S + 192#64) ↦₆₄ v20) ∗ ((S + 200#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := Mgf_hasCode
  subst hsp
  wp_sym_steps 3
  refine epi _ s.sp rv 0#64 1#64 r0 r1 r2 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 0 F target
    post (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm, hx0]) (by simp [wp_norm]) (by simp [wp_norm, hx19]) ?_
  intro s' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 gv
  exact hnext s' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 (gv.trans (by simp [wp_norm]))

set_option maxHeartbeats 32000000 in
/-- 0x222f9c (len > 0) to the return: the blocks of the stream, then the truncated copy returned. -/
theorem gcase (hsf : subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S rv seedp : BitVec 64) (seed : List (BitVec 8)) (len off : Nat)
    (r0 r1 r2 d0 d1 d2 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222f9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx0 : s.readReg64 (.gpr 0#5) = rv) (hx1 : s.readReg64 (.gpr 1#5) = seedp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 seed.length)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 len)
    (hpos : 0 < len) (hsl : seed.length < 2 ^ 24) (hlen : len < 2 ^ 20)
    (hbud : off + ((len + 63) / 64) * (3 * seed.length + 1432) + len + 4096 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (cap : Nat) (ptr : BitVec 64) (off' : Nat),
      s'.pc = v30 → s'.status = .Running → s'.sp = S + 208#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s → len ≤ cap →
      SepWP Harness.Text.textProg target s'
        ((rv ↦₆₄ BitVec.ofNat 64 cap) ∗ ((rv + 8#64) ↦₆₄ ptr) ∗ ((rv + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
         (ptr ↦ₛ (T seed ((len + 63) / 64)).take len) ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off' ∗
         memRegion S 24 ∗ memRegion (S + 24#64) 24 ∗ memRegion (S + 48#64) 64 ∗
         memRegion (S + 112#64) 96 ∗ stackFrameAt S 1648 ∗ anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((S ↦₆₄ 0#64) ∗ ((S + 8#64) ↦₆₄ 1#64) ∗ ((S + 16#64) ↦₆₄ 0#64) ∗ memRegion (S + 24#64) 24 ∗
       ((S + 48#64) ↦₆₄ d0) ∗ ((S + 56#64) ↦₆₄ d1) ∗ ((S + 64#64) ↦₆₄ d2) ∗
       memRegion (S + 72#64) 40 ∗ ((S + 112#64) ↦₆₄ v29) ∗ ((S + 120#64) ↦₆₄ v30) ∗ ((S + 128#64) ↦₆₄ v28) ∗ ((S + 136#64) ↦₆₄ v27) ∗ ((S + 144#64) ↦₆₄ v26) ∗ ((S + 152#64) ↦₆₄ v25) ∗ ((S + 160#64) ↦₆₄ v24) ∗ ((S + 168#64) ↦₆₄ v23) ∗ ((S + 176#64) ↦₆₄ v22) ∗ ((S + 184#64) ↦₆₄ v21) ∗ ((S + 192#64) ↦₆₄ v20) ∗ ((S + 200#64) ↦₆₄ v19) ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗ ((rv + 16#64) ↦₆₄ r2) ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off ∗
       stackFrameAt S 1648 ∗ F) post := by
  have hcode := Mgf_hasCode
  subst hsp
  wp_sym_steps 9
  refine SepWP.weaken_pre ?_ (loop0 hsf hdr hmc _ s.sp seedp seed len off
    (((s.sp + 112#64) ↦₆₄ v29) ∗ ((s.sp + 120#64) ↦₆₄ v30) ∗ ((s.sp + 128#64) ↦₆₄ v28) ∗ ((s.sp + 136#64) ↦₆₄ v27) ∗ ((s.sp + 144#64) ↦₆₄ v26) ∗ ((s.sp + 152#64) ↦₆₄ v25) ∗ ((s.sp + 160#64) ↦₆₄ v24) ∗ ((s.sp + 168#64) ↦₆₄ v23) ∗ ((s.sp + 176#64) ↦₆₄ v22) ∗ ((s.sp + 184#64) ↦₆₄ v21) ∗ ((s.sp + 192#64) ↦₆₄ v20) ∗ ((s.sp + 200#64) ↦₆₄ v19) ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗ ((rv + 16#64) ↦₆₄ r2) ∗ F) target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hsl hlen hpos hbud ?_)
  · simp only [LP, T, List.range_zero, List.flatMap_nil, pointsToBytes_nil, Nat.mul_zero,
      Nat.sub_zero, memRegion_zero, emp_sepConj, BitVec.add_zero]
    refine ent1 (A := ((s.sp + 48#64) ↦₆₄ d0) ∗ ((s.sp + 56#64) ↦₆₄ d1) ∗ ((s.sp + 64#64) ↦₆₄ d2) ∗
      memRegion (s.sp + 72#64) 40) (by sep_focus) (cells64S s.sp d0 d1 d2) ?_
    refine Entails.trans (add_any _) ?_
    sep_entail
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s' tptr tcap off' h1 h2 h3 h4 h5 hk hc1 hc2 ho
  have hB : ((len + 63) / 64) * (3 * seed.length + 1432) = ((len + 63) / 64) * (3 * seed.length + 1048) + 384 * ((len + 63) / 64) := by
    rw [show 3 * seed.length + 1432 = (3 * seed.length + 1048) + 384 by omega, Nat.mul_add,
      Nat.mul_comm _ 384]
  have hTl := T_length seed ((len + 63) / 64)
  simp only [LP]
  rw [mr64S, frame1648_112]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun e0 => SepWP.exists_elim fun e1 => SepWP.exists_elim fun e2 => ?_
  refine SF.pre_eq (by ac_rfl) (endp hdr hmc s' s.sp tptr e0 e1 e2 (T seed ((len + 63) / 64)) len off'
    ((s.sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
      ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * ((len + 63) / 64))) ∗
      memRegion (tptr + BitVec.ofNat 64 (64 * ((len + 63) / 64))) (tcap - 64 * ((len + 63) / 64)) ∗
      memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) 1536 ∗
      anyHeap ∗ ((s.sp + 112#64) ↦₆₄ v29) ∗ ((s.sp + 120#64) ↦₆₄ v30) ∗ ((s.sp + 128#64) ↦₆₄ v28) ∗ ((s.sp + 136#64) ↦₆₄ v27) ∗ ((s.sp + 144#64) ↦₆₄ v26) ∗ ((s.sp + 152#64) ↦₆₄ v25) ∗ ((s.sp + 160#64) ↦₆₄ v24) ∗ ((s.sp + 168#64) ↦₆₄ v23) ∗ ((s.sp + 176#64) ↦₆₄ v22) ∗ ((s.sp + 184#64) ↦₆₄ v21) ∗ ((s.sp + 192#64) ↦₆₄ v20) ∗ ((s.sp + 200#64) ↦₆₄ v19) ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗ ((rv + 16#64) ↦₆₄ r2) ∗ F) target post h1 h2 h3 h4
    (by rw [hk.1 19#5 (by decide)]; simp [wp_norm, hx19]) h5 (by omega) hlen (by omega) ?_)
  intro s3 g1 g2 g3 g4 g5 g6 g7 g8
  refine SF.pre_eq (by ac_rfl) (epi s3 s.sp rv (BitVec.ofNat 64 (rnc1 0 len 0)) (newPtr1 off')
    r0 r1 r2 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 len
    (((s.sp + 64#64) ↦₆₄ 0#64) ∗ memRegion (s.sp + 72#64) 40 ∗
      (newPtr1 off' ↦ₛ (T seed ((len + 63) / 64)).take len) ∗ HeapAt (off' + rnc1 0 len 0) ∗ stackFrameAt s.sp 112 ∗
      anyHeap ∗ (s.sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
      ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * ((len + 63) / 64))) ∗
      memRegion (tptr + BitVec.ofNat 64 (64 * ((len + 63) / 64))) (tcap - 64 * ((len + 63) / 64)) ∗
      memRegion (s.sp + 24#64) 24 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) 1536 ∗
      anyHeap ∗ F) target post g1 g2 g3 g4
    (by rw [g5, hk.1 26#5 (by decide)]; simp [wp_norm, hx0]) g6 g7 ?_)
  intro s4 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 qv
  refine SepWP.weaken_pre ?_ (hnext s4 (rnc1 0 len 0) (newPtr1 off') (off' + rnc1 0 len 0)
    q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    (qv.trans (g8.2.2.trans (hk.2.2.trans (by simp [wp_norm])))) (rnc1_bounds len).1)
  refine ent1 (A := ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (rnc1 0 len 0)) ∗
    ((s.sp + 56#64) ↦₆₄ newPtr1 off') ∗ ((s.sp + 64#64) ↦₆₄ 0#64) ∗ memRegion (s.sp + 72#64) 40)
    (by sep_focus) (cells64S s.sp _ _ _) ?_
  refine ent1 (A := (s.sp ↦₆₄ BitVec.ofNat 64 tcap) ∗ ((s.sp + 8#64) ↦₆₄ tptr) ∗
    ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (64 * ((len + 63) / 64)))) (by sep_focus) (cells24 s.sp _ _ _) ?_
  refine ent1 (A := ((s.sp + 112#64) ↦₆₄ v29) ∗ ((s.sp + 120#64) ↦₆₄ v30) ∗ ((s.sp + 128#64) ↦₆₄ v28) ∗ ((s.sp + 136#64) ↦₆₄ v27) ∗ ((s.sp + 144#64) ↦₆₄ v26) ∗ ((s.sp + 152#64) ↦₆₄ v25) ∗ ((s.sp + 160#64) ↦₆₄ v24) ∗ ((s.sp + 168#64) ↦₆₄ v23) ∗ ((s.sp + 176#64) ↦₆₄ v22) ∗ ((s.sp + 184#64) ↦₆₄ v21) ∗ ((s.sp + 192#64) ↦₆₄ v20) ∗ ((s.sp + 200#64) ↦₆₄ v19)) (by sep_focus) (cells96S s.sp v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19) ?_
  refine ent2 (A := stackFrameAt s.sp 112) (B := stackFrameAt (s.sp - BitVec.ofNat 64 112) 1536)
    (by sep_focus) (Entails.of_eq (frame1648_112 s.sp).symm) ?_
  refine ent1 (A := memRegion (tptr + BitVec.ofNat 64 (64 * ((len + 63) / 64))) (tcap - 64 * ((len + 63) / 64)))
    (by sep_focus) (entails_anyHeap _) ?_
  refine ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
  refine ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
  sep_entail

/-- mgf1_sha512(seed, len) → Vec: the first len bytes of MGF1-SHA-512 of seed, in a fresh Vec. -/
def mgf1Spec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) where
  pre := fun (rv, seedp, seed, len, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = rv ∧ s0.readReg64 (.gpr 1#5) = seedp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 seed.length ∧
      s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 len ∧ seed.length < 2 ^ 24 ∧ len < 2 ^ 20 ∧
      off + ((len + 63) / 64) * (3 * seed.length + 1432) + len + 4096 ≤ 0x1000000⌝ ∗
    memRegion rv 24 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off ∗ stackFrameAt s0.sp 1856
  post := fun (rv, seedp, seed, len, _off) s0 _ =>
    ∃∗ cap : Nat, ∃∗ ptr : BitVec 64, ∃∗ off' : Nat, ⌜len ≤ cap⌝ ∗
      (rv ↦₆₄ BitVec.ofNat 64 cap) ∗ ((rv + 8#64) ↦₆₄ ptr) ∗ ((rv + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
      (ptr ↦ₛ Spec.mgf1 Spec.sha512 64 seed len) ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off' ∗
      stackFrameAt s0.sp 1856 ∗ anyHeap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem mgf1_ok (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) :
    subroutine_ok Harness.Text.textProg 0x222f30#64 mgf1Spec := by
  have hsf := sf_ok hc hmc hg hdr
  apply subroutine_ok_of_sepWP_init
  rintro ⟨rv, seedp, seed, len, off⟩ R s0 hpc hrun hpre hal
  simp only [mgf1Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hsl, hlen, hbud⟩, hm⟩ := hpre
  rw [frame1856, mr24 rv, mr24 (s0.sp - 208#64), mr64S, mr96S] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, d0, d1, d2, a0, a1, a2, r0, r1, r2, hm⟩ := hm
  have hm2 : s0.mem ⊨ (((s0.sp - 208#64) ↦₆₄ a0) ∗ (((s0.sp - 208#64) + 8#64) ↦₆₄ a1) ∗ (((s0.sp - 208#64) + 16#64) ↦₆₄ a2) ∗ (((s0.sp - 208#64) + 112#64) ↦₆₄ c0) ∗ (((s0.sp - 208#64) + 120#64) ↦₆₄ c1) ∗ (((s0.sp - 208#64) + 128#64) ↦₆₄ c2) ∗ (((s0.sp - 208#64) + 136#64) ↦₆₄ c3) ∗ (((s0.sp - 208#64) + 144#64) ↦₆₄ c4) ∗ (((s0.sp - 208#64) + 152#64) ↦₆₄ c5) ∗ (((s0.sp - 208#64) + 160#64) ↦₆₄ c6) ∗ (((s0.sp - 208#64) + 168#64) ↦₆₄ c7) ∗ (((s0.sp - 208#64) + 176#64) ↦₆₄ c8) ∗ (((s0.sp - 208#64) + 184#64) ↦₆₄ c9) ∗ (((s0.sp - 208#64) + 192#64) ↦₆₄ c10) ∗ (((s0.sp - 208#64) + 200#64) ↦₆₄ c11) ∗ (memRegion ((s0.sp - 208#64) + 24#64) 24 ∗ (((s0.sp - 208#64) + 48#64) ↦₆₄ d0) ∗ (((s0.sp - 208#64) + 56#64) ↦₆₄ d1) ∗
      (((s0.sp - 208#64) + 64#64) ↦₆₄ d2) ∗ memRegion ((s0.sp - 208#64) + 72#64) 40 ∗ (rv ↦₆₄ r0) ∗ ((rv + 8#64) ↦₆₄ r1) ∗ ((rv + 16#64) ↦₆₄ r2) ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapAt off ∗
      stackFrameAt (s0.sp - 208#64) 1648)) ∗ R :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  refine ⟨_, hm2, ?_⟩
  clear hm hm2
  refine pro s0 len (by omega) a0 a1 a2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 _ _ _ hpc hrun hal hx3 ?_
  intro s1 h1pc h1run h1al h1sp h1x19 hk1
  by_cases h0 : len = 0
  · subst h0
    simp only [↓reduceIte] at h1pc
    refine SF.pre_eq (by ac_rfl) (zcase s1 (s0.sp - 208#64) rv r0 r1 r2 d0 d1 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
      (((s0.sp - 208#64) ↦₆₄ 0#64) ∗ (((s0.sp - 208#64) + 8#64) ↦₆₄ 1#64) ∗ (((s0.sp - 208#64) + 16#64) ↦₆₄ 0#64) ∗
      memRegion ((s0.sp - 208#64) + 24#64) 24 ∗ (((s0.sp - 208#64) + 64#64) ↦₆₄ d2) ∗ memRegion ((s0.sp - 208#64) + 72#64) 40 ∗ (seedp ↦ₛ seed) ∗ (0x2002b0#64 ↦ₛ enc64 Spec.SHA512.H0) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
      HeapAt off ∗ stackFrameAt (s0.sp - 208#64) 1648) _ _ h1pc h1run h1al h1sp (by rw [hk1.1 0#5 (by decide), hx0]) h1x19 ?_)
    intro s' q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 qv
    refine SepWP.done q1 q2 ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [mgf1Spec]
      refine Entails.sepExists_right 0 (Entails.sepExists_right 1#64 (Entails.sepExists_right off ?_))
      refine Entails.pure_right (Nat.le_refl 0) ?_
      rw [mgf1_eq, List.take_zero, pointsToBytes_nil, frame1856]
      refine ent1 (A := (((s0.sp - 208#64) + 48#64) ↦₆₄ 0#64) ∗ (((s0.sp - 208#64) + 56#64) ↦₆₄ 1#64) ∗
        (((s0.sp - 208#64) + 64#64) ↦₆₄ d2) ∗ memRegion ((s0.sp - 208#64) + 72#64) 40) (by sep_focus) (cells64S _ _ _ _) ?_
      refine ent1 (A := ((s0.sp - 208#64) ↦₆₄ 0#64) ∗ (((s0.sp - 208#64) + 8#64) ↦₆₄ 1#64) ∗ (((s0.sp - 208#64) + 16#64) ↦₆₄ 0#64))
        (by sep_focus) (cells24 _ _ _ _) ?_
      refine ent1 (A := (((s0.sp - 208#64) + 112#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ (((s0.sp - 208#64) + 120#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ (((s0.sp - 208#64) + 128#64) ↦₆₄ (s0.readReg64 (.gpr 28#5))) ∗ (((s0.sp - 208#64) + 136#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ (((s0.sp - 208#64) + 144#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ (((s0.sp - 208#64) + 152#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ (((s0.sp - 208#64) + 160#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ (((s0.sp - 208#64) + 168#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ (((s0.sp - 208#64) + 176#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ (((s0.sp - 208#64) + 184#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ (((s0.sp - 208#64) + 192#64) ↦₆₄ (s0.readReg64 (.gpr 20#5))) ∗ (((s0.sp - 208#64) + 200#64) ↦₆₄ (s0.readReg64 (.gpr 19#5)))) (by sep_focus) (cells96S _ (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))) ?_
      refine Entails.trans (add_any _) ?_
      sep_entail
    · rw [q3]; exact BitVec.sub_add_cancel _ _
    · exact ⟨q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, qv.trans hk1.2.2⟩
  · simp only [h0, ↓reduceIte] at h1pc
    refine SF.pre_eq (by simp only [sepConj_emp]; ac_rfl) (gcase hsf hdr hmc s1 (s0.sp - 208#64) rv seedp seed len off
      r0 r1 r2 d0 d1 d2 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) emp _ _ h1pc h1run h1al h1sp
      (by rw [hk1.1 0#5 (by decide), hx0]) (by rw [hk1.1 1#5 (by decide), hx1])
      (by rw [hk1.1 2#5 (by decide), hx2]) h1x19 (by omega) hsl hlen hbud ?_)
    intro s' cap ptr off' q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 qv hcap
    refine SepWP.done q1 q2 ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [mgf1Spec]
      refine Entails.sepExists_right cap (Entails.sepExists_right ptr
        (Entails.sepExists_right off' ?_))
      refine Entails.pure_right hcap ?_
      rw [mgf1_eq, frame1856]
      simp only [sepConj_emp]
      sep_entail
    · rw [q3]; exact BitVec.sub_add_cancel _ _
    · exact ⟨q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, qv.trans hk1.2.2⟩

end Harness.Sha2.Mgf
