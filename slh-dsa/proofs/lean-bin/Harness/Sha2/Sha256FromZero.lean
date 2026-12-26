/-
sha256_from's zero-padding loop (0x21a61c … 0x21a64c): push zero bytes onto the Vec until its
length is 56 mod 64, growing it with grow_one when full (w4 reloaded from its spill slot
sp+0x24 after the call); and the 0x80 byte before it (0x21a314).
-/
import Harness.Sha2.Sha256FromVec
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256

arm64_proof_prelude

theorem and63 (n : Nat) : BitVec.ofNat 64 n &&& 63#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem beq_nat (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 k) = decide (x = k) := by
  by_cases h : x = k
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 k := by
      intro he; apply h
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at this
      exact this
    simp [h, this]

/-- The registers the tail keeps (besides fp). -/
abbrev KT : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 4000000 in
theorem z_tail (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a61c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hl : data.length < cap) (hc : cap ≤ 512)
    (hnext : ∀ s' : State,
      s'.pc = (if (data.length + 1) % 64 = 56 then 0x21a33c#64 else 0x21a638#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 1) →
      s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) →
      KeepRegs KT s s' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap ptr off (data ++ [0#8]) ∗
          ((S + 80#64) ↦₆₄ BitVec.ofNat 64 (data.length + 1)) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ R)
      post := by
  have hcode := sf256_hasCode
  subst hsp
  rw [vb_byte _ _ _ _ _ _ hl (by omega)]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun b => ?_
  have e1 : BitVec.ofNat 64 data.length + 1#64 = BitVec.ofNat 64 (data.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 7
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← vb_put1, e1]
  · simp only [wp_norm, and63]
    rw [beq_nat _ _ (by omega) (by decide)]
    by_cases h : (data.length + 1) % 64 = 56 <;> simp [h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- One pass of the zero loop from its capacity check at 0x21a638. -/
theorem z_step (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (w : BitVec 32) (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a638#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w)
    (hv : VI off0 cap data.length off ptr) (hn : data.length < 240)
    (hnext : ∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = (if (data.length + 1) % 64 = 56 then 0x21a33c#64 else 0x21a638#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 1) →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs KT s s' →
      VI off0 cap' (data.length + 1) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (data ++ [0#8]) ∗
          ((S + 80#64) ↦₆₄ BitVec.ofNat 64 (data.length + 1)) ∗ stackFrameAt S 112 ∗
          ((S + 36#64) ↦₃₂ w) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ R) post := by
  have hcode := sf256_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  by_cases hfull : data.length = cap
  · rw [vb_full _ _ _ _ _ _ hfull]
    have hnc1 : cap < ncOf1 cap := by unfold ncOf1; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf1 cap := by unfold ncOf1; split <;> omega
    have hnc3 : ncOf1 cap ≤ 480 := by unfold ncOf1; split <;> omega
    wp_sym_steps 5
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_goU8 hg _ (s.sp + 64#64) ptr cap off data hfull (by omega)
      (by omega) (by omega) (memRegion (newPtr1 off0) (off - off0 - cap) ∗
        ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R) 0x21a64c#64
      target post ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s.sp + 64#64 + 8#64 = s.sp + 72#64 by bv_omega]
      simp only [State.sp_setMem, State.sp_setPC, State.sp_setPState, State.sp_writeReg64,
        reduceCtorEq, ite_false]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    intro s1 h1pc h1run h1al h1sp hcs1
    simp only [wp_norm] at h1sp
    refine SepWP.weaken_pre (P' := VB s.sp off0 (ncOf1 cap) (newPtr1 off) (off + ncOf1 cap) data ∗
        ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ stackFrameAt s.sp 112 ∗
        ((s.sp + 36#64) ↦₃₂ w) ∗ R)
      (Entails.trans (Entails.of_eq ?_) (Entails.trans (vb_grown s.sp ptr off0 cap off (ncOf1 cap)
        data hfull (by omega) v2 (by omega) v6 (stackFrameAt s.sp 112)
        (((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R))
        (Entails.of_eq ?_))) ?_
    · simp only [State.sp_setPC, State.sp_setPState, State.sp_writeReg64, reduceCtorEq, ite_false]
    · ac_rfl
    have k1 := KeepRegs.of_calleeSaved
      (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
    wp_sym_steps 2
    refine pre_eq ?_ (z_tail _ s.sp off0 (ncOf1 cap) (off + ncOf1 cap) (newPtr1 off) data
      (stackFrameAt s.sp 112 ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R) target post ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) ?_)
    · rfl
    · simp [wp_norm]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
    · simp [wp_norm, h1sp]
    · simp only [wp_norm]; rw [k1.1 22#5 (by decide)]; simp [wp_norm, hx22]
    intro s' hpc' hrun' hal' hsp' hx22' hx4' hk'
    refine hnext s' (ncOf1 cap) (off + ncOf1 cap) (newPtr1 off) hpc' hrun' hal' hsp' hx22'
      (by rw [hx4']; simp [wp_norm]) (KeepRegs.trans ?_ hk') ⟨by omega, by omega, by omega, by omega, v5,
        Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩
    obtain ⟨a1, b1, c1⟩ := k1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      have h1 := a1 r (by rcases hr with h | h | h | h | h | h | h | h | h <;> simp [h])
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [wp_norm] at h1 ⊢ <;> rw [h1]
    · simp [wp_norm] at b1 ⊢; rw [b1]
    · simp [wp_norm] at c1 ⊢; rw [c1]
  · have hlt : data.length < cap := by omega
    have hne : (BitVec.ofNat 64 data.length != BitVec.ofNat 64 cap) = true := by
      simp only [bne, beq_nat data.length cap (by omega) (by omega)]; simp [hfull]
    unfold VB
    wp_sym_steps 3
    try simp only [hne, ite_true]
    refine pre_eq ?_ (z_tail _ s.sp off0 cap off ptr data
      (stackFrameAt s.sp 112 ∗ ((s.sp + 36#64) ↦₃₂ w) ∗ R) target post
      ?_ ?_ ?_ ?_ ?_ hlt v4 ?_)
    · rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx22]
    intro s' hpc' hrun' hal' hsp' hx22' hx4' hk'
    refine hnext s' cap off ptr hpc' hrun' hal' hsp' hx22' (by rw [hx4']; simp [wp_norm, hx4])
      (KeepRegs.trans ?_ hk') ⟨by omega, v2, v3, v4, v5, v6⟩
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The whole zero loop from 0x21a638, m + 1 passes left. -/
theorem z_loop (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (S : BitVec 64) (off0 : Nat) (w : BitVec 32) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop) (m : Nat) :
    ∀ (s : State) (cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8)),
    s.pc = 0x21a638#64 → s.status = .Running → s.spAligned = true → s.sp = S →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
    s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
    VI off0 cap data.length off ptr →
    (data.length + m + 1) % 64 = 56 → data.length + m + 1 ≤ 240 → m < 63 →
    (∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = 0x21a33c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + m + 1) →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs KT s s' →
      VI off0 cap' (data.length + m + 1) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (data ++ List.replicate (m + 1) 0#8) ∗
          ((S + 80#64) ↦₆₄ BitVec.ofNat 64 (data.length + m + 1)) ∗ stackFrameAt S 112 ∗
          ((S + 36#64) ↦₃₂ w) ∗ R) post) →
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ R) post := by
  induction m with
  | zero =>
    intro s cap off ptr data hpc hrun hal hsp hx22 hx4 hv hm hb _ hnext
    refine z_step hg s S off0 cap off ptr data w R target post hpc hrun hal hsp hx22 hx4 hv
      (by omega) ?_
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hx4' hk' hv'
    rw [if_pos (by omega)] at hpc'
    exact hnext s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hx4' hk' hv'
  | succ m ih =>
    intro s cap off ptr data hpc hrun hal hsp hx22 hx4 hv hm hb hm1 hnext
    refine z_step hg s S off0 cap off ptr data w R target post hpc hrun hal hsp hx22 hx4 hv
      (by omega) ?_
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hx4' hk' hv'
    rw [if_neg (by omega)] at hpc'
    have hl : (data ++ [0#8]).length = data.length + 1 := by simp
    refine pre_eq (by rw [hl]) (ih s' cap' off' ptr' (data ++ [0#8]) hpc' hrun' hal' hsp'
      (by rw [hl]; exact hx22') hx4'
      (by rw [hl]; exact hv') (by rw [hl]; omega) (by rw [hl]; omega) (by omega) ?_)
    intro s'' cap'' off'' ptr'' hpc'' hrun'' hal'' hsp'' hx22'' hx4'' hk'' hv''
    rw [hl] at hx22'' hv''
    refine pre_eq ?_ (hnext s'' cap'' off'' ptr'' hpc'' hrun'' hal'' hsp''
      (by rw [hx22'']; congr 1; omega) hx4'' (hk'.trans hk'') (by
        rw [show data.length + (m + 1) + 1 = data.length + 1 + m + 1 by omega]; exact hv''))
    rw [hl, List.append_assoc, show data.length + 1 + m + 1 = data.length + (m + 1) + 1 by omega]
    rfl

/-- The registers kept from 0x21a314 on. -/
abbrev KTa : List (BitVec 5) := [19#5, 20#5, 23#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 8000000 in
/-- From 0x21a314: push 0x80, then the zero bytes up to length 56 mod 64; x21 += pre and
x24 = the message length on the way. -/
theorem z_all (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (tail : List (BitVec 8))
    (w : BitVec 32) (P Lc : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a314#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 tail.length)
    (hx10 : s.readReg64 (.gpr 10#5) = ptr)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w)
    (hv : VI off0 cap tail.length off ptr) (hlt : tail.length < cap) (hrem : tail.length < 64)
    (hnext : ∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = 0x21a33c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) =
        BitVec.ofNat 64 (tail.length + 1 + (119 - tail.length) % 64) →
      s'.readReg64 (.gpr 24#5) = Lc →
      s'.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) + P →
      s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 w →
      KeepRegs KTa s s' →
      VI off0 cap' (tail.length + 1 + (119 - tail.length) % 64) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (tail ++ [0x80#8] ++ List.replicate ((119 - tail.length) % 64) 0#8) ∗
          ((S + 80#64) ↦₆₄ BitVec.ofNat 64 (tail.length + 1 + (119 - tail.length) % 64)) ∗
          stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ ((S + 40#64) ↦₆₄ P) ∗
          ((S + 56#64) ↦₆₄ Lc) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off tail ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
        stackFrameAt S 112 ∗ ((S + 36#64) ↦₃₂ w) ∗ ((S + 40#64) ↦₆₄ P) ∗
        ((S + 56#64) ↦₆₄ Lc) ∗ R) post := by
  have hcode := sf256_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  rw [vb_byte _ _ _ _ _ _ hlt (by omega)]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun b => ?_
  have e1 : BitVec.ofNat 64 tail.length + 1#64 = BitVec.ofNat 64 (tail.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (BitVec.ofNat 64 (tail.length + 1) &&& 63#64 == 56#64) =
      decide ((tail.length + 1) % 64 = 56) := by
    rw [and63, beq_nat _ _ (by omega) (by decide)]
  wp_sym_steps 9
  by_cases h : tail.length = 55
  · have hc' : decide ((tail.length + 1) % 64 = 56) = true := by simp; omega
    simp only [bne, hc, hc', Bool.not_true, Bool.false_eq_true, ite_false]
    have hk0 : (119 - tail.length) % 64 = 0 := by omega
    wp_sym_steps 1
    refine pre_eq ?_ (hnext _ cap off ptr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [hk0, List.replicate_zero, List.append_nil, ← vb_put1, e1, Nat.add_zero]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp only [wp_norm, h]
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx4]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KTa, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
    · rw [hk0]; exact ⟨by omega, v2, v3, v4, v5, v6⟩
  · have hc' : decide ((tail.length + 1) % 64 = 56) = false := by simp; omega
    simp only [bne, hc, hc', Bool.not_false, ite_true]
    wp_sym_steps 2
    have hl : (tail ++ [0x80#8]).length = tail.length + 1 := by simp
    have hk1 : (119 - tail.length) % 64 = ((119 - tail.length) % 64 - 1) + 1 := by omega
    refine pre_eq ?_ (z_loop hg s.sp off0 w (((s.sp + 40#64) ↦₆₄ P) ∗ ((s.sp + 56#64) ↦₆₄ Lc) ∗ R)
      target post ((119 - tail.length) % 64 - 1) _ cap off ptr
      (tail ++ [0x80#8]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [← vb_put1, hl, e1]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hl]
    · simp [wp_norm, hx4]
    · rw [hl]; exact ⟨by omega, v2, v3, v4, v5, v6⟩
    · rw [hl]; omega
    · rw [hl]; omega
    · omega
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hx4' hk' hv'
    rw [hl, show tail.length + 1 + ((119 - tail.length) % 64 - 1) + 1 =
      tail.length + 1 + (119 - tail.length) % 64 by omega] at hx22' hv'
    refine pre_eq ?_ (hnext s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' ?_ ?_ hx4' ?_ hv')
    · rw [hl, show tail.length + 1 + ((119 - tail.length) % 64 - 1) + 1 =
        tail.length + 1 + (119 - tail.length) % 64 by omega, ← hk1]
    · rw [hk'.1 24#5 (by decide)]; simp [wp_norm]
    · rw [hk'.1 21#5 (by decide)]; simp [wp_norm]
    · obtain ⟨a1, b1, c1⟩ := hk'
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [KTa, List.mem_cons, List.not_mem_nil, or_false] at hr
        have h1 := a1 r (by rcases hr with h | h | h | h | h | h | h <;> simp [h])
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h1 ⊢ <;> rw [h1]
      · simp [wp_norm] at b1 ⊢; rw [b1]
      · simp [wp_norm] at c1 ⊢; rw [c1]

end Harness.Sha2.SF256
