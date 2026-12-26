/-
sha512_from's zero-padding loop (0x22192c … 0x221950): push zero bytes onto the Vec until its
length is 112 mod 128, growing it with grow_one when full.
-/
import Harness.Sha2.Sha512FromVec
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF

arm64_proof_prelude

theorem and127 (n : Nat) : BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (127 : Nat) % 2 ^ 64 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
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

set_option maxHeartbeats 4000000 in
theorem z_tail (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22192c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hl : data.length < cap) (hc : cap ≤ 512)
    (hnext : ∀ s' : State,
      s'.pc = (if (data.length + 1) % 128 = 112 then 0x221960#64 else 0x221948#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 1) →
      KeepRegs [19#5, 20#5, 21#5, 24#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap ptr off (data ++ [0#8]) ∗
          ((S + 144#64) ↦₆₄ BitVec.ofNat 64 (data.length + 1)) ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ R)
      post := by
  have hcode := sf_hasCode
  subst hsp
  rw [vb_byte _ _ _ _ _ _ hl (by omega)]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun b => ?_
  have e1 : BitVec.ofNat 64 data.length + 1#64 = BitVec.ofNat 64 (data.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 7
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← vb_put1, e1]
  · simp only [wp_norm, and127]
    rw [beq_nat _ _ (by omega) (by decide)]
    by_cases h : (data.length + 1) % 128 = 112 <;> simp [h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- One pass of the zero loop from its capacity check at 0x221948. -/
theorem z_step (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8))
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221948#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hv : VI off0 cap data.length off ptr) (hn : data.length < 240)
    (hnext : ∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = (if (data.length + 1) % 128 = 112 then 0x221960#64 else 0x221948#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 1) →
      KeepRegs [19#5, 20#5, 21#5, 24#5, 27#5, 28#5] s s' →
      VI off0 cap' (data.length + 1) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (data ++ [0#8]) ∗
          ((S + 144#64) ↦₆₄ BitVec.ofNat 64 (data.length + 1)) ∗ stackFrameAt S 112 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ R) post := by
  have hcode := sf_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  by_cases hfull : data.length = cap
  · rw [vb_full _ _ _ _ _ _ hfull]
    have hnc1 : cap < ncOf1 cap := by unfold ncOf1; split <;> omega
    have hnc2 : 2 * cap ≤ ncOf1 cap := by unfold ncOf1; split <;> omega
    have hnc3 : ncOf1 cap ≤ 480 := by unfold ncOf1; split <;> omega
    wp_sym_steps 5
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_goU8 hg _ (s.sp + 128#64) ptr cap off data hfull (by omega)
      (by omega) (by omega) (memRegion (newPtr1 off0) (off - off0 - cap) ∗
        ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ R) 0x22195c#64 target post
      ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [show s.sp + 128#64 + 8#64 = s.sp + 136#64 by bv_omega]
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
        ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ stackFrameAt s.sp 112 ∗ R)
      (Entails.trans (Entails.of_eq ?_) (Entails.trans (vb_grown s.sp ptr off0 cap off (ncOf1 cap)
        data hfull (by omega) v2 (by omega) v6 (stackFrameAt s.sp 112)
        (((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ R)) (Entails.of_eq ?_))) ?_
    · simp only [State.sp_setPC, State.sp_setPState, State.sp_writeReg64, reduceCtorEq, ite_false]
    · ac_rfl
    have k1 := KeepRegs.of_calleeSaved (rs := [19#5, 20#5, 21#5, 22#5, 24#5, 27#5, 28#5]) (by decide) hcs1
    wp_sym_steps 1
    refine pre_eq ?_ (z_tail _ s.sp off0 (ncOf1 cap) (off + ncOf1 cap) (newPtr1 off) data
      (stackFrameAt s.sp 112 ∗ R) target post ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) ?_)
    · rfl
    · simp [wp_norm]
    · simp [wp_norm, h1run]
    · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
    · simp [wp_norm, h1sp]
    · simp only [wp_norm]; rw [k1.1 22#5 (by decide)]; simp [wp_norm, hx22]
    intro s' hpc' hrun' hal' hsp' hx22' hk'
    refine hnext s' (ncOf1 cap) (off + ncOf1 cap) (newPtr1 off) hpc' hrun' hal' hsp' hx22'
      (KeepRegs.trans ?_ hk') ⟨by omega, by omega, by omega, by omega, v5,
        Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩
    obtain ⟨a1, b1, c1⟩ := k1
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have h1 := a1 r (by rcases hr with h | h | h | h | h | h <;> simp [h])
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h1 ⊢ <;> rw [h1]
    · simp [wp_norm] at b1 ⊢; rw [b1]
    · simp [wp_norm] at c1 ⊢; rw [c1]
  · have hlt : data.length < cap := by omega
    have hne : (BitVec.ofNat 64 data.length != BitVec.ofNat 64 cap) = true := by
      simp only [bne, beq_nat data.length cap (by omega) (by omega)]; simp [hfull]
    unfold VB
    wp_sym_steps 3
    try simp only [hne, ite_true]
    refine pre_eq ?_ (z_tail _ s.sp off0 cap off ptr data (stackFrameAt s.sp 112 ∗ R) target post
      ?_ ?_ ?_ ?_ ?_ hlt v4 ?_)
    · rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hx22]
    intro s' hpc' hrun' hal' hsp' hx22' hk'
    refine hnext s' cap off ptr hpc' hrun' hal' hsp' hx22' (KeepRegs.trans ?_ hk')
      ⟨by omega, v2, v3, v4, v5, v6⟩
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The whole zero loop from 0x221948, m + 1 passes left. -/
theorem z_loop (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (S : BitVec 64) (off0 : Nat) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop) (m : Nat) :
    ∀ (s : State) (cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8)),
    s.pc = 0x221948#64 → s.status = .Running → s.spAligned = true → s.sp = S →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length →
    VI off0 cap data.length off ptr →
    (data.length + m + 1) % 128 = 112 → data.length + m + 1 ≤ 240 → m < 127 →
    (∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = 0x221960#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + m + 1) →
      KeepRegs [19#5, 20#5, 21#5, 24#5, 27#5, 28#5] s s' →
      VI off0 cap' (data.length + m + 1) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (data ++ List.replicate (m + 1) 0#8) ∗
          ((S + 144#64) ↦₆₄ BitVec.ofNat 64 (data.length + m + 1)) ∗ stackFrameAt S 112 ∗ R)
        post) →
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ R) post := by
  induction m with
  | zero =>
    intro s cap off ptr data hpc hrun hal hsp hx22 hv hm hb _ hnext
    refine z_step hg s S off0 cap off ptr data R target post hpc hrun hal hsp hx22 hv (by omega) ?_
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hk' hv'
    rw [if_pos (by omega)] at hpc'
    exact hnext s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hk' hv'
  | succ m ih =>
    intro s cap off ptr data hpc hrun hal hsp hx22 hv hm hb hm1 hnext
    refine z_step hg s S off0 cap off ptr data R target post hpc hrun hal hsp hx22 hv (by omega) ?_
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hk' hv'
    rw [if_neg (by omega)] at hpc'
    have hl : (data ++ [0#8]).length = data.length + 1 := by simp
    refine pre_eq (by rw [hl]) (ih s' cap' off' ptr' (data ++ [0#8]) hpc' hrun' hal' hsp' (by rw [hl]; exact hx22')
      (by rw [hl]; exact hv') (by rw [hl]; omega) (by rw [hl]; omega) (by omega) ?_)
    intro s'' cap'' off'' ptr'' hpc'' hrun'' hal'' hsp'' hx22'' hk'' hv''
    rw [hl] at hx22'' hv''
    refine pre_eq ?_ (hnext s'' cap'' off'' ptr'' hpc'' hrun'' hal'' hsp''
      (by rw [hx22'']; congr 1; omega) (hk'.trans hk'') (by
        rw [show data.length + (m + 1) + 1 = data.length + 1 + m + 1 by omega]; exact hv''))
    rw [hl, List.append_assoc, show data.length + 1 + m + 1 = data.length + (m + 1) + 1 by omega]
    rfl

set_option maxHeartbeats 8000000 in
/-- From 0x221910: push 0x80, then the zero bytes up to length 112 mod 128. -/
theorem z_all (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64) (tail : List (BitVec 8))
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221910#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 tail.length)
    (hx25 : s.readReg64 (.gpr 25#5) = ptr)
    (hv : VI off0 cap tail.length off ptr) (hlt : tail.length < cap) (hrem : tail.length < 128)
    (hnext : ∀ (s' : State) (cap' off' : Nat) (ptr' : BitVec 64),
      s'.pc = 0x221960#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 22#5) =
        BitVec.ofNat 64 (tail.length + 1 + (239 - tail.length) % 128) →
      s'.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) + s.readReg64 (.gpr 21#5) →
      KeepRegs [19#5, 20#5, 21#5, 27#5, 28#5] s s' →
      VI off0 cap' (tail.length + 1 + (239 - tail.length) % 128) off' ptr' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap' ptr' off' (tail ++ [0x80#8] ++ List.replicate ((239 - tail.length) % 128) 0#8) ∗
          ((S + 144#64) ↦₆₄ BitVec.ofNat 64 (tail.length + 1 + (239 - tail.length) % 128)) ∗
          stackFrameAt S 112 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off tail ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
        stackFrameAt S 112 ∗ R) post := by
  have hcode := sf_hasCode
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hv
  subst hsp
  rw [vb_byte _ _ _ _ _ _ hlt (by omega)]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun b => ?_
  have e1 : BitVec.ofNat 64 tail.length + 1#64 = BitVec.ofNat 64 (tail.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (BitVec.ofNat 64 (tail.length + 1) &&& 127#64 == 112#64) =
      decide ((tail.length + 1) % 128 = 112) := by
    rw [and127, beq_nat _ _ (by omega) (by decide)]
  wp_sym_steps 9
  by_cases h : tail.length = 111
  · have hc' : decide ((tail.length + 1) % 128 = 112) = true := by simp; omega
    simp only [hc', ite_true]
    have hk0 : (239 - tail.length) % 128 = 0 := by omega
    refine pre_eq ?_ (hnext _ cap off ptr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [hk0, List.replicate_zero, List.append_nil, ← vb_put1, e1, Nat.add_zero]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hk0]
    · simp [wp_norm]
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
    · rw [hk0]; exact ⟨by omega, v2, v3, v4, v5, v6⟩
  · have hc' : decide ((tail.length + 1) % 128 = 112) = false := by simp; omega
    simp only [hc', ite_false, Bool.false_eq_true]
    have hl : (tail ++ [0x80#8]).length = tail.length + 1 := by simp
    have hk1 : (239 - tail.length) % 128 = ((239 - tail.length) % 128 - 1) + 1 := by omega
    refine pre_eq ?_ (z_loop hg s.sp off0 R target post ((239 - tail.length) % 128 - 1) _ cap off ptr
      (tail ++ [0x80#8]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [← vb_put1, hl, e1]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm, hl]
    · rw [hl]; exact ⟨by omega, v2, v3, v4, v5, v6⟩
    · rw [hl]; omega
    · rw [hl]; omega
    · omega
    intro s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' hk' hv'
    rw [hl, show tail.length + 1 + ((239 - tail.length) % 128 - 1) + 1 =
      tail.length + 1 + (239 - tail.length) % 128 by omega] at hx22' hv'
    refine pre_eq ?_ (hnext s' cap' off' ptr' hpc' hrun' hal' hsp' hx22' ?_ ?_ hv')
    · rw [hl, show tail.length + 1 + ((239 - tail.length) % 128 - 1) + 1 =
        tail.length + 1 + (239 - tail.length) % 128 by omega, ← hk1]
    · rw [hk'.1 24#5 (by decide)]; simp [wp_norm]
    · obtain ⟨a1, b1, c1⟩ := hk'
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have h1 := a1 r (by rcases hr with h | h | h | h | h <;> simp [h])
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h1 ⊢ <;> rw [h1]
      · simp [wp_norm] at b1 ⊢; rw [b1]
      · simp [wp_norm] at c1 ⊢; rw [c1]

end Harness.Sha2.SF
