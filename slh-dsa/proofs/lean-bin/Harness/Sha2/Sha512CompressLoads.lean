/-
compress_portable's message loads (0x220e18 … 0x2213ec): sixteen big-endian words from
data[off .. off+128] (behind bounds checks against len), words 0 … 13 stored by scalar rev
to sp + 0x2a0 + 8k, words 14 and 15 through the scratch slots sp … sp + 0x20 and a vector rev64.
-/
import Harness.Sha2.Sha512CompressSched
import Harness.Shake.Adrs
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

theorem hi_false (fs : Nat) (k : BitVec 64) (h : fs + k.toNat < 2 ^ 64) :
    ConditionHolds .HI (addsPState64 (BitVec.ofNat 64 fs) k) = false := by
  rw [conditionHolds_hi_addsPState64]
  have : (BitVec.ofNat 64 fs + k).ult (BitVec.ofNat 64 fs) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, Bool.false_and]

theorem getLsbD_cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (i : Nat) :
    @BitVec.getLsbD 64 (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) i =
    @BitVec.getLsbD (8+8+8+8+8+8+8+8) (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7) i := rfl

/-- The eight byte cells of message word k at p + 8k. -/
def B8 (p : BitVec 64) (k : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : SepProp :=
  ((p + BitVec.ofNat 64 (8 * k)) ↦₈ b0) ∗ ((p + BitVec.ofNat 64 (8 * k + 1)) ↦₈ b1) ∗
  ((p + BitVec.ofNat 64 (8 * k + 2)) ↦₈ b2) ∗ ((p + BitVec.ofNat 64 (8 * k + 3)) ↦₈ b3) ∗
  ((p + BitVec.ofNat 64 (8 * k + 4)) ↦₈ b4) ∗ ((p + BitVec.ofNat 64 (8 * k + 5)) ↦₈ b5) ∗
  ((p + BitVec.ofNat 64 (8 * k + 6)) ↦₈ b6) ∗ ((p + BitVec.ofNat 64 (8 * k + 7)) ↦₈ b7)

set_option maxHeartbeats 16000000 in
theorem word0 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220e18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x220e8c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 off + 8#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 0 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 672#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 0 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 672#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have h9 := hi_false off 9#64 (by simp; omega)
  have u8 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 8#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u16 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 16#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 29
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx22, hx23]) (by simp [wp_norm, hx22]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word1 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220e8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 off + 8#64)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x220ee8#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 1 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 680#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 1 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 680#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u24 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word2 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220ee8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x220f44#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 2 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 688#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 2 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 688#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u32 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 32#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word3 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220f44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x220fa0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 3 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 696#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 3 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 696#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u40 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 40#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word4 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220fa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x220ffc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 4 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 704#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 4 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 704#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u48 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 48#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word5 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220ffc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x221058#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 5 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 712#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 5 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 712#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u56 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 56#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word6 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221058#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x2210b4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 6 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 720#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 6 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 720#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u64 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 64#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word7 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2210b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x221110#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 7 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 728#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 7 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 728#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u72 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 72#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word8 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221110#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x22116c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 8 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 736#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 8 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 736#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u80 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 80#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word9 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22116c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x2211c8#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 9 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 744#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 9 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 744#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u88 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 88#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word10 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2211c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x221224#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 10 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 752#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 10 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 752#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u96 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 96#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word11 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221224#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x221280#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 11 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 760#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 11 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 760#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u104 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 104#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word12 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221280#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x2212dc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 12 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 768#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 12 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 768#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u112 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 112#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word13 (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (w : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2212dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (v : BitVec 64), v = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 →
      s'.pc = 0x221338#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 13 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 776#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 13 b0 b1 b2 b3 b4 b5 b6 b7 ∗ ((s.sp + 776#64) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  have u120 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 120#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero, sepConj_assoc] at hnext ⊢
  wp_sym_steps 23
  refine hnext _ _ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx8]) ?_
  · 
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem word14 (s : State) (data : BitVec 64) (off : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) (v0 v1 v2 v3 w14 w15 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221338#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = data + BitVec.ofNat 64 off)
    (hnext : ∀ (s' : State) (x0 x1 x2 x3 u14 u15 : BitVec 64), u14 = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 → u15 = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 →
      s'.pc = 0x2213f0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = s.sp + 672#64 → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (8 * 0) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (B8 (data + BitVec.ofNat 64 off) 14 b0 b1 b2 b3 b4 b5 b6 b7 ∗ B8 (data + BitVec.ofNat 64 off) 15 c0 c1 c2 c3 c4 c5 c6 c7 ∗
         (s.sp ↦₆₄ x0) ∗ ((s.sp + 8#64) ↦₆₄ x1) ∗ ((s.sp + 16#64) ↦₆₄ x2) ∗ ((s.sp + 24#64) ↦₆₄ x3) ∗
         ((s.sp + 784#64) ↦₆₄ u14) ∗ ((s.sp + 792#64) ↦₆₄ u15) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (B8 (data + BitVec.ofNat 64 off) 14 b0 b1 b2 b3 b4 b5 b6 b7 ∗ B8 (data + BitVec.ofNat 64 off) 15 c0 c1 c2 c3 c4 c5 c6 c7 ∗
       (s.sp ↦₆₄ v0) ∗ ((s.sp + 8#64) ↦₆₄ v1) ∗ ((s.sp + 16#64) ↦₆₄ v2) ∗ ((s.sp + 24#64) ↦₆₄ v3) ∗
       ((s.sp + 784#64) ↦₆₄ w14) ∗ ((s.sp + 792#64) ↦₆₄ w15) ∗ F) post := by
  have hcode := c512_hasCode
  simp only [B8, Nat.reduceMul, Nat.reduceAdd, sepConj_assoc] at hnext ⊢
  wp_sym_steps 46
  refine hnext _ _ _ _ _ _ _ ?_ ?_ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 64, (pure x : Id (BitVec 64)) = x from fun _ => rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp
    simp only [show ∀ x : BitVec 64, (pure x : Id (BitVec 64)) = x from fun _ => rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [getLsbD_cat8]
    simp only [Harness.Adrs.rev64_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
    iterate 64 (rcases i with _ | i; · simp)
    omega
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.C512
