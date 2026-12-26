import Harness.Shake.Sign16B2b
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Sign16.B2 Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem mvn_mask (a : Nat) (ha : a < 24) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (~~~BitVec.setWidth 64
      (4294967295#32 <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32)))) =
      BitVec.ofNat 64 (2 ^ a - 1) := by
  have e : (BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32 = a := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  have h1 : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
  rw [h1, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · by_cases h : i < a
    · simp [h, h32, hi]
    · have : i - a < 32 := by omega
      simp [h, h32, hi, this]
  · have : ¬ i < a := by omega
    simp [h32, this]

/-- What the `base_2b` setup leaves alone. -/
abbrev KbE : List (BitVec 5) := [24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a6cc`: spill the leaf mask and index, zero the counters, the digit mask `2^a - 1`, the
dangling buffer pointer `4`, and jump to the loop header. -/
theorem sb2bE (s : State) (w20 w21 u0 u1 : BitVec 64) (a : Nat) (ha : a < 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a6cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = w20) (hx21 : s.readReg64 (.gpr 21#5) = w21)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hnext : ∀ s' : State, s'.pc = 0x22a724#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = 4#64 →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ([] : List Nat).length →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (0 % 2 ^ 32) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (2 ^ a - 1) →
      KeepRegsV KbE s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄ w21) ∗ ((s.sp + 48#64) ↦₆₄ w20) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ u0) ∗ ((s.sp + 48#64) ↦₆₄ u1) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 11
  rw [mvn_mask a ha]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KbE, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 4000000 in
/-- `0x22a6cc → 0x22ac70`: `base_2b` of the FORS part of the digest into the fresh `Vec<u32>` at
`S + 656`: the `k` indices `Spec.base2bGo bytes a k 0 0 0`. -/
theorem sb2b (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (md : BitVec 64) (bytes : List (BitVec 8)) (a k off0 : Nat) (ha : a < 24) (ha0 : 0 < a)
    (hbl : bytes.length < 2 ^ 32) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hheap : off0 + 20 * k + 20 ≤ 0x1000000) (hL : (a * k + 7) / 8 ≤ bytes.length)
    (s : State) (w20 w21 u0 u1 w0 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a6cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = w20) (hx21 : s.readReg64 (.gpr 21#5) = w21)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hnext : ∀ (s' : State) (ptr' : BitVec 64) (cap' g' off' : Nat),
      VecOk ptr' k cap' off0 g' off' →
      s'.pc = 0x22ac70#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = ptr' → KeepRegsV KbE s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 32#64) ↦₆₄ w21) ∗ ((s.sp + 48#64) ↦₆₄ w20) ∗
          VecMemS s.sp ptr' (Spec.base2bGo bytes a k 0 0 0) cap' off0 g' off' ∗
          ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 k) ∗
          stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ u0) ∗ ((s.sp + 48#64) ↦₆₄ u1) ∗
        ((s.sp + 656#64) ↦₆₄ 0#64) ∗ ((s.sp + 664#64) ↦₆₄ 4#64) ∗
        ((s.sp + 672#64) ↦₆₄ w0) ∗ Harness.Alloc.HeapAt off0 ∗
        stackFrameAt s.sp 112 ∗ (md ↦ₛ bytes) ∗ F) post := by
  refine sb2bE s w20 w21 u0 u1 a ha _ target post hpc hrun hal hx20 hx21 hx26 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h8 h19 h20 h21 h22 h23 hk1
  have hok : VecOk 4#64 ([] : List Nat).length 0 off0 0 off0 := by
    refine ⟨by simp, by simp, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  refine sepWP_of_pre_eq ?_ (gb2b_loop hgo md bytes a k off0 ha ha0 hbl hk hheap hL k [] 0 0 0
    s1 4#64 w0 0 0 off0 (((s.sp + 32#64) ↦₆₄ w21) ∗ ((s.sp + 48#64) ↦₆₄ w20) ∗ F) target post
    (by simp) hk0 hok (by omega) (by simp) hpc1 hrun1 hal1 h8 h19 h20 h21
    (by rw [hk1.1 26#5 (by simp), hx26]) (by rw [hk1.1 27#5 (by simp), hx27])
    (by rw [hk1.1 28#5 (by simp), hx28]) h22 h23 (by rw [hk1.1 25#5 (by simp), hx25]) ?_)
  · rw [hsp1]
    simp only [VecMemS, enc, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      memRegion_zero, pointsToBytes_nil, emp_sepConj]
    ac_rfl
  intro s2 ptr' cap' g' off' hok' hpc2 hrun2 hal2 hsp2 h8' hk2
  have hk12 : KeepRegsV KbE s s2 :=
    hk1.trans (KeepRegsV.mono (by simp [KbE]) hk2.toV)
  refine sepWP_of_pre_eq ?_ (hnext s2 ptr' cap' g' off' hok' hpc2 hrun2 hal2
    (hsp2.trans hsp1) h8' hk12)
  rw [hsp1, List.nil_append]; ac_rfl

end Harness.Shake.Sign16
