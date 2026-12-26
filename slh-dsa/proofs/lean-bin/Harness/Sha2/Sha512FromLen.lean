/-
sha512_from's length field (0x22197c … 0x221a04): the 128-bit big-endian bit length
8·(pre + len) appended to the padding buffer.
-/
import Harness.Sha2.Sha512FromV3
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF

arm64_proof_prelude

theorem list16 {α : Type} (bs : List α) (h : bs.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : α,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩

theorem bytes16 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗
       ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗
       ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗
       ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗
       ((a + 15#64) ↦₈ b15)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 16000000 in
/-- The bytes the code stores are the big-endian 128-bit bit length. -/
theorem len_bytes (T : Nat) (hT : T < 2 ^ 64) :
    [BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T >>> 61)), 0#8, 0#8, 0#8,
      BitVec.zeroExtend 8 (rev32_64 (BitVec.ofNat 64 T >>> 61)), 0#8, 0#8,
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T >>> 61) >>> 56),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3)),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 8),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 16),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 24),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 32),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 40),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 48),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 56)] =
      Spec.toByte (8 * T) 16 := by
  have h8 : 8 * T = T <<< 3 := by rw [Nat.shiftLeft_eq]; omega
  have hz : ∀ j, 64 ≤ j → T.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) hj))
  rw [h8]
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.map_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (apply BitVec.eq_of_getLsbD_eq
   intro i hi
   iterate 8 (
     rcases i with _ | i
     · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, Harness.Adrs.rev64_getLsbD, Harness.Adrs.rev32_64_getLsbD,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, BitVec.getLsbD_zero]
       simp (config := { decide := true }) [hz])
   omega)

set_option maxHeartbeats 16000000 in
/-- 0x22197c to 0x221a04: the 16 length bytes appended in the spare capacity. -/
theorem len_put (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64)
    (data : List (BitVec 8)) (T : Nat) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22197c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 T) (hT : T < 2 ^ 64)
    (hc : data.length + 16 ≤ cap) (hcap : cap ≤ 512)
    (hnext : ∀ s' : State, s'.pc = 0x221a04#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 20#5) = 0#64 → s'.readReg64 (.gpr 21#5) = ptr →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (data.length + 16) →
      KeepRegs [19#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap ptr off (data ++ Spec.toByte (8 * T) 16) ∗
          ((S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ stackFrameAt S 112 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
        stackFrameAt S 112 ∗ R) post := by
  have hcode := sf_hasCode
  subst hsp
  unfold VB
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := 16)
    (k := cap - data.length - 16) (b' := ptr + BitVec.ofNat 64 data.length + 16#64)
    (by omega) rfl (by omega)]
  simp only [sepConj_assoc]
  refine SepWP.memRegion_bytes (ptr + BitVec.ofNat 64 data.length) 16 (by decide)
    (by sep_focus) ?_
  intro bs hbs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ :=
    list16 bs hbs
  rw [bytes16]
  simp only [sepConj_assoc]
  wp_sym_steps 34
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold VB
    rw [← len_bytes T hT, pointsToBytes_append, bytes16, List.length_append, bv_add_nat]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_sub, sepConj_assoc]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.SF
