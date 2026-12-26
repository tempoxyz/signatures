/-
sha256_from's length field (0x21a364 … 0x21a3c0): the 64-bit big-endian bit length
8·(pre + len) appended to the padding buffer, and the padded length / pointer spilled to
sp+0x30 / sp+0x38.
-/
import Harness.Sha2.Sha256FromV3
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256

arm64_proof_prelude

theorem bytes8 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7]) =
      ((a ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗
       ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc]
  rfl

set_option maxHeartbeats 16000000 in
/-- The bytes the code stores are the big-endian 64-bit bit length. -/
theorem len_bytes (T : Nat) (hT : T < 2 ^ 61) :
    [BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3)),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 8),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 16),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 24),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 32),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 40),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 48),
      BitVec.zeroExtend 8 (rev64 (BitVec.ofNat 64 T <<< 3) >>> 56)] =
      Spec.toByte (8 * T) 8 := by
  have h8 : 8 * T = T <<< 3 := by rw [Nat.shiftLeft_eq]; omega
  have hz : ∀ j, 61 ≤ j → T.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) hj))
  rw [h8]
  simp only [Spec.toByte, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.map_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (apply BitVec.eq_of_getLsbD_eq
   intro i hi
   iterate 8 (
     rcases i with _ | i
     · simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, Harness.Adrs.rev64_getLsbD,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, BitVec.getLsbD_zero]
       simp (config := { decide := true }) [hz])
   omega)

/-- The registers len_put keeps (besides fp). -/
abbrev KP : List (BitVec 5) := [4#5, 19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- 0x21a364 to 0x21a3c0: the 8 length bytes appended in the spare capacity. -/
theorem len_put (s : State) (S : BitVec 64) (off0 cap off : Nat) (ptr : BitVec 64)
    (data : List (BitVec 8)) (T : Nat) (c48 c56 : BitVec 64) (R : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a364#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 T) (hT : T < 2 ^ 61)
    (hc : data.length + 8 ≤ cap) (hcap : cap ≤ 512)
    (hnext : ∀ s' : State, s'.pc = 0x21a3c0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (data.length + 8) →
      s'.readReg64 (.gpr 3#5) = 0#64 → s'.readReg64 (.gpr 22#5) = S + 64#64 →
      KeepRegs KP s s' →
      SepWP Harness.Text.textProg target s'
        (VB S off0 cap ptr off (data ++ Spec.toByte (8 * T) 8) ∗
          ((S + 48#64) ↦₆₄ BitVec.ofNat 64 (data.length + 8)) ∗ ((S + 56#64) ↦₆₄ ptr) ∗
          stackFrameAt S 112 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (VB S off0 cap ptr off data ∗ ((S + 48#64) ↦₆₄ c48) ∗ ((S + 56#64) ↦₆₄ c56) ∗
        stackFrameAt S 112 ∗ R) post := by
  have hcode := sf256_hasCode
  subst hsp
  unfold VB
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := 8)
    (k := cap - data.length - 8) (b' := ptr + BitVec.ofNat 64 data.length + 8#64)
    (by omega) rfl (by omega)]
  simp only [sepConj_assoc]
  refine SepWP.memRegion_bytes (ptr + BitVec.ofNat 64 data.length) 8 (by decide)
    (by sep_focus) ?_
  intro bs hbs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 bs hbs
  rw [bytes8]
  simp only [sepConj_assoc]
  wp_sym_steps 23
  have e8 : BitVec.ofNat 64 data.length + 8#64 = BitVec.ofNat 64 (data.length + 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold VB
    rw [← len_bytes T hT, pointsToBytes_append, bytes8, List.length_append, bv_add_nat, e8]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_sub, sepConj_assoc, HeapAt]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm, e8]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.SF256
