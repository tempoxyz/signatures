/-
`h_msg::<16>`'s output allocation: the harness's inline bump allocator (`0x22b4b4` to `0x22b500`).
-/
import Harness.Shake.HMsg16Code
import Harness.MemOps
import Harness.Keep
import Harness.Sponge.Finish
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.HMsg16

arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem alloc (hms : MemsetOk) (s : State) (m off : Nat) (hm : 0 < m)
    (hoff : off + m ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b4b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m)
    (hnext : ∀ s1 : State, s1.pc = 0x22b500#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 (.gpr 21#5) = 0x244638#64 + BitVec.ofNat 64 off →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      KeepRegs [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + m)) ∗
         ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ List.replicate m 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
        F) post := by
  have hcode := hMsg16_hasCode
  have h63 : (BitVec.ofNat 64 m).getLsbD 63 = false := by
    simp only [BitVec.getLsbD_ofNat]; simp only [Bool.and_eq_false_iff]; right
    exact Nat.testBit_lt_two_pow (by omega)
  have hc0 : (BitVec.ofNat 64 m == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  wp_sym_step
  try rw [if_neg (by simp [h63])]
  wp_sym_step
  try rw [if_neg (by simp [hc0])]
  have hhi : (16777216#64).ult (BitVec.ofNat 64 off + BitVec.ofNat 64 m) = false := by
    unfold BitVec.ult
    simp only [decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsum : BitVec.ofNat 64 off + BitVec.ofNat 64 m = BitVec.ofNat 64 (off + m) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hptr : BitVec.ofNat 64 off + 2377272#64 = 2377272#64 + BitVec.ofNat 64 off :=
    BitVec.add_comm _ _
  have hhi' : (16777216#64).ult (BitVec.ofNat 64 (off + m)) = false := by
    unfold BitVec.ult
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  have hz : (2377272#64 + BitVec.ofNat 64 off == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  wp_sym_steps 7
  try rw [if_neg (by simp [hhi'])]
  wp_sym_steps 4
  try rw [if_neg (by simp [hz])]
  wp_sym_steps 4
  refine sepWP_of_pre_eq (P' := memRegion (0x244638#64 + BitVec.ofNat 64 off) m ∗
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + m)) ∗ F)) (by ac_rfl) ?_
  refine call_memset hms _ (0x244638#64 + BitVec.ofNat 64 off) 0#8 m (by omega) _ 0x22b4f8#64
    target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KeepRegs.of_calleeSaved (rs := [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5])
    (by decide) hcs
  obtain ⟨c19, c20, c21, _⟩ := hcs
  wp_sym_steps 1
  refine sepWP_of_pre_eq (by ac_rfl) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm, hspf]
  · simp [wp_norm, c21]
  · simp [wp_norm, c19]
  · simp [wp_norm, c20]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

end Harness.Shake.HMsg16
