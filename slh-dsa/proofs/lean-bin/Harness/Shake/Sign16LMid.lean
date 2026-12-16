/-
`slh_sign_internal_with::<Shake, 16>`: between the WOTS+ and the authentication-path loops of a
hypertree layer (`0x22aae0` to `0x22ab00`): the WOTS+ signature `Vec` moved from `sp + 0x178`
to `sp + 0x290`, `x26` its length, `x28 = 0` the height.
-/
import Harness.Shake.Sign16LHead
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- What the move keeps. -/
abbrev KMV : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 29#5]

set_option maxHeartbeats 8000000 in
theorem lmid (s : State) (cap ptr len a b c : BitVec 64) (hp : Nat) (hp0 : 0 < hp)
    (hp32 : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aae0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22ab00#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = len → s'.readReg64 (.gpr 28#5) = 0#64 →
      KeepRegsV KMV s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 376#64) ↦₆₄ cap) ∗ ((s.sp + 384#64) ↦₆₄ ptr) ∗ ((s.sp + 392#64) ↦₆₄ len) ∗
         ((s.sp + 656#64) ↦₆₄ cap) ∗ ((s.sp + 664#64) ↦₆₄ ptr) ∗ ((s.sp + 672#64) ↦₆₄ len) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 376#64) ↦₆₄ cap) ∗ ((s.sp + 384#64) ↦₆₄ ptr) ∗ ((s.sp + 392#64) ↦₆₄ len) ∗
       ((s.sp + 656#64) ↦₆₄ a) ∗ ((s.sp + 664#64) ↦₆₄ b) ∗ ((s.sp + 672#64) ↦₆₄ c) ∗
       F) post := by
  have hcode := sign16_hasCode
  have hz : ¬(BitVec.zeroExtend 64 ((BitVec.ofNat 64 hp).truncate 32) == 0#64) = true := by
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate, BitVec.toNat_ofNat]; omega
  wp_sym_steps 6
  try simp only [hx29, hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KMV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Sign16
