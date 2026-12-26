/-
`xmss_pk_from_sig::<16>`'s chain step output: the first 16 bytes of the permuted copy, extracted by
NEON and stored back as the chain value (`0x22c8d0` to `0x22c92c`).
-/
import Harness.Shake.Xpk16Code
import Harness.Shake.Xmss16Out
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Shake.Thash16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

/-- The shift tables `xmss_pk_from_sig` copies to `sp + 64 .. sp + 128` (the same four vectors as
`xmss_node`'s `TabS`, in another order). -/
abbrev TabP (sp : BitVec 64) : SepProp :=
  ((sp + 64#64) ↦₆₄ 0xffffffffffffffe0#64) ∗ ((sp + 72#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
  ((sp + 80#64) ↦₆₄ 0xffffffffffffffd0#64) ∗ ((sp + 88#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
  ((sp + 96#64) ↦₆₄ 0#64) ∗ ((sp + 104#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
  ((sp + 112#64) ↦₆₄ 0xfffffffffffffff0#64) ∗ ((sp + 120#64) ↦₆₄ 0xffffffffffffffe8#64)

set_option maxHeartbeats 80000000 in
theorem fout (s : State) (l0 l1 z0 z1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c8d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 368#64)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if (s.readReg64 (.gpr 29#5)).setWidth 32 + 1#32 = 15#32 then 0x22c930#64
        else 0x22c7f8#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = ((s.readReg64 (.gpr 29#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 624#64) ↦₆₄ l0) ∗ ((s.sp + 632#64) ↦₆₄ l1) ∗ TabP s.sp ∗
         ((s.sp + 368#64) ↦₆₄ c0) ∗ ((s.sp + 376#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 624#64) ↦₆₄ l0) ∗ ((s.sp + 632#64) ↦₆₄ l1) ∗ TabP s.sp ∗
       ((s.sp + 368#64) ↦₆₄ z0) ∗ ((s.sp + 376#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := xpk16_hasCode
  have e1 : s.sp + 368#64 + 256#64 = s.sp + 624#64 := by bv_omega
  have e2 : s.sp + 368#64 + 8#64 = s.sp + 376#64 := by bv_omega
  simp only [TabP] at hnext ⊢
  wp_sym_steps 24
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xpk16
