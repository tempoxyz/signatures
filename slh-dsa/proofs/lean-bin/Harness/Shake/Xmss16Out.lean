/-
`xmss_node::<16>`'s chain step output: the first 16 bytes of the permuted copy, extracted by
NEON and stored back as the chain value (`0x2252d0` to `0x22532c`).
-/
import Harness.Shake.Xmss16Code
import Harness.Shake.Thash16Out
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Shake.Thash16

namespace Harness.Shake.Xmss16

arm64_proof_prelude

/-- The shift tables `xmss_node` copies to `sp + 32 .. sp + 96`. -/
abbrev TabS (sp : BitVec 64) : SepProp :=
  ((sp + 32#64) ↦₆₄ 0#64) ∗ ((sp + 40#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
  ((sp + 48#64) ↦₆₄ 0xffffffffffffffe0#64) ∗ ((sp + 56#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
  ((sp + 64#64) ↦₆₄ 0xffffffffffffffd0#64) ∗ ((sp + 72#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
  ((sp + 80#64) ↦₆₄ 0xfffffffffffffff0#64) ∗ ((sp + 88#64) ↦₆₄ 0xffffffffffffffe8#64)

set_option hygiene false in
/-- A word the SIMD extraction produces equals the lane it came from, bit by bit. -/
macro "neon_word" : tactic => `(tactic| (
  simp only [List.range', List.foldl_cons, List.foldl_nil, Nat.reduceMul, Nat.reduceAdd]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64 (
    rcases i with _ | i
    · first
        | simp [app_lo, app_hi]; done
        | simp [← BitVec.getLsbD_eq_getElem, getLsbD_app256, getLsbD_app128, BitVec.getLsbD_append,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']; done)
  omega))

set_option maxHeartbeats 80000000 in
theorem fout (s : State) (l0 l1 z0 z1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c444#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if (s.readReg64 (.gpr 24#5)).setWidth 32 + 1#32 = 15#32 then 0x22c4a4#64
        else 0x22c36c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) = ((s.readReg64 (.gpr 24#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦₆₄ l0) ∗ ((s.sp + 584#64) ↦₆₄ l1) ∗ TabS s.sp ∗
         ((s.sp + 320#64) ↦₆₄ c0) ∗ ((s.sp + 328#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 576#64) ↦₆₄ l0) ∗ ((s.sp + 584#64) ↦₆₄ l1) ∗ TabS s.sp ∗
       ((s.sp + 320#64) ↦₆₄ z0) ∗ ((s.sp + 328#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := xmss16_hasCode
  simp only [TabS] at hnext ⊢
  wp_sym_steps 24
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xmss16
