/-
`fors_pk_from_sig::<16>`'s outputs: the climb step's new node (the first 16 bytes of the permuted
pair copy, extracted by NEON, `0x22bd60` to `0x22bdc4`) and the final 16 output bytes stored byte
by byte to the output pointer saved at `sp + 16` (`0x22be7c` to `0x22bf78`).
-/
import Harness.Shake.Fpk16Code
import Harness.Shake.Thash16Out
import Harness.Shake.Xmss16Out
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Shake.Thash16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The shift tables `fors_pk_from_sig` copies to `sp + 48 .. sp + 112`. -/
abbrev TabF (sp : BitVec 64) : SepProp :=
  ((sp + 48#64) ↦₆₄ 0xffffffffffffffe0#64) ∗ ((sp + 56#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
  ((sp + 64#64) ↦₆₄ 0xffffffffffffffd0#64) ∗ ((sp + 72#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
  ((sp + 80#64) ↦₆₄ 0#64) ∗ ((sp + 88#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
  ((sp + 96#64) ↦₆₄ 0xfffffffffffffff0#64) ∗ ((sp + 104#64) ↦₆₄ 0xffffffffffffffe8#64)

set_option maxHeartbeats 80000000 in
/-- The climb step's output: the new node at `sp + 400`, `x26 := w21`, and the loop test
`x19 = a`. -/
theorem pout (s : State) (l0 l1 z0 z1 a : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bd60#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if s.readReg64 (.gpr 19#5) = a then 0x22bdc4#64 else 0x22ba90#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = ((s.readReg64 (.gpr 21#5)).setWidth 32).setWidth 64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 672#64) ↦₆₄ l0) ∗ ((s.sp + 680#64) ↦₆₄ l1) ∗ TabF s.sp ∗
         ((s.sp + 120#64) ↦₆₄ a) ∗
         ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 672#64) ↦₆₄ l0) ∗ ((s.sp + 680#64) ↦₆₄ l1) ∗ TabF s.sp ∗
       ((s.sp + 120#64) ↦₆₄ a) ∗
       ((s.sp + 400#64) ↦₆₄ z0) ∗ ((s.sp + 408#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [TabF] at hnext ⊢
  wp_sym_steps 25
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

set_option maxHeartbeats 80000000 in
theorem out_raw (s : State) (out l0 l1 z0 z1 : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22be7c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ (s' : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8) (z0' z1' : BitVec 64),
      d0 = l0.extractLsb' 0 8 →
      d1 = l0.extractLsb' 8 8 →
      d2 = l0.extractLsb' 16 8 →
      d3 = l0.extractLsb' 24 8 →
      d4 = l0.extractLsb' 32 8 →
      d5 = l0.extractLsb' 40 8 →
      d6 = l0.extractLsb' 48 8 →
      d7 = l0.extractLsb' 56 8 →
      d8 = l1.extractLsb' 0 8 →
      d9 = l1.extractLsb' 8 8 →
      d10 = l1.extractLsb' 16 8 →
      d11 = l1.extractLsb' 24 8 →
      d12 = l1.extractLsb' 32 8 →
      d13 = l1.extractLsb' 40 8 →
      d14 = l1.extractLsb' 48 8 →
      d15 = l1.extractLsb' 56 8 →
      s'.pc = 0x22bf78#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
      (((s.sp + 672#64) ↦₆₄ l0) ∗ ((s.sp + 680#64) ↦₆₄ l1) ∗ Tables2 ∗
       ((s.sp + 176#64) ↦₆₄ z0') ∗ ((s.sp + 184#64) ↦₆₄ z1') ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 672#64) ↦₆₄ l0) ∗ ((s.sp + 680#64) ↦₆₄ l1) ∗ Tables2 ∗
       ((s.sp + 176#64) ↦₆₄ z0) ∗ ((s.sp + 184#64) ↦₆₄ z1) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       (out ↦₈ c0) ∗
       ((out + 1#64) ↦₈ c1) ∗
       ((out + 2#64) ↦₈ c2) ∗
       ((out + 3#64) ↦₈ c3) ∗
       ((out + 4#64) ↦₈ c4) ∗
       ((out + 5#64) ↦₈ c5) ∗
       ((out + 6#64) ↦₈ c6) ∗
       ((out + 7#64) ↦₈ c7) ∗
       ((out + 8#64) ↦₈ c8) ∗
       ((out + 9#64) ↦₈ c9) ∗
       ((out + 10#64) ↦₈ c10) ∗
       ((out + 11#64) ↦₈ c11) ∗
       ((out + 12#64) ↦₈ c12) ∗
       ((out + 13#64) ↦₈ c13) ∗
       ((out + 14#64) ↦₈ c14) ∗
       ((out + 15#64) ↦₈ c15) ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [Tables2]
  wp_sym_steps 63
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  iterate 16 (· neon_byte)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Fpk16
