/-
`slh_sign_internal::<16>`'s NEON extraction of a WOTS+ hash result into the chain value at
`sp + 0x190` in the hypertree loop: after the secret-key PRF (`0x22a8c0`, with the digit load and
`cbz`) and after a chain step (`0x22aa04`, with the step counter and `b.ne`).
-/
import Harness.Shake.Sign16Fin
import Harness.Shake.Fpk16Base
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16

namespace Harness.Shake.Sign16

arm64_proof_prelude

set_option maxHeartbeats 80000000 in
/-- `0x22a8c0`: the NEON extraction of the secret key into the chain value at `sp + 0x190`, chain
`c`'s digit `dv` loaded into `x27` from the digits at `dp` (`sp + 0xa0`), and `cbz` on it. -/
theorem wneonP (s : State) (l0 l1 z0 z1 dp : BitVec 64) (dv : BitVec 32) (c : Nat)
    (hc : c < 2 ^ 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a8c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if dv = 0#32 then 0x22aa6c#64 else 0x22a924#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 dv →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ TabG s.sp ∗
         ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
         ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ TabG s.sp ∗
       ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
       ((s.sp + 400#64) ↦₆₄ z0) ∗ ((s.sp + 408#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [TabG] at hnext ⊢
  rw [← Fpk16.shl2 c (by omega)] at hnext ⊢
  wp_sym_steps 25
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · have hz : BitVec.setWidth 64 dv = 0#64 ↔ dv = 0#32 := by
      constructor
      · intro e; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_setWidth] at this; have hlt := dv.isLt
        simp only [BitVec.toNat_ofNat] at this ⊢; omega
      · intro e; subst e; rfl
    by_cases h : dv = 0#32 <;> simp [wp_norm, h, hz]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 80000000 in
/-- `0x22aa04`: the NEON extraction of the new chain value into `sp + 0x190`, the step counter
`x26` incremented and compared with the digit in `x27`, the tree reloaded into `x29`. -/
theorem wneonC (s : State) (l0 l1 z0 z1 tree : BitVec 64) (j dg : Nat) (hj : j < dg)
    (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aa04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if j + 1 = dg then 0x22aa6c#64 else 0x22a928#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 29#5) = tree →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ TabG s.sp ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗
         ((s.sp + 400#64) ↦₆₄ c0) ∗ ((s.sp + 408#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ TabG s.sp ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗
       ((s.sp + 400#64) ↦₆₄ z0) ∗ ((s.sp + 408#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [TabG] at hnext ⊢
  wp_sym_steps 26
  have hj1 : BitVec.setWidth 32 (BitVec.ofNat 64 j) + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [hj1]
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · have hiff : BitVec.ofNat 32 (j + 1) = BitVec.ofNat 32 dg → j + 1 = dg := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    by_cases h : j + 1 = dg
    · simp [h]
    · rw [if_neg h, if_neg (fun e => h (hiff e))]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · apply BitVec.eq_of_toNat_eq
    simp [wp_norm, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign16
