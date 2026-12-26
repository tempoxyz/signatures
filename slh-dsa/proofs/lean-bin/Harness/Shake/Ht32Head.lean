/-
The hypertree loop of `slh_verify_with::<Shake, 32>` (`0x23336c`), up to the call: the bounds check
on the next XMSS signature and the arguments of `xmss_pk_from_sig::<32>`.
-/
import Harness.Shake.Ht32Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Climb16 Harness.Shake.Ht16

namespace Harness.Shake.Ht32

arm64_proof_prelude

/-- What the loop head leaves alone. -/
abbrev KH : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x23336c` to the `bl`: `j * X + X ≤ R` passes both checks, then `out = sp + 0xa0`,
`h'`, the leaf, the `j`-th signature, `X`, the node at `sp + 0x80`, `PK.seed`, the tree, and the
layer `j` in the stack slot. -/
theorem vhead (s : State) (sigb : BitVec 64) (j X R hp : Nat) (l0 : BitVec 32)
    (hR : j * X + X ≤ R) (hR64 : R < 2 ^ 64) (hj : j < 2 ^ 32) (hp32 : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23336c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j * X))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 R)
    (hx24 : s.readReg64 (.gpr 24#5) = sigb)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s1 : State, s1.pc = 0x231500#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x2333a4#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 160#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp →
      s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 3#5) = sigb + BitVec.ofNat 64 (j * X) →
      s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 X → s1.readReg64 (.gpr 5#5) = s.sp + 128#64 →
      s1.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 21#5) →
      s1.readReg64 (.gpr 7#5) = s.readReg64 (.gpr 22#5) → KeepRegsV KH s s1 →
      SepWP Harness.Text.textProg target s1 ((s.sp ↦₃₂ BitVec.ofNat 32 j) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((s.sp ↦₃₂ l0) ∗ F) post := by
  have hcode := Vfy32.vfy32_hasCode
  have hX : j * X + X < 2 ^ 64 := by omega
  have hc : BitVec.ofNat 64 X + BitVec.ofNat 64 (j * X) = BitVec.ofNat 64 (j * X + X) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : (BitVec.ofNat 64 (j * X + X)).ult (BitVec.ofNat 64 X) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hlo2 : (BitVec.ofNat 64 R).ult (BitVec.ofNat 64 (j * X + X)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 14
  rw [trunc_ofNat j hj]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]; exact w64_of32 hp hp32) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Ht32
