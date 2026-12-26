/-
`slh_sign_internal_with::<Shake, 16>`: the end of a hypertree layer after the authentication
path (`0x22ab5c` to `0x22abd0`): below the top layer, the next root by
`xmss_pk_from_sig::<16>` into `sp + 0x290`; at the top, the root copied there.
-/
import Harness.Shake.Sign16LMid
import Harness.Shake.Ht16Loop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem lt_w28 (L : Nat) (hL : L + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 L) + 1#32 = BitVec.ofNat 32 (L + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem lt_ule (L d : Nat) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) :
    (BitVec.ofNat 32 d).ule (BitVec.ofNat 32 (L + 1)) = decide (d ≤ L + 1) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hd]

/-- What the tail keeps. -/
abbrev KLT : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- Below the top layer: the arguments of `xmss_pk_from_sig::<16>` and the call. -/
theorem ltA (s : State) (L d hp : Nat) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hLd : L + 1 < d)
    (hp32 : hp < 2 ^ 32) (tree : BitVec 64) (z : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22c650#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x22abc0#64 →
      s'.readReg64 (.gpr 0#5) = s.sp + 656#64 →
      s'.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp →
      (s'.readReg64 (.gpr 2#5)).truncate 32 = (s.readReg64 (.gpr 25#5)).truncate 32 →
      s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 27#5) →
      s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 26#5) →
      s'.readReg64 (.gpr 5#5) = s.sp + 336#64 →
      s'.readReg64 (.gpr 6#5) = s.sp + 280#64 →
      s'.readReg64 (.gpr 7#5) = tree →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L + 1) →
      KeepRegsV KLT s s' →
      SepWP Harness.Text.textProg target s'
        ((s.sp ↦₃₂ BitVec.ofNat 32 L) ∗ ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((s.sp ↦₃₂ z) ∗ ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 5
  simp only [lt_w28 L hL, lt_ule L d hL hd, show ¬ d ≤ L + 1 by omega, decide_false,
    Bool.false_eq_true, ite_false]
  have e1 : BitVec.setWidth 64 (BitVec.ofNat 32 hp) = BitVec.ofNat 64 hp := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e3 : BitVec.setWidth 64 (BitVec.ofNat 32 (L + 1)) = BitVec.ofNat 64 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e2 : (BitVec.ofNat 64 L).truncate 32 = BitVec.ofNat 32 L := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  wp_sym_steps 10
  try simp only [e2, BitVec.truncate, BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by omega)]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx29, e1])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx23, e3])
    ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KLT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- What the top-layer copy keeps. -/
abbrev KLC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- At the top layer: the root copied from `sp + 0x150` to `sp + 0x290`. -/
theorem ltB (s : State) (L d : Nat) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hLd : d ≤ L + 1)
    (r0 r1 a b : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hnext : ∀ s' : State, s'.pc = 0x22abd0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L + 1) →
      KeepRegsV KLC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
         ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
       ((s.sp + 656#64) ↦₆₄ a) ∗ ((s.sp + 664#64) ↦₆₄ b) ∗ F) post := by
  have hcode := sign16_hasCode
  have e3 : BitVec.setWidth 64 (BitVec.ofNat 32 (L + 1)) = BitVec.ofNat 64 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  wp_sym_steps 5
  simp only [lt_w28 L hL, lt_ule L d hL hd, show d ≤ L + 1 from hLd, decide_true, ite_true]
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx23, e3]) ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KLC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Sign16
