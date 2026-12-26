import Harness.Shake.Sign16Dig
import Harness.Shake.Ht16Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem tr32 (x : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem s64 (x : Nat) (h : x < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem shr3 (x : Nat) (h : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 3 = BitVec.ofNat 64 (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem and7 (x : Nat) : (BitVec.ofNat 64 x &&& 7#64) = BitVec.ofNat 64 (x % 2 ^ 64 % 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem md_cinc (x : Nat) (hx : x + 7 < 2 ^ 64) :
    (if (BitVec.ofNat 64 x &&& 7#64 == 0#64) = true then BitVec.ofNat 64 x >>> 3
      else BitVec.ofNat 64 x >>> 3 + 1#64) = BitVec.ofNat 64 ((x + 7) / 8) := by
  rw [and7, shr3 x (by omega), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  by_cases h8 : x % 8 = 0
  · rw [h8]; simp only [beq_self_eq_true, ite_true]; congr 1; omega
  · have : (BitVec.ofNat 64 (x % 8) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    rw [this]; simp only [Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem hd_eq (h hp : Nat) (hhp : hp ≤ h) (hh : h < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 h - BitVec.ofNat 32 hp) = BitVec.ofNat 64 (h - hp) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : h < 2 ^ 32), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32)]
  omega

theorem ult_false (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : y ≤ x) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    decide_eq_false_iff_not, Nat.not_lt]; exact h

/-- What the first block leaves alone. -/
abbrev KdA : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a380`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, the spill of the
parameter pointer, and the tree-index loop's setup. -/
theorem sdigA (s : State) (P dp z38 : BitVec 64) (m h hp a k : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) (htb : 0 < (h - hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a380#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = P)
    (hnext : ∀ s' : State, s'.pc = 0x22a3cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt ([] : List (BitVec 8)) % 2 ^ 64) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a * k + 7) / 8 + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 13#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 28#5) = dp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp →
      KeepRegsV KdA s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
         ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
         ((s.sp + 232#64) ↦₆₄ dp) ∗ ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((s.sp + 56#64) ↦₆₄ P) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((P + 24#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((P + 28#64) ↦₃₂ BitVec.ofNat 32 a) ∗ ((P + 32#64) ↦₃₂ BitVec.ofNat 32 k) ∗
       ((s.sp + 232#64) ↦₆₄ dp) ∗ ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((s.sp + 56#64) ↦₆₄ z38) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 14
  simp only [Vfy16.z32 a ha, Vfy16.z32 k hk, Vfy16.z32 hp (by omega), s64 a ha, s64 k hk,
    hd_eq h hp hhp (by omega), Vfy16.mulN a k (by omega), md_cinc (a * k) (by omega), Vfy16.addN,
    shr3 _ (by omega : h - hp + 7 < 2 ^ 64)]
  rw [ult_false m _ hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  have hz : (BitVec.ofNat 64 ((h - hp + 7) / 8) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 1
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KdA, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign16

