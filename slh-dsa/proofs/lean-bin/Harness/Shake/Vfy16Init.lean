/-
`slh_verify_with::<Shake, 16>` after `fors_pk_from_sig`: the hypertree loop's setup (`0x232bcc`),
for `d > 0`.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Vfy16Blk
import Harness.Keep
open Arm64 ProofLib

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- What the loop setup leaves alone. -/
abbrev KI : List (BitVec 5) := [19#5, 20#5, 24#5, 26#5, 29#5]

theorem and63 (hp : Nat) (h : hp < 64) :
    BitVec.ofNat 64 hp &&& 63#64 = BitVec.ofNat 64 hp := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64)]
  rw [show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxHeartbeats 16000000 in
/-- `0x232bcc`: `d > 0`, so on to the loop at `0x232bf8` with layer 0, offset 0, the hypertree
signature at `0x1244672 + |SIG_FORS|`, scratch buffer at `sp + 0xa0`, mask `2^hp - 1` in `x28`,
`hp` in `x27`, and the leaf in `x2`. -/
theorem vinit (s : State) (d fs hp leaf : Nat) (hd : 0 < d) (hd32 : d < 2 ^ 32)
    (hhp : hp < 64) (hl : leaf < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232bcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 leaf)
    (hx28 : s.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64))
    (hnext : ∀ s' : State, s'.pc = 0x232bf8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf →
      s'.readReg64 (.gpr 21#5) = s.sp + 160#64 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 23#5) = 0x1244672#64 + BitVec.ofNat 64 fs →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2 ^ hp - 1) →
      KeepRegsV KI s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy16_hasCode
  have hz : (BitVec.ofNat 32 d == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  wp_sym_steps 1
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 10
  rw [w32_of leaf hl, w64_of32 leaf hl, mask_eq hp hhp, and63 hp hhp]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]; bv_omega) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KI, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Vfy16
