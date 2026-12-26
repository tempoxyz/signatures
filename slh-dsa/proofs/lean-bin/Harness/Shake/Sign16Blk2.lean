import Harness.Shake.Sign16Blk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem add7 (x : Nat) : BitVec.ofNat 64 x + 7#64 = BitVec.ofNat 64 (x + 7) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- What the second block leaves alone. -/
abbrev KdB : List (BitVec 5) := [8#5, 9#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a3dc`: `lb = ⌈h'/8⌉`, the check `md + tb + lb ≤ m`, and the leaf-index loop's setup. -/
theorem sdigB (s : State) (dp : BitVec 64) (bytes : List (BitVec 8)) (X m hp : Nat)
    (hp64 : hp + 7 < 2 ^ 64) (hlb : 0 < (hp + 7) / 8) (hm : X + (hp + 7) / 8 ≤ m)
    (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a3dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 X)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m)
    (hx28 : s.readReg64 (.gpr 28#5) = dp)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22a3fc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (X + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop X).take 0) % 2 ^ 64) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KdB s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign16_hasCode
  wp_sym_steps 5
  simp only [add7, shr3 _ hp64, Vfy16.addN]
  rw [ult_false m _ hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  have hz : (BitVec.ofNat 64 ((hp + 7) / 8) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 1
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, BitVec.add_comm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KdB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Sign16
