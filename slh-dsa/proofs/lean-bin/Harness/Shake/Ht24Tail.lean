/-
The hypertree loop of `slh_verify_with::<Shake, 24>` (`0x232f8c`), after `xmss_pk_from_sig`: the
new node copied from `sp + 0x98` to `sp + 0x80`, the layer counter and signature offset advanced,
the next leaf and tree, and the loop branch.
-/
import Harness.Shake.Vfy24Code
import Harness.Shake.Ht16Tail
import Harness.Shake.Climb24
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Climb24 Harness.Shake.Ht16

namespace Harness.Shake.Ht24

arm64_proof_prelude

/-- What the loop tail leaves alone. -/
abbrev KT : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 26#5, 27#5, 28#5, 29#5]

theorem tree_lsr64_mask (t hp : Nat) (ht : t < 2 ^ 64) (hp64 : hp < 64) :
    BitVec.ofNat 64 t >>> ((BitVec.ofNat 64 hp &&& 63#64).toNat % 64) =
      BitVec.ofNat 64 (t >>> hp) := by
  have hmask : (BitVec.ofNat 64 hp &&& 63#64).toNat % 64 = hp := by
    have h1 : (BitVec.ofNat 64 hp).toNat = hp := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 hp &&& 63#64).toNat = hp % 64 := by
      rw [BitVec.toNat_and, h1]
      exact Nat.and_two_pow_sub_one_eq_mod hp 6
    rw [h2, Nat.mod_eq_of_lt hp64, Nat.mod_eq_of_lt hp64]
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)).symm

set_option maxHeartbeats 64000000 in
/-- `0x232fc4`: the node at `sp + 0x98` gathered into `sp + 0x80`, `j + 1`, the next offset,
leaf and tree, and the loop branch on `j + 1 = d`. -/
theorem vtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 24)
    (hnode : node.length = 24) (j d X t hp : Nat) (hj : j + 1 < 2 ^ 32) (hd : d < 2 ^ 32)
    (hX : (j + 1) * X < 2 ^ 64) (ht : t < 2 ^ 64) (hp32 : hp ≤ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232fc4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = s.sp + 152#64)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (j * X))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hnext : ∀ s' : State, s'.pc = (if j + 1 = d then 0x2330c4#64 else 0x232f8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((j + 1) * X) →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (t >>> hp) →
      KeepRegsV KT s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 128#64) ↦ₛ out) ∗ ((s.sp + 152#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 128#64) ↦ₛ node) ∗ ((s.sp + 152#64) ↦ₛ out) ∗ F) post := by
  have hcode := Vfy24.vfy24_hasCode
  have hleaf := leaf_and64 t hp ht hp32
  have hhi := leaf_hi_zero t hp hp32
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, rfl⟩ := Climb24.len24 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, rfl⟩ := Climb24.len24 node hnode
  rw [Climb24.split24 (s.sp + 128#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 64
  rw [pointsTo64_eq_pointsToBytes (s.sp + 128#64),
    pointsTo64_eq_pointsToBytes (s.sp + 136#64), pointsTo64_eq_pointsToBytes (s.sp + 144#64)]
  first | rw [Ht16.gather_lo] | rw [Ht16.gather_mid] | rw [Climb24.gather_lo] | rw [Climb24.gather_hi]
  first | rw [Ht16.gather_lo] | rw [Ht16.gather_mid] | rw [Climb24.gather_lo] | rw [Climb24.gather_hi]
  first | rw [Ht16.gather_lo] | rw [Ht16.gather_mid] | rw [Climb24.gather_lo] | rw [Climb24.gather_hi]
  rw [succ_ofNat, bne_pc d (j + 1) (by omega) (by omega), tree_lsr64_mask t hp ht (by omega)]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [Climb24.split24 (s.sp + 128#64)]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  · simp only [wp_norm]
    rw [add_ofNat _ _ (by rw [Nat.succ_mul] at hX; exact hX), Nat.succ_mul]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Ht24
