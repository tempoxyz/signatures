/-
`slh_sign_internal::<16>` after `fors_pk_from_sig` (`0x227f68` to `0x2280e4`): the FORS public key
copied into the hypertree's root variable at `sp + 0x188`, the empty hypertree signature `Vec<u8>`
at `sp + 0x170`, and `d` saved at `sp + 0x4c`.
-/
import Harness.Shake.Sig16FOuter
import Harness.Shake.Xpk16Load
open Arm64 ProofLib KeccakBin KeccakBin.Round

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the copy keeps. -/
abbrev KH : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 28#5]

set_option maxHeartbeats 64000000 in
theorem hpk (s : State) (P : BitVec 64) (n m h d hp a k : Nat) (z0 z1 z2 z3 z4 : BitVec 64)
    (o : BitVec 32) (pk : List (BitVec 8)) (hpk : pk.length = 16) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227f68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 320#64)
    (hnext : ∀ s' : State, s'.pc = 0x2280e4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = 0#64 → s'.readReg64 (.gpr 27#5) = 1#64 →
      KeepRegs KH s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ pk) ∗ ((s.sp + 368#64) ↦₆₄ 0#64) ∗ ((s.sp + 376#64) ↦₆₄ 1#64) ∗
         ((s.sp + 384#64) ↦₆₄ 0#64) ∗ ((s.sp + 392#64) ↦ₛ pk) ∗ ((s.sp + 48#64) ↦₆₄ P) ∗
         Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 76#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ pk) ∗
       ((s.sp + 368#64) ↦₆₄ z0) ∗ ((s.sp + 376#64) ↦₆₄ z1) ∗ ((s.sp + 384#64) ↦₆₄ z2) ∗
       ((s.sp + 392#64) ↦₆₄ z3) ∗ ((s.sp + 400#64) ↦₆₄ z4) ∗ ((s.sp + 48#64) ↦₆₄ P) ∗
       Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 76#64) ↦₃₂ o) ∗ F) post := by
  have hcode := sig16_hasCode
  match pk, hpk with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
  simp only [Vfy16.Prm] at hnext ⊢
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 44
  have hz : ¬(BitVec.zeroExtend 64 (BitVec.ofNat 32 d) == 0#64) = true := by
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_ofNat]; omega
  simp only [hz]
  have e := Xpk16.pair_bytes (s.sp + 392#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  simp only [Xpk16.pk8, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at e
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [← e]; simp only [sepConj_assoc]
  · simp only [KH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.Sig16
