import Harness.Shake.Sign16Blk2
import Harness.Shake.Kg16Frame
import Harness.Shake.Xmss16Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- The FORS address type word in `.rodata`. -/
abbrev TypS : SepProp := (0x2001c0#64 ↦₆₄ᵣ 0x300000000#64)

theorem lsl_lsr (T hd : Nat) (hT : T < 2 ^ 64) (hd0 : 0 < hd) (hd64 : hd ≤ 64) :
    BitVec.ofNat 64 T <<< ((64 - hd) % 64) >>> ((64 - hd) % 64) = BitVec.ofNat 64 (T % 2 ^ hd) := by
  rcases Nat.lt_or_ge hd 64 with h | h
  · rw [Nat.mod_eq_of_lt (by omega : 64 - hd < 64)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hT]
    have e : 2 ^ 64 = 2 ^ hd * 2 ^ (64 - hd) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have : T % 2 ^ hd < 2 ^ hd := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))]
  · have : hd = 64 := by omega
    subst this
    simp [Nat.mod_eq_of_lt hT]

theorem neg_sh (hd : Nat) (hd0 : 0 < hd) (hd64 : hd ≤ 64) :
    (BitVec.zeroExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 hd))).toNat % 64 =
      (64 - hd) % 64 := by
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : hd < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hd < 2 ^ 32)]
  omega

theorem neg_sh' (hd : Nat) (hd0 : 0 < hd) (hd64 : hd ≤ 64) :
    (BitVec.setWidth 64 (0#32 - BitVec.setWidth 32 (BitVec.ofNat 64 hd))).toNat % 64 =
      (64 - hd) % 64 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : hd < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hd < 2 ^ 32)]
  omega

theorem split32 (a : BitVec 64) (hi lo : BitVec 32) :
    (a ↦₆₄ (hi ++ lo)) = ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) := (Xmss16.merge32 a lo hi).symm

theorem mask_eq (hp : Nat) (hp64 : hp < 64) :
    ~~~(18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64)) = BitVec.ofNat 64 (2 ^ hp - 1) := by
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hp64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < hp <;> simp [h, hi] <;> omega

theorem mask_not (hp : Nat) (hp64 : hp < 64) :
    18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64) = ~~~(BitVec.ofNat 64 (2 ^ hp - 1)) := by
  rw [← mask_eq hp hp64, BitVec.not_not]

theorem typ_eq : (0x300000000#64 : BitVec 64) = (3#32 ++ 0#32) := by decide

/-- What the third block leaves alone. -/
abbrev KC : List (BitVec 5) := [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 32000000 in
/-- `0x22a40c`: the leaf index (the low `h'` bits of the second integer), the tree index (the low
`h - h'` bits of the first), the FORS address at `sp + 0xf8` and its copy at `sp + 0x1c0`, the
copy of `PK.seed` at `sp + 0x118`, the empty index vector at `sp + 0x290`, and the branch on
`k ≠ 0`. -/
theorem sdigC (s : State) (pad u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64)
    (v0 v1 v2 : BitVec 32) (g0 g1 g2 g3 g4 g5 g6 g7 : BitVec 16)
    (L T hp hd k : Nat) (hL : L < 2 ^ 64) (hT : T < 2 ^ 64) (hp32 : hp ≤ 32) (hd0 : 0 < hd)
    (hd64 : hd ≤ 64) (hk0 : 0 < k) (hk : k < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a40c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (hx22 : s.readReg64 (.gpr 22#5) = 0x1244662#64)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x22a6cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (T % 2 ^ hd) →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L % 2 ^ hp) →
      s'.readReg64 (.gpr 21#5) = ~~~(BitVec.ofNat 64 (2 ^ hp - 1)) →
      s'.readReg64 (.gpr 22#5) = 0x124466a#64 →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (Kg16.Seed16 g0 g1 g2 g3 g4 g5 g6 g7 ∗ TypS ∗
         ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (T % 2 ^ hd)) ∗
         At (s.sp + 248#64) 0#32 (BitVec.ofNat 64 (T % 2 ^ hd)) 3#32 (BitVec.ofNat 32 (L % 2 ^ hp))
           0#32 0#32 ∗
         ((s.sp + 276#64) ↦₃₂ pad.setWidth 32) ∗
         ((s.sp + 280#64) ↦₆₄ Kg16.lo4 g0 g1 g2 g3) ∗ ((s.sp + 288#64) ↦₆₄ Kg16.lo4 g4 g5 g6 g7) ∗
         ((s.sp + 448#64) ↦₆₄ BitVec.ofNat 64 (T % 2 ^ hd)) ∗ ((s.sp + 456#64) ↦₆₄ (3#32 ++ 0#32)) ∗
         ((s.sp + 464#64) ↦₆₄ (0#32 ++ BitVec.ofNat 32 (L % 2 ^ hp))) ∗
         ((s.sp + 472#64) ↦₆₄ (pad.setWidth 32 ++ 0#32)) ∗
         ((s.sp + 656#64) ↦₆₄ 0#64) ∗ ((s.sp + 664#64) ↦₆₄ 4#64) ∗ ((s.sp + 672#64) ↦₆₄ 0#64) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (Kg16.Seed16 g0 g1 g2 g3 g4 g5 g6 g7 ∗ TypS ∗
       ((s.sp + 72#64) ↦₆₄ u0) ∗ ((s.sp + 152#64) ↦₆₄ u1) ∗
       ((s.sp + 248#64) ↦₆₄ u2) ∗ ((s.sp + 256#64) ↦₆₄ u3) ∗ ((s.sp + 264#64) ↦₃₂ v0) ∗
       ((s.sp + 268#64) ↦₃₂ v1) ∗ ((s.sp + 272#64) ↦₃₂ v2) ∗ ((s.sp + 276#64) ↦₃₂ pad.setWidth 32) ∗
       ((s.sp + 280#64) ↦₆₄ u4) ∗ ((s.sp + 288#64) ↦₆₄ u5) ∗
       ((s.sp + 448#64) ↦₆₄ u6) ∗ ((s.sp + 456#64) ↦₆₄ u7) ∗ ((s.sp + 464#64) ↦₆₄ u8) ∗
       ((s.sp + 472#64) ↦₆₄ u9) ∗
       ((s.sp + 656#64) ↦₆₄ u10) ∗ ((s.sp + 664#64) ↦₆₄ u11) ∗ ((s.sp + 672#64) ↦₆₄ u12) ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [Kg16.Seed16, TypS] at hnext ⊢
  wp_sym_steps 5
  rw [mask_eq hp (by omega), Ht16.leaf_and64 L hp hL hp32]
  simp only [Ht16.leaf_hi_zero L hp hp32, not_true_eq_false, ite_false]
  wp_sym_steps 25
  rw [show s.sp + 268#64 = s.sp + 264#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
    show s.sp + 276#64 = s.sp + 272#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
    Xmss16.merge32R, Xmss16.merge32R]
  wp_sym_steps 11
  have hkz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]; omega
  simp only [hkz, Bool.false_eq_true, not_false_eq_true, ite_true]
  simp only [neg_sh' hd hd0 hd64, lsl_lsr T hd hT hd0 hd64]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by rw [← mask_not hp (by omega)]; simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · simp only [At, Sign16.split32, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, typ_eq,
      Kg16.lo4, tr32]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign16
