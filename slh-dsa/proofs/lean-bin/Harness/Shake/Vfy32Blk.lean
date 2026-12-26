/-
`slh_verify_with::<Shake, 32>` from `h_msg`'s return (`0x233240`) to the call of `fors_pk_from_sig`
(`0x233338`): the digest split into `md`, the tree index and the leaf index (with the bounds-check
panics excluded), the FORS address at `sp + 0x60`, and the call's arguments.
-/
import Harness.Shake.Vfy32Code
import Harness.Shake.Vfy16Blk
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs
open Harness.Shake.Vfy16 (KA2 KB ult_false cinc_div8 lsl_lsr neg_sh ForsTyp mask_eq typ_eq subN addN
  w32_of w64_of32)

namespace Harness.Shake.Vfy32

arm64_proof_prelude

theorem hi_false32 (fs : Nat) (h : fs + 33 < 2 ^ 64) :
    ConditionHolds .HI (addsPState64 (BitVec.ofNat 64 fs) 33#64) = false := by
  rw [conditionHolds_hi_addsPState64]
  have : (BitVec.ofNat 64 fs + 33#64).ult (BitVec.ofNat 64 fs) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, Bool.false_and]

/-- What the third block leaves alone. -/
abbrev KC32 : List (BitVec 5) := [5#5, 6#5, 19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5]

set_option maxHeartbeats 16000000 in
/-- `0x233240`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the first
digest loop's setup. -/
theorem vdigA (s : State) (P dp : BitVec 64) (m h hp a k siglen : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233240#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State, s'.pc = 0x233284#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 siglen →
      s'.readReg64 (.gpr 5#5) = dp →
      s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a * k + 7) / 8 + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 13#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      KeepRegsV KA2 s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 80#64) ↦₆₄ dp) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 12
  have hAK : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 (a * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk]
  have hD : BitVec.zeroExtend 64 (BitVec.ofNat 32 h - BitVec.truncate 32 (BitVec.ofNat 64 hp)) =
      BitVec.ofNat 64 (h - hp) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]; omega
  have hTB : BitVec.ofNat 64 (h - hp + 7) >>> 3 = BitVec.ofNat 64 ((h - hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hAK, hD, hTB, cinc_div8 (a * k) (by omega), addN]
  rw [show (h - hp + 7) / 8 + (a * k + 7) / 8 = (a * k + 7) / 8 + (h - hp + 7) / 8 by omega]
  rw [ult_false m ((a * k + 7) / 8 + (h - hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx22]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x233294`: jump to `0x23329c`, compute `lb = ⌈h'/8⌉`, check `md + tb + lb ≤ m`,
and set up the second digest loop at `0x2332bc`. -/
theorem vdigB (s : State) (dp : BitVec 64) (m mtb hp : Nat)
    (hhp : hp + 7 < 2 ^ 32) (hlb : 0 < (hp + 7) / 8) (hmt : mtb < 2 ^ 32)
    (hm : mtb + (hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233294#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 mtb)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m)
    (hx5 : s.readReg64 (.gpr 5#5) = dp)
    (hnext : ∀ s' : State, s'.pc = 0x2332bc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (mtb + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KB s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy32_hasCode
  wp_sym_steps 6
  have hL : BitVec.ofNat 64 (hp + 7) >>> 3 = BitVec.ofNat 64 ((hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hL, addN]
  rw [ult_false m (mtb + (hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 3
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x2332cc`: mask the leaf and tree indices, build the FORS address at `sp + 0x60`,
check `32 + |SIG_FORS| ≤ |SIG|`, and call `fors_pk_from_sig::<32>`. -/
theorem vdigC (s : State) (u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (T L hd hp fs sl a k : Nat)
    (hT : T < 2 ^ 64) (hL : L < 2 ^ 64) (hd0 : 0 < hd) (hd64 : hd ≤ 64)
    (hp32 : hp ≤ 32) (hfs : fs + 33 < 2 ^ 64) (hsl : fs + 32 ≤ sl)
    (hsl64 : sl < 2 ^ 64) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2332cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 fs)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hnext : ∀ s' : State, s'.pc = 0x230a14#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x23333c#64 →
      s'.readReg64 (.gpr 0#5) = s.sp + 128#64 → s'.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k → s'.readReg64 (.gpr 3#5) = 0x12446a2#64 →
      s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 fs → s'.readReg64 (.gpr 7#5) = 0x1244642#64 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (T % 2 ^ hd) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (sl - (fs + 32)) →
      s'.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (L % 2 ^ hp) →
      KeepRegsV KC32 s s' →
      SepWP Harness.Text.textProg target s'
        (ForsTyp ∗
          At (s.sp + 96#64) 0#32 (BitVec.ofNat 64 (T % 2 ^ hd)) 3#32 (BitVec.ofNat 32 (L % 2 ^ hp)) 0#32 0#32 ∗
          (s.sp ↦₆₄ (s.sp + 96#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (ForsTyp ∗ ((s.sp + 96#64) ↦₆₄ u0) ∗ ((s.sp + 104#64) ↦₆₄ u1) ∗
        ((s.sp + 112#64) ↦₃₂ u2) ∗ ((s.sp + 116#64) ↦₃₂ u3) ∗ ((s.sp + 120#64) ↦₃₂ u4) ∗
        (s.sp ↦₆₄ u5) ∗ F) post := by
  have hcode := vfy32_hasCode
  simp only [ForsTyp]
  wp_sym_steps 5
  have hlt : L % 2 ^ hp < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) hp32)
  have hLeaf : BitVec.ofNat 64 L &&& ~~~(18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64)) =
      BitVec.ofNat 64 (L % 2 ^ hp) := by
    rw [mask_eq hp (by omega), Ht16.leaf_and64 L hp hL hp32]
  have hsh0 : (BitVec.ofNat 64 (L % 2 ^ hp) >>> 32 == 0#64) = true := by
    simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  simp only [hLeaf, hsh0, Bool.not_true, Bool.false_eq_true, ite_false]
  wp_sym_steps 12
  rw [hi_false32 fs hfs]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addN,
    ult_false sl (fs + 32) hsl64 (by omega) hsl]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 9
  rw [neg_sh hd hd0 hd64, lsl_lsr T hd hT hd0 hd64,
    subN sl (fs + 32) hsl hsl64]
  try rw [w32_of (L % 2 ^ hp) hlt]
  try rw [w32_of a ha]
  try rw [w64_of32 a ha]
  try rw [w32_of k hk]
  try rw [w64_of32 k hk]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · have htr32 : BitVec.truncate 32 (BitVec.ofNat 64 (L % 2 ^ hp)) = BitVec.ofNat 32 (L % 2 ^ hp) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    simp only [At, ForsTyp, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, typ_eq, htr32]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KC32, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy32
