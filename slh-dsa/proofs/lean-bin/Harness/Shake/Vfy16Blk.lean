/-
`slh_verify_with::<Shake, 16>` from `h_msg`'s return (`0x232ac8`) to the call of `fors_pk_from_sig`
(`0x232bc8`): the digest split into `md`, the tree index and the leaf index (with the bounds-check
panics excluded), the FORS address at `sp + 0x70`, and the call's arguments.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Ht16Tail
import Harness.Shake.Vfy16Nat
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- What the first block leaves alone. -/
abbrev KA2 : List (BitVec 5) :=
  [3#5, 4#5, 7#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

theorem ult_false (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : y ≤ x) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
    decide_eq_false_iff_not, Nat.not_lt]; exact h

theorem cinc_div8 (x : Nat) (hx : x + 7 < 2 ^ 64) :
    (if (BitVec.ofNat 64 x &&& 7#64 == 0#64) = true then
      BitVec.ofNat 64 x >>> 3 else BitVec.ofNat 64 x >>> 3 + 1#64) =
      BitVec.ofNat 64 ((x + 7) / 8) := by
  have hmod : (BitVec.ofNat 64 x &&& 7#64).toNat = x % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
    have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h0 : x % 8 = 0
  · have hz : (BitVec.ofNat 64 x &&& 7#64 == 0#64) = true := by
      simp only [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa [h0] using hmod)
    rw [if_pos hz]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · have hnz : (BitVec.ofNat 64 x &&& 7#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro he; exact h0 (by simpa [he] using hmod.symm)
    rw [if_neg (by simp [hnz])]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]; omega

set_option maxHeartbeats 16000000 in
/-- `0x232ac8`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the first
digest loop's setup. -/
theorem vdigA (s : State) (P dp : BitVec 64) (m h hp a k siglen : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State, s'.pc = 0x232b0c#64 → s'.status = .Running → s'.spAligned = true →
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
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := vfy16_hasCode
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
    (by simp [wp_norm, hx24]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

/-- What the second block leaves alone. -/
abbrev KB : List (BitVec 5) :=
  [2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x232b1c`: jump to `0x232b24`, compute `lb = ⌈h'/8⌉`, check `md + tb + lb ≤ m`,
spill `x28` (`h5`) to `sp + 0x18`, and set up the second digest loop at `0x232b48`. -/
theorem vdigB (s : State) (dp w1 : BitVec 64) (m mtb hp : Nat)
    (hhp : hp + 7 < 2 ^ 32) (hlb : 0 < (hp + 7) / 8) (hmt : mtb < 2 ^ 32)
    (hm : mtb + (hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232b1c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 mtb)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m)
    (hx5 : s.readReg64 (.gpr 5#5) = dp)
    (hnext : ∀ s' : State, s'.pc = 0x232b48#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (mtb + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KB s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((s.sp + 24#64) ↦₆₄ w1) ∗ F) post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 6
  have hL : BitVec.ofNat 64 (hp + 7) >>> 3 = BitVec.ofNat 64 ((hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hL, addN]
  rw [ult_false m (mtb + (hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]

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

/-- The word at `0x2001c0`: `FORS_TREE` (3) over layer 0. -/
abbrev ForsTyp : SepProp := (0x2001c0#64 ↦₆₄ᵣ 0x300000000#64)

open ProofLib.ProgramReflection in
/-- The word is the ELF's (`.rodata` at file offset `0x1c0`, address `0x2001c0`). -/
theorem forsTyp_eq_elf : (Harness.elfBytes.drop 0x1c0).take 8 = unpack64 0x300000000#64 := by
  rfl_kernel

theorem mask_eq (hp : Nat) (hp64 : hp < 64) :
    ~~~(18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64)) = BitVec.ofNat 64 (2 ^ hp - 1) := by
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hp64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < hp <;> simp [h, hi] <;> omega

theorem typ_eq : (0x300000000#64 : BitVec 64) = (3#32 ++ 0#32) := by decide

theorem subN (x y : Nat) (h : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem hi_false (fs : Nat) (h : fs + 17 < 2 ^ 64) :
    ConditionHolds .HI (addsPState64 (BitVec.ofNat 64 fs) 17#64) = false := by
  rw [conditionHolds_hi_addsPState64]
  have : (BitVec.ofNat 64 fs + 17#64).ult (BitVec.ofNat 64 fs) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, Bool.false_and]

/-- What the third block leaves alone. -/
abbrev KC : List (BitVec 5) := [5#5, 6#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5]

set_option maxHeartbeats 16000000 in
/-- `0x232b58`: spill `x29` (`h4`) to `sp + 0x10`, mask the leaf and tree indices, build the
FORS address at `sp + 0x70`, check `16 + |SIG_FORS| ≤ |SIG|`, and call `fors_pk_from_sig`. -/
theorem vdigC (s : State) (w0 u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (T L hd hp fs sl a k : Nat)
    (hT : T < 2 ^ 64) (hL : L < 2 ^ 64) (hd0 : 0 < hd) (hd64 : hd ≤ 64)
    (hp32 : hp ≤ 32) (hfs : fs + 17 < 2 ^ 64) (hsl : fs + 16 ≤ sl)
    (hsl64 : sl < 2 ^ 64) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232b58#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 hd)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hnext : ∀ s' : State, s'.pc = 0x22b864#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x232bcc#64 →
      s'.readReg64 (.gpr 0#5) = s.sp + 144#64 → s'.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 k → s'.readReg64 (.gpr 3#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 fs → s'.readReg64 (.gpr 7#5) = 0x1244642#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (T % 2 ^ hd) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (L % 2 ^ hp) →
      s'.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (sl - (fs + 16)) →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ForsTyp ∗
          At (s.sp + 112#64) 0#32 (BitVec.ofNat 64 (T % 2 ^ hd)) 3#32 (BitVec.ofNat 32 (L % 2 ^ hp)) 0#32 0#32 ∗
          (s.sp ↦₆₄ (s.sp + 112#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ w0) ∗ ForsTyp ∗ ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗
        ((s.sp + 128#64) ↦₃₂ u2) ∗ ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗
        (s.sp ↦₆₄ u5) ∗ F) post := by
  have hcode := vfy16_hasCode
  simp only [ForsTyp]
  wp_sym_steps 6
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
  rw [hi_false fs hfs]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN,
    ult_false sl (fs + 16) hsl64 (by omega) hsl]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 9
  rw [neg_sh hd hd0 hd64, lsl_lsr T hd hT hd0 hd64,
    subN sl (fs + 16) hsl hsl64]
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
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy16
