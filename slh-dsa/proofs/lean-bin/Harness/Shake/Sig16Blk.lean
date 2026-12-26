/-
`slh_sign_internal::<16>` from `h_msg`'s return (`0x227874`) to the base-2^b loop: the digest
split into `md`, the tree index and the leaf index (bounds-check panics excluded), the FORS
address, the copy of `PK.seed`, and the empty index vector.
-/
import Harness.Shake.Sig16Dig
import Harness.Shake.Vfy16Blk
import Harness.Shake.Vfy16Pro
import Harness.Shake.Kg16Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the first block leaves alone. -/
abbrev KA : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5]

theorem md_eq (a k : Nat) (hak : a * k + 7 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (7#32 + BitVec.ofNat 32 a * BitVec.ofNat 32 k) >>> 3)) =
      BitVec.ofNat 64 ((a * k + 7) / 8) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (a % 2 ^ 32) * (k % 2 ^ 32) % 2 ^ 32 = a * k := by
    rw [← Nat.mul_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hm]
  omega

theorem tb_eq (h hp : Nat) (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 h - BitVec.ofNat 32 hp + 7#32) >>> 3)) =
      BitVec.ofNat 64 ((h - hp + 7) / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : h < 2 ^ 32), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32)]
  omega

theorem hd_eq (h hp : Nat) (hhp : hp ≤ h) (hh : h < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 h - BitVec.ofNat 32 hp) = BitVec.ofNat 64 (h - hp) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : h < 2 ^ 32), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32)]
  omega

theorem ak_eq (a k : Nat) (hak : a * k + 7 < 2 ^ 32) :
    BitVec.setWidth 64 (7#32 + BitVec.ofNat 32 a * BitVec.ofNat 32 k) =
      BitVec.ofNat 64 (a * k + 7) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (a % 2 ^ 32) * (k % 2 ^ 32) % 2 ^ 32 = a * k := by
    rw [← Nat.mul_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hm]
  omega

set_option maxHeartbeats 16000000 in
/-- `0x227874`: `md = ⌈ka/8⌉`, `tb = ⌈(h - h')/8⌉`, the check `md + tb ≤ m`, and the tree-index
loop's setup. -/
theorem sdigA (s : State) (P dp z68 : BitVec 64) (n m h d hp a k : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32)
    (hk : k < 2 ^ 32) (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227874#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx25 : s.readReg64 (.gpr 25#5) = P)
    (hnext : ∀ s' : State, s'.pc = 0x2278bc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 h →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (Spec.toInt ([] : List (BitVec 8)) % 2 ^ 64) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 12#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 29#5) = dp →
      KeepRegsV KA s s' →
      SepWP Harness.Text.textProg target s'
        (Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 256#64) ↦₆₄ dp) ∗
         ((s.sp + 264#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 256#64) ↦₆₄ dp) ∗
       ((s.sp + 264#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((s.sp + 104#64) ↦₆₄ z68) ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [Vfy16.Prm] at hnext ⊢
  wp_sym_steps 14
  rw [md_eq a k hak, tb_eq h hp hhp hh, hd_eq h hp hhp (by omega), ak_eq a k hak, Vfy16.addN,
    Vfy16.ult_false m _ hm64 (by omega) (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  have hz : (BitVec.setWidth 32 (BitVec.ofNat 64 ((h - hp + 7) / 8)) == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, Vfy16.z32 h (by omega)])
    (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Vfy16.z32 a ha]) (by simp [wp_norm, Vfy16.z32 k hk])
    (by simp [wp_norm]) ?_)
  · simp [wp_norm, Vfy16.z32 hp (by omega)]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- What the second block leaves alone. -/
abbrev KB : List (BitVec 5) :=
  [2#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x2278cc`: `lb = ⌈h'/8⌉`, the check `md + tb + lb ≤ m`, the tree index as the low `h - h'`
bits of the first integer (stored at `sp + 0xb8`), and the leaf-index loop's setup. -/
theorem sdigB (s : State) (dp zb8 : BitVec 64) (m md h hp T : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hlb : 0 < (hp + 7) / 8)
    (hmt : md + (h - hp + 7) / 8 < 2 ^ 32)
    (hm : md + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64) (hd0 : 0 < h - hp)
    (hd64 : h - hp ≤ 64) (hT : T < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2278cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 h)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 md)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 m)
    (hx29 : s.readReg64 (.gpr 29#5) = dp)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 T)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp))
    (hnext : ∀ s' : State, s'.pc = 0x22790c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (md + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (Spec.toInt ([] : List (BitVec 8)) % 2 ^ 64) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (md + (h - hp + 7) / 8 + 0) →
      KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
         ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (T % 2 ^ (h - hp))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 184#64) ↦₆₄ zb8) ∗ F) post := by
  have hcode := sig16_hasCode
  wp_sym_steps 7
  have hL : BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 hp) + 7#32) >>> 3)) =
      BitVec.ofNat 64 ((hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32)]
    omega
  have hO : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 md) +
      (BitVec.setWidth 32 (BitVec.ofNat 64 h) - BitVec.setWidth 32 (BitVec.ofNat 64 hp) + 7#32) >>> 3) =
      BitVec.ofNat 64 (md + (h - hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : md < 2 ^ 64), Nat.mod_eq_of_lt (by omega : md < 2 ^ 32)]
    omega
  simp only [hL, hO, Vfy16.addN]
  wp_sym_steps 2
  rw [Vfy16.ult_false m (md + (h - hp + 7) / 8 + (hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 7
  rw [Vfy16.neg_sh (h - hp) hd0 hd64, Vfy16.lsl_lsr T (h - hp) hT hd0 hd64]
  have hz : (BitVec.setWidth 32 (BitVec.ofNat 64 ((hp + 7) / 8)) == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  try simp only [hz, Bool.false_eq_true, ite_false]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

theorem split32 (a : BitVec 64) (hi lo : BitVec 32) :
    (a ↦₆₄ (hi ++ lo)) = ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) := (Xmss16.merge32 a lo hi).symm

/-- What the third block leaves alone. -/
abbrev KC : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 32000000 in
/-- `0x22791c`: the leaf index (the low `h'` bits of the second integer), the FORS address at
`sp + 0x110` and its copy at `sp + 0x150`, the copy of `PK.seed` at `sp + 0x130`, the empty
index vector at `sp + 0x2b0`, and the branch on `k ≠ 0`. -/
theorem sdigC (s : State) (P outv pad u0 u1 u6 u7 u8 u9 u11 u12 u13 u14 u15 u16 u17 u18 u19 : BitVec 64)
    (u2 u3 u4 u10 : BitVec 32) (g0 g1 g2 g3 g4 g5 g6 g7 : BitVec 16)
    (L T hp md k : Nat) (hL : L < 2 ^ 64) (hp32 : hp ≤ 32) (hk0 : 0 < k) (hk : k < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22791c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 L)
    (hx23 : s.readReg64 (.gpr 23#5) = 0x123002a#64)
    (hx24 : s.readReg64 (.gpr 24#5) = outv) (hx25 : s.readReg64 (.gpr 25#5) = P)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 md)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k)
    (hnext : ∀ s' : State, s'.pc = 0x227a2c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      KeepRegs KC s s' →
      SepWP Harness.Text.textProg target s'
        (Kg16.Seed16 g0 g1 g2 g3 g4 g5 g6 g7 ∗ Vfy16.ForsTyp ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 T) ∗
         At (s.sp + 272#64) 0#32 (BitVec.ofNat 64 T) 3#32 (BitVec.ofNat 32 (L % 2 ^ hp)) 0#32 0#32 ∗
         ((s.sp + 300#64) ↦₃₂ pad.setWidth 32) ∗
         ((s.sp + 304#64) ↦₆₄ Kg16.lo4 g0 g1 g2 g3) ∗ ((s.sp + 312#64) ↦₆₄ Kg16.lo4 g4 g5 g6 g7) ∗
         ((s.sp + 48#64) ↦₆₄ P) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2 ^ hp - 1)) ∗
         ((s.sp + 180#64) ↦₃₂ BitVec.ofNat 32 (L % 2 ^ hp)) ∗
         ((s.sp + 336#64) ↦₆₄ BitVec.ofNat 64 T) ∗ ((s.sp + 344#64) ↦₆₄ (3#32 ++ 0#32)) ∗
         ((s.sp + 352#64) ↦₆₄ (0#32 ++ BitVec.ofNat 32 (L % 2 ^ hp))) ∗
         ((s.sp + 360#64) ↦₆₄ (pad.setWidth 32 ++ 0#32)) ∗
         ((s.sp + 688#64) ↦₆₄ 0#64) ∗ ((s.sp + 696#64) ↦₆₄ 4#64) ∗ ((s.sp + 704#64) ↦₆₄ 0#64) ∗
         ((s.sp + 32#64) ↦₆₄ outv) ∗ ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 md) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Kg16.Seed16 g0 g1 g2 g3 g4 g5 g6 g7 ∗ Vfy16.ForsTyp ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 272#64) ↦₆₄ u0) ∗ ((s.sp + 280#64) ↦₆₄ u1) ∗ ((s.sp + 288#64) ↦₃₂ u2) ∗
       ((s.sp + 292#64) ↦₃₂ u3) ∗ ((s.sp + 296#64) ↦₃₂ u4) ∗ ((s.sp + 300#64) ↦₃₂ pad.setWidth 32) ∗
       ((s.sp + 304#64) ↦₆₄ u6) ∗ ((s.sp + 312#64) ↦₆₄ u7) ∗
       ((s.sp + 48#64) ↦₆₄ u8) ∗ ((s.sp + 56#64) ↦₆₄ u9) ∗ ((s.sp + 180#64) ↦₃₂ u10) ∗
       ((s.sp + 336#64) ↦₆₄ u11) ∗ ((s.sp + 344#64) ↦₆₄ u12) ∗ ((s.sp + 352#64) ↦₆₄ u13) ∗
       ((s.sp + 360#64) ↦₆₄ u14) ∗
       ((s.sp + 688#64) ↦₆₄ u15) ∗ ((s.sp + 696#64) ↦₆₄ u16) ∗ ((s.sp + 704#64) ↦₆₄ u17) ∗
       ((s.sp + 32#64) ↦₆₄ u18) ∗ ((s.sp + 40#64) ↦₆₄ u19) ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [Kg16.Seed16, Vfy16.ForsTyp] at hnext ⊢
  wp_sym_steps 28
  have hlt : L % 2 ^ hp < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) hp32)
  rw [show s.sp + 292#64 = s.sp + 288#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
    show s.sp + 300#64 = s.sp + 296#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
    Xmss16.merge32R, Xmss16.merge32R]
  wp_sym_steps 12
  rw [Vfy16.mask_eq hp (by omega), Vfy16.leaf32 L hp hL hp32]
  have hkz : ¬ BitVec.setWidth 64 (BitVec.ofNat 32 k) = 0#64 := by
    rw [Fpk16.w64_of32 k hk]; intro h
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm, hkz]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_)
  · simp only [At, split32, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd, Vfy16.typ_eq,
      Kg16.lo4]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sig16
