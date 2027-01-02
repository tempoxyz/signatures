/-
Automated Janus symbolic-execution binary correctness proofs for:
7. mldsa_power2round (live `ml_dsa::proof_harness::elem_power2round`, 30 instructions, 122 bytes)
8. mldsa_norm_reaches (17 bytes, 7 instructions, constant-time infinity-norm predicate)
9. mldsa_elem_infinity_norm (live `ml_dsa::proof_harness::elem_infinity_norm`, 9 instructions, 34 bytes)

All three are proved mechanically using `janus64_run` (zero manual instruction decoding or stepping).
-/
import MldsaX86.Code
import MldsaX86.Spec
import MldsaX86.Helpers
import Janus.Amd64.Tactic

namespace MldsaX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

private theorem bv32_not_add_eq (x b : BitVec 32) : ~~~x + b = b - 1#32 - x := by
  have h1 : ~~~x = -x - 1#32 := by
    have hn : -x = ~~~x + 1#32 := BitVec.neg_eq_not_add x
    rw [hn, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (1#32 + -1#32 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
  rw [h1]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

private theorem bv32_add_neg_upper (x b : BitVec 32) :
    x + b + 4286586878#32 = x - (8380417#32 - b + 1#32) := by
  have hc : (4286586878#32 : BitVec 32) = -(8380417#32 + 1#32) := by
    apply BitVec.eq_of_toNat_eq; rfl
  rw [hc]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

/-- Pure arithmetic bridge: live `Elem::power2round` (`r0 = mod_plus_minus(x)`, `r1 = ((x - r0) mod q) >> 13`)
agrees bit-for-bit with FIPS 204 Algorithm 35 `power2RoundSpec x` for every canonical `x < q`. -/
private theorem live_power2round_eq_spec (x : BitVec 32) (hxq : x.toNat < q) :
    let raw := x &&& 8191#32
    let r0 := if raw.toNat < 4097 then raw else raw + 8372225#32
    let diff := x - r0 + 8380417#32
    let r1Num := diff - (if diff.toNat < 8380417 then 0#32 else 8380417#32)
    let r1 := r1Num >>> 13
    (r1.setWidth 64) ||| (r0.setWidth 64 <<< 32) = power2RoundSpec x := by
  dsimp only
  unfold q at hxq
  unfold power2RoundSpec q
  dsimp only
  have hraw : (x &&& 8191#32).toNat = x.toNat % 8192 := by
    rw [BitVec.toNat_and, show (8191#32).toNat = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hr1s : ((x + 4095#32) >>> 13).toNat = (x.toNat + 4095) / 8192 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, show (4095#32).toNat = 4095 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hshl13 : (((x + 4095#32) >>> 13) <<< 13).toNat = ((x.toNat + 4095) / 8192) * 8192 := by
    rw [BitVec.toNat_shiftLeft, hr1s, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hpacked : ∀ (a b c d : BitVec 32), a = c → b = d →
      a.setWidth 64 ||| (b.setWidth 64 <<< 32) = (d.setWidth 64 <<< 32) ||| c.setWidth 64 := by
    intro a b c d hac hbd; rw [hac, hbd, BitVec.or_comm]
  apply hpacked
  · -- r1 equality
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hr1s, Nat.shiftRight_eq_div_pow]
    by_cases hlt : (x &&& 8191#32).toNat < 4097
    · simp only [hlt, ite_true]
      have hdiff : (x - (x &&& 8191#32) + 8380417#32).toNat = x.toNat - x.toNat % 8192 + 8380417 := by
        rw [BitVec.toNat_add, BitVec.toNat_sub, hraw, show (8380417#32).toNat = 8380417 from rfl]
        omega
      have hge : ¬ ((x - (x &&& 8191#32) + 8380417#32).toNat < 8380417) := by omega
      simp only [hge, ite_false]
      rw [BitVec.toNat_sub, hdiff, show (8380417#32).toNat = 8380417 from rfl]
      omega
    · simp only [hlt, ite_false]
      have hr0 : ((x &&& 8191#32) + 8372225#32).toNat = x.toNat % 8192 + 8372225 := by
        rw [BitVec.toNat_add, hraw, show (8372225#32).toNat = 8372225 from rfl]; omega
      have hdiff : (x - ((x &&& 8191#32) + 8372225#32) + 8380417#32).toNat =
          x.toNat - x.toNat % 8192 + 8192 := by
        rw [BitVec.toNat_add, BitVec.toNat_sub, hr0, show (8380417#32).toNat = 8380417 from rfl]
        omega
      have hltq : x.toNat - x.toNat % 8192 + 8192 < 8380417 := by omega
      simp only [hdiff, hltq, ite_true, BitVec.sub_zero]
      omega
  · -- r0 equality
    have hssh : ∀ (v : BitVec 32), BitVec.sshiftRight v 31 = if v.toNat < 2 ^ 31 then 0#32 else BitVec.allOnes 32 := by
      intro v
      ext i hi
      simp only [BitVec.getElem_sshiftRight, BitVec.msb_eq_decide]
      by_cases hv : v.toNat < 2 ^ 31
      · have hmsb : v.getLsbD 31 = false := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
          have : v.toNat / 2 ^ 31 = 0 := by omega
          simp [this]
        simp only [hv, ite_true, BitVec.getElem_zero]
        by_cases hi0 : i = 0
        · subst hi0; simpa using hmsb
        · simp [show ¬ (31 + i < 32) by omega]; omega
      · have hmsb : v.getLsbD 31 = true := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
          have hlt32 := v.isLt
          have : v.toNat / 2 ^ 31 = 1 := by omega
          simp [this]
        simp only [hv, ite_false, BitVec.getElem_allOnes]
        by_cases hi0 : i = 0
        · subst hi0; simpa using hmsb
        · simp [show ¬ (31 + i < 32) by omega]; omega
    apply BitVec.eq_of_toNat_eq
    by_cases hlt : (x &&& 8191#32).toNat < 4097
    · simp only [hlt, ite_true]
      have hr0_spec : (x - (((x + 4095#32) >>> 13) <<< 13)).toNat = x.toNat % 8192 := by
        rw [BitVec.toNat_sub, hshl13]; omega
      have hsgn : BitVec.sshiftRight (x - (((x + 4095#32) >>> 13) <<< 13)) 31 = 0#32 := by
        rw [hssh, hr0_spec]; simp [show x.toNat % 8192 < 2 ^ 31 by omega]
      rw [hsgn, BitVec.zero_and, BitVec.add_zero, hraw, hr0_spec]
    · simp only [hlt, ite_false]
      have hr0_spec : (x - (((x + 4095#32) >>> 13) <<< 13)).toNat = 2 ^ 32 + x.toNat % 8192 - 8192 := by
        rw [BitVec.toNat_sub, hshl13]; omega
      have hsgn : BitVec.sshiftRight (x - (((x + 4095#32) >>> 13) <<< 13)) 31 = BitVec.allOnes 32 := by
        rw [hssh, hr0_spec]; simp [show ¬ (2 ^ 32 + x.toNat % 8192 - 8192 < 2 ^ 31) by omega]
      rw [hsgn, BitVec.allOnes_and, BitVec.toNat_add, BitVec.toNat_add, hraw, hr0_spec,
        show (8372225#32).toNat = 8372225 from rfl, show (BitVec.ofNat 32 8380417).toNat = 8380417 from rfl]
      omega

/-- 8. Headline binary correctness theorem for `mldsa_norm_reaches` via `janus64_run`. -/
theorem mldsa_norm_reaches_correct (s0 : State) (x bound : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_normReaches)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hb : (s0.regs 6).setWidth 32 = bound)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).setWidth 32 = normReachesSpec x bound ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  janus64_run
  refine ⟨?_, ?_, ?_⟩
  · unfold normReachesSpec q
    simp only [setWidth_32_setWidth_64, setWidth_32_add_64, hx, hb]
    rw [BitVec.and_comm, bv32_not_add_eq, bv32_add_neg_upper]
  · simp [BitVec.ofNat_add]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 7. Headline binary correctness theorem for live-linked `mldsa_power2round`
(`ml_dsa::proof_harness::elem_power2round`, FIPS 204 Algorithm 35) via `janus64_run`.
Uses the three System V x86-64 red-zone bytes `[SP - 3, SP)` for ctutils barriers. -/
theorem mldsa_power2round_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hxq : x.toNat < q)
    (hrip : s0.rip = BitVec.ofNat 64 base_power2round)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 3 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 3) 3 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = power2RoundSpec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 3 ≤ a ∧ a < SP) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hxNat : (s0.regs 7).toNat % 4294967296 = x.toNat := reg_toNat_mod_eq hx
  have hraw : (s0.regs 7).toNat % 8192 % 4294967296 = (x &&& 8191#32).toNat := by
    rw [BitVec.toNat_and, show (8191#32).toNat = 2 ^ 13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  janus64_run
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [setWidth_32_setWidth_64, setWidth_32_add_64, setWidth_8_64_32_8, hx, hraw,
      ct_barrier_eq_zero, ite_not_eq, show (8380417#64).setWidth 32 = 8380417#32 from rfl]
    have hsub : ∀ (r0 : BitVec 32),
        ((4294967296 - r0.toNat % 4294967296 + (s0.regs 7).toNat % 4294967296) % 4294967296 + 8380417) % 4294967296 =
        (x - r0 + 8380417#32).toNat := by
      intro r0
      have hr0lt := r0.isLt
      rw [hxNat, BitVec.toNat_add, BitVec.toNat_sub, show (8380417#32).toNat = 8380417 from rfl]
      omega
    rw [hsub]
    exact live_power2round_eq_spec x hxq
  · simp [BitVec.ofNat_add]
  · intro a ha
    simp only [bytes_writeLE_outside _ (show a < SP - 1 ∨ SP - 1 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 3 ∨ SP - 3 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 2 ∨ SP - 2 + 1 ≤ a by omega)]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 9. Headline binary correctness theorem for live-linked `mldsa_elem_infinity_norm`
(`ml_dsa::proof_harness::elem_infinity_norm`) via `janus64_run`.
Uses the System V x86-64 red-zone byte `SP - 1` for ctutils barrier. -/
theorem mldsa_elem_infinity_norm_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_elemInfinityNorm)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 1 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 1) 1 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).setWidth 32 = elemInfinityNormSpec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, a ≠ SP - 1 → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hxNat : (s0.regs 7).toNat % 4294967296 = x.toNat := reg_toNat_mod_eq hx
  janus64_run
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold elemInfinityNormSpec q
    simp only [setWidth_32_setWidth_64, setWidth_8_64_32_8, hx, hxNat, ct_barrier_eq_zero, ite_not_eq]
  · simp [BitVec.ofNat_add]
  · intro a ha
    exact bytes_writeLE_outside _ (show a < SP - 1 ∨ SP - 1 + 1 ≤ a by omega)
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MldsaX86
