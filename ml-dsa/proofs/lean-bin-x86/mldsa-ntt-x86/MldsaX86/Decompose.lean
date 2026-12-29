/-
Automated Janus symbolic-execution binary correctness proofs for live-linked FIPS 204
Algorithm 36 `Decompose` kernels:
10. mldsa_elem_decompose_44 (`ml_dsa::proof_harness::elem_decompose_44`, 82 instructions, 346 bytes)
11. mldsa_elem_decompose_65_87 (`ml_dsa::proof_harness::elem_decompose_65_87`, 83 instructions, 340 bytes)

Each kernel returns `(r0 << 32) | r1`, covering both `elem_high_bits_*` (`r1`) and
`elem_low_bits_*` (`r0`). Each proof splits the ~82-instruction straight-line body into
4 stages at natural intermediate values (`rem`, `r0`, `r1Num`, final pack) via `janus64_run until`.
-/
import MldsaX86.Code
import MldsaX86.Spec
import MldsaX86.Helpers
import Janus.Amd64.Tactic

namespace MldsaX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

/-! ## Shared bitvector helpers for live `Elem::decompose` -/

private theorem setRegF_eq {f : Nat → W64} {d : Nat} {v : W64} :
    setRegF f d v d = v := by simp [setRegF]

private theorem setRegF_ne {f : Nat → W64} {d r : Nat} {v : W64} (h : r ≠ d) :
    setRegF f d v r = f r := by simp [setRegF, h]

private theorem signExtend_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    BitVec.signExtend 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_decide]; simp [show x.toNat < 2 ^ 31 by omega]
  rw [BitVec.toNat_signExtend, hmsb, BitVec.toNat_ofNat]
  simp

private theorem bv8_mov_si_1 (b : BitVec 8) :
    ((b.setWidth 32).setWidth 64 &&& 18446744073709486080#64 ||| 1#64).setWidth 32 = 1#32 := by
  have h : ∀ (n : Nat), n < 256 →
      (BitVec.ofNat 64 n &&& 18446744073709486080#64 ||| 1#64).setWidth 32 = 1#32 := by
    intro n hn
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat,
      show (18446744073709486080#64).toNat = 18446744073709486080 from rfl,
      show (1#64).toNat = 1 from rfl, show (1#32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    have hand : n &&& 18446744073709486080 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < 8
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Nat.testBit_eq_decide_div_mod_eq]
      · have hpow : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 8 ≤ i by omega)
        have hdiv : n / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn hpow)
        simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rw [hand]; rfl
  have heq : (b.setWidth 32).setWidth 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := b.isLt; omega
  rw [heq]; exact h b.toNat b.isLt

private theorem bv32_select_xor_neg_mask (a c : BitVec 32) (P : Prop) [Decidable P] :
    ((0#32 - (BitVec.ofNat 8 ((if P then 0#8 else 1#8).toNat % 256)).setWidth 32) &&& (c ^^^ a)) ^^^ a =
    if P then a else c := by
  by_cases h : P
  · simp only [h, ite_true]
    have h0 : (0#32 - (BitVec.ofNat 8 ((0#8).toNat % 256)).setWidth 32) = 0#32 := by apply BitVec.eq_of_toNat_eq; rfl
    rw [h0, BitVec.zero_and, BitVec.zero_xor]
  · simp only [h, ite_false]
    have h1 : (0#32 - (BitVec.ofNat 8 ((1#8).toNat % 256)).setWidth 32) = BitVec.allOnes 32 := by apply BitVec.eq_of_toNat_eq; rfl
    rw [h1, BitVec.allOnes_and, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem setWidth_64_ofNat_32 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem setWidth_32_ofNat_64 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]

private theorem div_mod_44_approx {v : Nat} (hv : v < q) :
    let q0 := (v * 44) / 2 ^ 23
    q0 * 190464 ≤ v ∧ v - q0 * 190464 < 2 * 190464 := by
  unfold q at hv; dsimp only; omega

private theorem div_mod_6587_approx {v : Nat} (hv : v < q) :
    let q0 := v / 2 ^ 19
    q0 * 523776 ≤ v ∧ v - q0 * 523776 < 2 * 523776 := by
  unfold q at hv; dsimp only; omega

private theorem bv32_sar19_of_lt {v : Nat} (hv : v < q) :
    BitVec.sshiftRight (BitVec.ofNat 32 v) 19 = BitVec.ofNat 32 (v / 2 ^ 19) := by
  unfold q at hv
  apply BitVec.eq_of_toNat_eq
  have hmsb : (BitVec.ofNat 32 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [show v < 2 ^ 31 by omega]
  rw [BitVec.toNat_sshiftRight, hmsb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.false_eq_true, ite_false, Nat.shiftRight_eq_div_pow]

private theorem bv32_mul_neg_two_gamma2_44_add {v q0 : Nat} (hv : v < q) (hle : q0 * 190464 ≤ v) :
    BitVec.ofNat 32 q0 * 4294776832#32 + BitVec.ofNat 32 v = BitVec.ofNat 32 (v - q0 * 190464) := by
  unfold q at hv
  have hneg : (4294776832#32 : BitVec 32) = -190464#32 := by apply BitVec.eq_of_toNat_eq; rfl
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, show (190464#32).toNat = 190464 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show q0 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show q0 * 190464 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v - q0 * 190464 < 2 ^ 32 by omega)]
  omega

private theorem bv32_mul_neg_two_gamma2_6587_add {v q0 : Nat} (hv : v < q) (hle : q0 * 523776 ≤ v) :
    BitVec.ofNat 32 q0 * 4294443520#32 + BitVec.ofNat 32 v = BitVec.ofNat 32 (v - q0 * 523776) := by
  unfold q at hv
  have hneg : (4294443520#32 : BitVec 32) = -523776#32 := by apply BitVec.eq_of_toNat_eq; rfl
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, show (523776#32).toNat = 523776 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show q0 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show q0 * 523776 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v - q0 * 523776 < 2 ^ 32 by omega)]
  omega

private theorem bv64_mul44_shr23 {v : Nat} (hv : v < q) :
    (BitVec.ofNat 64 v * 44#64) >>> 23 = BitVec.ofNat 64 ((v * 44) / 2 ^ 23) := by
  unfold q at hv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, show (44#64).toNat = 44 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show v * 44 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show v * 44 / 2 ^ 23 < 2 ^ 64 by omega)]

private theorem mem_bytes_chain {m0 m1 m2 : Memory} {SP : Nat}
    (h1 : ∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → m1.bytes a = m0.bytes a)
    (h2 : ∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → m2.bytes a = m1.bytes a) :
    ∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → m2.bytes a = m0.bytes a :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem r1Num_bv_eq {x r0 : Nat} (hx : x < q) (hr0 : r0 < q) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 r0 + 8380417#32 -
      if ((4294967296 - r0 % 4294967296 + x % 4294967296) % 4294967296 + 8380417) % 4294967296 < 8380417
      then 0#32 else 8380417#32) =
    BitVec.ofNat 32 (if x ≥ r0 then x - r0 else x + q - r0) := by
  unfold q at hx hr0 ⊢
  have hxM : x % 4294967296 = x := Nat.mod_eq_of_lt (by omega)
  have hrM : r0 % 4294967296 = r0 := Nat.mod_eq_of_lt (by omega)
  rw [hxM, hrM]
  apply BitVec.eq_of_toNat_eq
  by_cases hge : x ≥ r0
  · have h1 : (4294967296 - r0 + x) % 4294967296 = x - r0 := by
      rw [show 4294967296 - r0 + x = 4294967296 + (x - r0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x - r0 + 8380417) % 4294967296 = x - r0 + 8380417 := Nat.mod_eq_of_lt (by omega)
    have hc : ¬ (x - r0 + 8380417 < 8380417) := by omega
    rw [h1, h2]; simp only [hge, ite_true, hc, ite_false]
    have hdiff : (BitVec.ofNat 32 x - BitVec.ofNat 32 r0 + 8380417#32).toNat = x - r0 + 8380417 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (8380417#32).toNat = 8380417 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl, hxM, hrM, h1, h2]
    rw [BitVec.toNat_sub, hdiff, show (8380417#32).toNat = 8380417 from rfl, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show 4294967296 - 8380417 + (x - r0 + 8380417) = 4294967296 + (x - r0) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : (4294967296 - r0 + x) % 4294967296 = 4294967296 - r0 + x := Nat.mod_eq_of_lt (by omega)
    have h2 : (4294967296 - r0 + x + 8380417) % 4294967296 = x + 8380417 - r0 := by
      rw [show 4294967296 - r0 + x + 8380417 = 4294967296 + (x + 8380417 - r0) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hc : x + 8380417 - r0 < 8380417 := by omega
    rw [h1, h2]; simp only [hge, ite_false, hc, ite_true, BitVec.sub_zero]
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (8380417#32).toNat = 8380417 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 32 = 4294967296 from rfl, hxM, hrM, h1, h2,
      Nat.mod_eq_of_lt (by omega)]

private theorem r0Minus1_bv_eq {r0 : Nat} (hr0 : r0 < q) :
    (BitVec.ofNat 32 r0 + 8380416#32 -
      if (r0 + 8380416) % 4294967296 < 8380417 then 0#32 else 8380417#32).setWidth 64 =
    BitVec.ofNat 64 (if r0 = 0 then q - 1 else r0 - 1) := by
  unfold q at hr0 ⊢
  have hr32 : r0 % 4294967296 = r0 := Nat.mod_eq_of_lt (by omega)
  have hsum : (r0 + 8380416) % 4294967296 = r0 + 8380416 := Nat.mod_eq_of_lt (by omega)
  rw [hsum]
  apply BitVec.eq_of_toNat_eq
  by_cases hz : r0 = 0
  · subst hz
    have hc : 0 + 8380416 < 8380417 := by omega
    simp only [ite_true, hc, BitVec.sub_zero, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  · have hc : ¬ (r0 + 8380416 < 8380417) := by omega
    simp only [hz, ite_false, hc]
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add,
      show (8380416#32).toNat = 8380416 from rfl, show (8380417#32).toNat = 8380417 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 32 = 4294967296 from rfl, show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
      hr32, hsum,
      show 4294967296 - 8380417 + (r0 + 8380416) = 4294967296 + (r0 - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (show r0 - 1 < 18446744073709551616 by omega)]

private theorem xor_q_sub_1_eq_zero_iff {r1Num : Nat} (hr1 : r1Num < q) :
    (BitVec.ofNat 32 r1Num ^^^ 8380416#32 = 0#32) ↔ r1Num = q - 1 := by
  rw [BitVec.xor_eq_zero_iff]; unfold q at hr1 ⊢
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, show (8380416#32).toNat = 8380416 from rfl] at this; omega
  · intro h; rw [h]

/-! ## 10. `mldsa_elem_decompose_44` (4 stages, 82 instructions, 346 bytes) -/

private theorem dec44_stage4 (s : State) (r1Num r0 r0Minus1 SP : Nat) (isWrap : Bool)
    (hr1 : r1Num < q) (hr0 : r0 < q) (hr0m : r0Minus1 < q)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose44 + 0xf2))
    (h8 : s.regs 8 = BitVec.ofNat 64 r1Num)
    (h0 : s.regs 0 = BitVec.ofNat 64 (if isWrap then 1 else 0))
    (h1 : s.regs 1 = BitVec.ofNat 64 r0)
    (h2 : s.regs 2 = BitVec.ofNat 64 r0Minus1)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 190464)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hq0_le := (div_mod_44_approx hr1).1
  have hq0_lt := (div_mod_44_approx hr1).2
  have hmul := bv64_mul44_shr23 hr1
  have hrem := bv32_mul_neg_two_gamma2_44_add hr1 hq0_le
  unfold q at hr1 hr0 hr0m
  janus64_run
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [setWidth_32_setWidth_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 (show r0 < 2 ^ 32 by omega),
      setWidth_32_ofNat_64 (show r0Minus1 < 2 ^ 32 by omega),
      hmul, setWidth_32_ofNat_64 (show (r1Num * 44) / 2 ^ 23 < 2 ^ 32 by omega)]
    have hrem_nat : (r1Num % 4294967296 +
        (BitVec.ofNat 32 ((r1Num * 44) / 2 ^ 23) * 4294776832#32).toNat % 4294967296) % 4294967296 =
        r1Num - (r1Num * 44) / 2 ^ 23 * 190464 := by
      have := congrArg BitVec.toNat hrem
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show r1Num - (r1Num * 44) / 2 ^ 23 * 190464 < 2 ^ 32 by omega)] at this
      have hmlt := (BitVec.ofNat 32 ((r1Num * 44) / 2 ^ 23) * 4294776832#32).isLt
      omega
    rw [hrem_nat]
    have hq_eq : (BitVec.ofNat 8 ((if r1Num - (r1Num * 44) / 2 ^ 23 * 190464 < 190464 then 0#8 else 1#8).toNat % 256)).setWidth 32 +
        BitVec.ofNat 32 ((r1Num * 44) / 2 ^ 23) = BitVec.ofNat 32 (r1Num / 190464) := by
      apply BitVec.eq_of_toNat_eq
      by_cases hc : r1Num - (r1Num * 44) / 2 ^ 23 * 190464 < 190464
      · simp only [hc, ite_true, show (0#8).toNat = 0 from rfl, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show (r1Num * 44) / 2 ^ 23 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show r1Num / 190464 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show 0 % 256 % 2 ^ 8 % 2 ^ 32 + (r1Num * 44) / 2 ^ 23 < 2 ^ 32 by omega)]
        omega
      · simp only [hc, ite_false, show (1#8).toNat = 1 from rfl, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show (r1Num * 44) / 2 ^ 23 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show r1Num / 190464 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show 1 % 256 % 2 ^ 8 % 2 ^ 32 + (r1Num * 44) / 2 ^ 23 < 2 ^ 32 by omega)]
        omega
    rw [hq_eq]
    cases isWrap
    · simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, ite_true, BitVec.or_comm]
    · simp only [ite_true, Bool.toNat_true]
      have h1eq : (BitVec.ofNat 8 (1 % 256) = 0#8) = False := by decide
      simp only [h1eq, ite_false, BitVec.or_comm]
  · simp [BitVec.ofNat_add]
  · intro a ha
    simp only [
      bytes_writeLE_outside _ (show a < SP - 9 ∨ SP - 9 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 10 ∨ SP - 10 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 1 ∨ SP - 1 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 3 ∨ SP - 3 + 1 ≤ a by omega)]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem dec44_stage3 (s : State) (x r0 SP : Nat)
    (hx : x < q) (hr0 : r0 < q)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose44 + 0x87))
    (h0 : s.regs 0 = 0#64)
    (h1 : s.regs 1 = BitVec.ofNat 64 r0)
    (h2 : s.regs 2 = BitVec.ofNat 64 x)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let r1Num := if x ≥ r0 then x - r0 else x + q - r0
    let r0Minus1 := if r0 = 0 then q - 1 else r0 - 1
    let isWrap := decide (r1Num = q - 1)
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 190464)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  dsimp only
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  let r1Num : Nat := if x ≥ r0 then x - r0 else x + q - r0
  let r0Minus1 : Nat := if r0 = 0 then q - 1 else r0 - 1
  let isWrap : Bool := decide (r1Num = q - 1)
  have hr1lt : r1Num < q := by unfold r1Num; unfold q at hx hr0 ⊢; split <;> omega
  have hr0mlt : r0Minus1 < q := by unfold r0Minus1; unfold q at hr0 ⊢; split <;> omega
  have hx32 : x < 2 ^ 32 := by unfold q at hx; omega
  have hr032 : r0 < 2 ^ 32 := by unfold q at hr0; omega
  have hr1bv : (BitVec.ofNat 32 x - BitVec.ofNat 32 r0 + 8380417#32 -
      if ((4294967296 - r0 % 4294967296 + x % 4294967296) % 4294967296 + 8380417) % 4294967296 < 8380417
      then 0#32 else 8380417#32) = BitVec.ofNat 32 r1Num := r1Num_bv_eq hx hr0
  janus64_run until [base_elemDecompose44 + 0xf2]
  refine Reaches.mono (dec44_stage4 _ r1Num r0 r0Minus1 SP isWrap hr1lt hr0 hr0mlt rfl ?_ ?_ ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 8 = r1Num
    dsimp only
    rw [setRegF_ne (by decide), setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_8_64_32_8, setWidth_32_ofNat_64 hx32, setWidth_32_ofNat_64 hr032,
      ct_barrier_eq_zero, ite_not_eq, hr1bv]
    rw [signExtend_of_lt (show (BitVec.ofNat 32 r1Num).toNat < 2 ^ 31 by unfold q at hr1lt; rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r1Num < 2 ^ 32 by unfold q at hr1lt; omega)]
  · -- regs 0 = isWrap
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [ setWidth_32_setWidth_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 hx32, setWidth_32_ofNat_64 hr032, ct_barrier_eq_zero, ite_not_eq, hr1bv]
    rw [bv8_mov_si_1]
    by_cases hw : r1Num = q - 1
    · have hx0 := (xor_q_sub_1_eq_zero_iff hr1lt).mpr hw
      rw [hx0]; simp only [ite_true, isWrap, hw, decide_true]; rfl
    · have hx0 : ¬ (BitVec.ofNat 32 r1Num ^^^ 8380416#32 = 0#32) := fun h => hw ((xor_q_sub_1_eq_zero_iff hr1lt).mp h)
      simp only [hx0, ite_false, isWrap, hw, decide_false]; rfl
  · -- regs 1 = r0
    exact h1
  · -- regs 2 = r0Minus1
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_32_add_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 hr032, show (8380416#64).setWidth 32 = 8380416#32 from rfl,
      ct_barrier_eq_zero, ite_not_eq]
    exact r0Minus1_bv_eq hr0
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZ]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨hret, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · simp only [bytes_writeLE_outside _ (show a < SP - 4 ∨ SP - 4 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 5 ∨ SP - 5 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

private theorem dec44_stage2 (s : State) (x rem SP : Nat)
    (hx : x < q) (hrem : rem < 190464)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose44 + 0x3c))
    (h2 : s.regs 2 = BitVec.ofNat 64 x)
    (h6 : s.regs 6 = BitVec.ofNat 64 rem)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let r0 := if rem ≤ 95232 then rem else rem + q - 190464
    let r1Num := if x ≥ r0 then x - r0 else x + q - r0
    let r0Minus1 := if r0 = 0 then q - 1 else r0 - 1
    let isWrap := decide (r1Num = q - 1)
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 190464)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  dsimp only
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  let r0 : Nat := if rem ≤ 95232 then rem else rem + q - 190464
  have hr0lt : r0 < q := by unfold r0; unfold q; split <;> omega
  janus64_run until [base_elemDecompose44 + 0x87]
  refine Reaches.mono (dec44_stage3 _ x r0 SP hx hr0lt rfl ?_ ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 0 = 0
    rfl
  · -- regs 1 = r0
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_32_add_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 (show rem < 2 ^ 32 by omega),
      show (8189953#64).setWidth 32 = 8189953#32 from rfl,
      ct_barrier_eq_zero, ite_not_eq]
    have hltq : (rem + 8189953) % 4294967296 < 8380417 := by omega
    simp only [hltq, ite_true, BitVec.sub_zero]
    unfold r0 q
    apply BitVec.eq_of_toNat_eq
    rw [Nat.mod_eq_of_lt (show rem < 4294967296 by omega)]
    by_cases hle : rem ≤ 95232
    · have hlt95 : rem < 95233 := by omega
      simp only [hle, ite_true, hlt95]
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
    · have hlt95 : ¬ (rem < 95233) := by omega
      simp only [hle, ite_false, hlt95]
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, show (8189953#32).toNat = 8189953 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show rem + 8189953 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show rem + 8189953 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show rem + 8380417 - 190464 < 2 ^ 64 by omega)]
      omega
  · -- regs 2 = x
    exact h2
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZ]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨hret, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · simp only [bytes_writeLE_outside _ (show a < SP - 8 ∨ SP - 8 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 6 ∨ SP - 6 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

/-- 10. Headline binary correctness theorem for live-linked `mldsa_elem_decompose_44`
(`ml_dsa::proof_harness::elem_decompose_44`, FIPS 204 Algorithm 36 for ML-DSA-44).
Returns `(r0 << 32) | r1`, where `r1 = elem_high_bits_44(x)` and `r0 = elem_low_bits_44(x)`.
Uses the 10 System V x86-64 red-zone bytes `[SP - 10, SP)` for ctutils barriers. -/
theorem mldsa_elem_decompose_44_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hxq : x.toNat < q)
    (hrip : s0.rip = BitVec.ofNat 64 base_elemDecompose44)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = elemDecompose44Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hx31 : x.toNat < 2 ^ 31 := by unfold q at hxq; omega
  have hq0_le := (div_mod_44_approx hxq).1
  have hq0_lt := (div_mod_44_approx hxq).2
  have hmul := bv64_mul44_shr23 hxq
  have hrem_bv := bv32_mul_neg_two_gamma2_44_add hxq hq0_le
  have hrem_lt : x.toNat % 190464 < 190464 := Nat.mod_lt _ (by omega)
  janus64_run until [base_elemDecompose44 + 0x3c]
  refine Reaches.mono (dec44_stage2 _ x.toNat (x.toNat % 190464) SP hxq hrem_lt rfl ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 2 = x
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [ hx, signExtend_of_lt hx31]
  · -- regs 6 = x % 190464
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [hx, signExtend_of_lt hx31, hmul,
      setWidth_32_setWidth_64,
      setWidth_32_ofNat_64 (show x.toNat < 2 ^ 32 by omega),
      setWidth_32_ofNat_64 (show (x.toNat * 44) / 2 ^ 23 < 2 ^ 32 by omega)]
    have hrem_nat : ((BitVec.ofNat 32 ((x.toNat * 44) / 2 ^ 23) * 4294776832#32).toNat % 4294967296 +
        (BitVec.ofNat 64 x.toNat).toNat % 4294967296) % 4294967296 = x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 := by
      have := congrArg BitVec.toNat hrem_bv
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 < 2 ^ 32 by omega)] at this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]
      have hmlt := (BitVec.ofNat 32 ((x.toNat * 44) / 2 ^ 23) * 4294776832#32).isLt
      omega
    rw [hrem_nat, hrem_bv, bv32_select_xor_neg_mask]
    apply BitVec.eq_of_toNat_eq
    by_cases hc : x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 < 190464
    · simp only [hc, ite_true]
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.toNat % 190464 < 2 ^ 64 by omega)]
      omega
    · simp only [hc, ite_false]
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, show (190464#32).toNat = 190464 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 < 2 ^ 32 by omega),
        show 2 ^ 32 - 190464 + (x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464) = 2 ^ 32 + (x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 - 190464) by omega,
        Nat.add_mod_left,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 - 190464 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat * 44) / 2 ^ 23 * 190464 - 190464 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.toNat % 190464 < 2 ^ 64 by omega)]
      omega
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZacc]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨?_, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · rw [hret]; unfold elemDecompose44Spec fips204DecomposeSpec; simp only [decide_eq_true_eq, show (190464 : Nat) / 2 = 95232 from rfl]
      · simp only [bytes_writeLE_outside _ (show a < SP - 7 ∨ SP - 7 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 2 ∨ SP - 2 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

/-! ## 11. `mldsa_elem_decompose_65_87` (4 stages, 83 instructions, 340 bytes) -/

private theorem dec6587_stage4 (s : State) (r1Num r0 r0Minus1 SP : Nat) (isWrap : Bool)
    (hr1 : r1Num < q) (hr0 : r0 < q) (hr0m : r0Minus1 < q)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose6587 + 0xee))
    (h7 : s.regs 7 = BitVec.ofNat 64 r1Num)
    (h0 : s.regs 0 = BitVec.ofNat 64 (if isWrap then 1 else 0))
    (h1 : s.regs 1 = BitVec.ofNat 64 r0)
    (h2 : s.regs 2 = BitVec.ofNat 64 r0Minus1)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 523776)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hq0_le := (div_mod_6587_approx hr1).1
  have hq0_lt := (div_mod_6587_approx hr1).2
  have hsar := bv32_sar19_of_lt hr1
  have hrem := bv32_mul_neg_two_gamma2_6587_add hr1 hq0_le
  unfold q at hr1 hr0 hr0m
  janus64_run
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [setWidth_32_setWidth_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 (show r1Num < 2 ^ 32 by omega),
      setWidth_32_ofNat_64 (show r0 < 2 ^ 32 by omega),
      setWidth_32_ofNat_64 (show r0Minus1 < 2 ^ 32 by omega), hsar]
    have hrem_nat : ((BitVec.ofNat 32 (r1Num / 2 ^ 19) * 4294443520#32).toNat % 4294967296 +
        r1Num % 4294967296) % 4294967296 = r1Num - (r1Num / 2 ^ 19) * 523776 := by
      have := congrArg BitVec.toNat hrem
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show r1Num - (r1Num / 2 ^ 19) * 523776 < 2 ^ 32 by omega)] at this
      have hmlt := (BitVec.ofNat 32 (r1Num / 2 ^ 19) * 4294443520#32).isLt
      omega
    rw [hrem_nat]
    have hq_eq : (BitVec.ofNat 8 ((if r1Num - (r1Num / 2 ^ 19) * 523776 < 523776 then 0#8 else 1#8).toNat % 256)).setWidth 32 +
        BitVec.ofNat 32 (r1Num / 2 ^ 19) = BitVec.ofNat 32 (r1Num / 523776) := by
      apply BitVec.eq_of_toNat_eq
      by_cases hc : r1Num - (r1Num / 2 ^ 19) * 523776 < 523776
      · simp only [hc, ite_true, show (0#8).toNat = 0 from rfl, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]; omega
      · simp only [hc, ite_false, show (1#8).toNat = 1 from rfl, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat]; omega
    rw [hq_eq]
    cases isWrap
    · simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, ite_true, BitVec.or_comm]
    · simp only [ite_true, Bool.toNat_true]
      have h1eq : (BitVec.ofNat 8 (1 % 256) = 0#8) = False := by decide
      simp only [h1eq, ite_false, BitVec.or_comm]
  · simp [BitVec.ofNat_add]
  · intro a ha
    simp only [
      bytes_writeLE_outside _ (show a < SP - 9 ∨ SP - 9 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 10 ∨ SP - 10 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 1 ∨ SP - 1 + 1 ≤ a by omega),
      bytes_writeLE_outside _ (show a < SP - 3 ∨ SP - 3 + 1 ≤ a by omega)]
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem dec6587_stage3 (s : State) (x : BitVec 32) (r0 SP : Nat)
    (hxq : x.toNat < q) (hr0 : r0 < q)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose6587 + 0x81))
    (h0 : s.regs 0 = 0#64)
    (h1 : s.regs 1 = BitVec.ofNat 64 r0)
    (h7 : (s.regs 7).setWidth 32 = x)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let r1Num := if x.toNat ≥ r0 then x.toNat - r0 else x.toNat + q - r0
    let r0Minus1 := if r0 = 0 then q - 1 else r0 - 1
    let isWrap := decide (r1Num = q - 1)
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 523776)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  dsimp only
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hxNat : (s.regs 7).toNat % 4294967296 = x.toNat := reg_toNat_mod_eq h7
  have hxEq : x = BitVec.ofNat 32 x.toNat := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  let r1Num : Nat := if x.toNat ≥ r0 then x.toNat - r0 else x.toNat + q - r0
  let r0Minus1 : Nat := if r0 = 0 then q - 1 else r0 - 1
  let isWrap : Bool := decide (r1Num = q - 1)
  have hr1lt : r1Num < q := by unfold r1Num; unfold q at hxq hr0 ⊢; split <;> omega
  have hr0mlt : r0Minus1 < q := by unfold r0Minus1; unfold q at hr0 ⊢; split <;> omega
  have hr032 : r0 < 2 ^ 32 := by unfold q at hr0; omega
  have hr1bv : (x - BitVec.ofNat 32 r0 + 8380417#32 -
      if ((4294967296 - r0 % 4294967296 + x.toNat) % 4294967296 + 8380417) % 4294967296 < 8380417
      then 0#32 else 8380417#32) = BitVec.ofNat 32 r1Num := by
    have hmod : x.toNat % 4294967296 = x.toNat := Nat.mod_eq_of_lt x.isLt
    have h0 := r1Num_bv_eq hxq hr0
    rw [hmod] at h0
    simpa only [← hxEq] using h0
  janus64_run until [base_elemDecompose6587 + 0xee]
  refine Reaches.mono (dec6587_stage4 _ r1Num r0 r0Minus1 SP isWrap hr1lt hr0 hr0mlt rfl ?_ ?_ ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 7 = r1Num
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [ setWidth_32_setWidth_64, setWidth_8_64_32_8, h7, hxNat,
      setWidth_32_ofNat_64 hr032, ct_barrier_eq_zero, ite_not_eq, hr1bv]
    exact setWidth_64_ofNat_32 (show r1Num < 2 ^ 32 by unfold q at hr1lt; omega)
  · -- regs 0 = isWrap
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_8_64_32_8, h7, hxNat,
      setWidth_32_ofNat_64 hr032, ct_barrier_eq_zero, ite_not_eq, hr1bv]
    rw [bv8_mov_si_1]
    by_cases hw : r1Num = q - 1
    · have hx0 := (xor_q_sub_1_eq_zero_iff hr1lt).mpr hw
      rw [hx0]; simp only [ite_true, isWrap, hw, decide_true]; rfl
    · have hx0 : ¬ (BitVec.ofNat 32 r1Num ^^^ 8380416#32 = 0#32) := fun h => hw ((xor_q_sub_1_eq_zero_iff hr1lt).mp h)
      simp only [hx0, ite_false, isWrap, hw, decide_false]; rfl
  · -- regs 1 = r0
    exact h1
  · -- regs 2 = r0Minus1
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_32_add_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 hr032, show (8380416#64).setWidth 32 = 8380416#32 from rfl,
      ct_barrier_eq_zero, ite_not_eq]
    exact r0Minus1_bv_eq hr0
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZ]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨hret, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · simp only [bytes_writeLE_outside _ (show a < SP - 4 ∨ SP - 4 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 5 ∨ SP - 5 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

private theorem dec6587_stage2 (s : State) (x : BitVec 32) (rem SP : Nat)
    (hxq : x.toNat < q) (hrem : rem < 523776)
    (hrip : s.rip = BitVec.ofNat 64 (base_elemDecompose6587 + 0x36))
    (h2 : s.regs 2 = BitVec.ofNat 64 rem)
    (h7 : (s.regs 7).setWidth 32 = x)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZ : s.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let r0 := if rem ≤ 261888 then rem else rem + q - 523776
    let r1Num := if x.toNat ≥ r0 then x.toNat - r0 else x.toNat + q - r0
    let r0Minus1 := if r0 = 0 then q - 1 else r0 - 1
    let isWrap := decide (r1Num = q - 1)
    Reaches program s (IsReturn fun sf =>
      sf.regs 0 =
        (((BitVec.ofNat 32 (if isWrap then r0Minus1 else r0)).setWidth 64 <<< 32) |||
         (BitVec.ofNat 32 (if isWrap then 0 else r1Num / 523776)).setWidth 64) ∧
      sf.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → sf.mem.bytes a = s.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sf.regs reg = s.regs reg)) := by
  dsimp only
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  let r0 : Nat := if rem ≤ 261888 then rem else rem + q - 523776
  have hr0lt : r0 < q := by unfold r0; unfold q; split <;> omega
  janus64_run until [base_elemDecompose6587 + 0x81]
  refine Reaches.mono (dec6587_stage3 _ x r0 SP hxq hr0lt rfl ?_ ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 0 = 0
    rfl
  · -- regs 1 = r0
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [
      setWidth_32_setWidth_64, setWidth_32_add_64, setWidth_8_64_32_8,
      setWidth_32_ofNat_64 (show rem < 2 ^ 32 by omega),
      show (7856641#64).setWidth 32 = 7856641#32 from rfl,
      ct_barrier_eq_zero, ite_not_eq]
    have hltq : (rem + 7856641) % 4294967296 < 8380417 := by omega
    simp only [hltq, ite_true, BitVec.sub_zero]
    unfold r0 q
    apply BitVec.eq_of_toNat_eq
    rw [Nat.mod_eq_of_lt (show rem < 4294967296 by omega)]
    by_cases hle : rem ≤ 261888
    · have hlt261 : rem < 261889 := by omega
      simp only [hle, ite_true, hlt261]
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)]
    · have hlt261 : ¬ (rem < 261889) := by omega
      simp only [hle, ite_false, hlt261]
      rw [BitVec.toNat_setWidth, BitVec.toNat_add, show (7856641#32).toNat = 7856641 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show rem < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show rem + 7856641 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show rem + 7856641 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show rem + 8380417 - 523776 < 2 ^ 64 by omega)]
      omega
  · -- regs 7 low 32 = x
    exact h7
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZ]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨hret, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · simp only [bytes_writeLE_outside _ (show a < SP - 8 ∨ SP - 8 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 6 ∨ SP - 6 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

/-- 11. Headline binary correctness theorem for live-linked `mldsa_elem_decompose_65_87`
(`ml_dsa::proof_harness::elem_decompose_65_87`, FIPS 204 Algorithm 36 for ML-DSA-65/87).
Returns `(r0 << 32) | r1`, where `r1 = elem_high_bits_65_87(x)` and `r0 = elem_low_bits_65_87(x)`.
Uses the 10 System V x86-64 red-zone bytes `[SP - 10, SP)` for ctutils barriers. -/
theorem mldsa_elem_decompose_65_87_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hxq : x.toNat < q)
    (hrip : s0.rip = BitVec.ofNat 64 base_elemDecompose6587)
    (hx : (s0.regs 7).setWidth 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPge : 10 ≤ SP)
    (hRZacc : s0.mem.accessible (SP - 10) 10 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = elemDecompose6587Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (SP - 10 ≤ a ∧ a < SP) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg)) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hxNat : (s0.regs 7).toNat % 4294967296 = x.toNat := reg_toNat_mod_eq hx
  have hxEq : x = BitVec.ofNat 32 x.toNat := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  have hq0_le := (div_mod_6587_approx hxq).1
  have hq0_lt := (div_mod_6587_approx hxq).2
  have hsar := bv32_sar19_of_lt hxq
  have hrem_bv := bv32_mul_neg_two_gamma2_6587_add hxq hq0_le
  have hrem_lt : x.toNat % 523776 < 523776 := Nat.mod_lt _ (by omega)
  janus64_run until [base_elemDecompose6587 + 0x36]
  refine Reaches.mono (dec6587_stage2 _ x (x.toNat % 523776) SP hxq hrem_lt rfl ?_ ?_ ?_ hSPge ?_ ?_ ?_) ?_
  · -- regs 2 = x % 523776
    dsimp only
    repeat rw [setRegF_ne (by decide)]
    rw [setRegF_eq]
    simp only [setWidth_32_setWidth_64, hx, hxNat]
    have hxt : (BitVec.ofNat 32 x.toNat).toNat = x.toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
    rw [hxEq, hxt, hsar]
    have hrem_nat : ((BitVec.ofNat 32 (x.toNat / 2 ^ 19) * 4294443520#32).toNat % 4294967296 +
        x.toNat) % 4294967296 = x.toNat - (x.toNat / 2 ^ 19) * 523776 := by
      have := congrArg BitVec.toNat hrem_bv
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by exact x.isLt),
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 < 2 ^ 32 by omega)] at this
      have hmlt := (BitVec.ofNat 32 (x.toNat / 2 ^ 19) * 4294443520#32).isLt
      omega
    rw [hrem_nat, hrem_bv, bv32_select_xor_neg_mask]
    apply BitVec.eq_of_toNat_eq
    by_cases hc : x.toNat - (x.toNat / 2 ^ 19) * 523776 < 523776
    · simp only [hc, ite_true]
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.toNat % 523776 < 2 ^ 64 by omega)]
      omega
    · simp only [hc, ite_false]
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, show (523776#32).toNat = 523776 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 < 2 ^ 32 by omega),
        show 2 ^ 32 - 523776 + (x.toNat - (x.toNat / 2 ^ 19) * 523776) = 2 ^ 32 + (x.toNat - (x.toNat / 2 ^ 19) * 523776 - 523776) by omega,
        Nat.add_mod_left,
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 - 523776 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show x.toNat - (x.toNat / 2 ^ 19) * 523776 - 523776 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.toNat % 523776 < 2 ^ 64 by omega)]
      omega
  · -- regs 7 low 32 = x
    exact hx
  · -- regs 4 = SP
    exact hSP
  · simp only [accessible_writeLE, hRZacc]
  · simp only [accessible_writeLE, hSPacc]
  · rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  · rintro (sf | ⟨n, k, sf⟩) hpost
    · rcases hpost with ⟨hret, hsp, hmem, hregs⟩
      refine ⟨?_, hsp, mem_bytes_chain (fun a ha => ?_) hmem, fun reg hreg => ?_⟩
      · rw [hret]; unfold elemDecompose6587Spec fips204DecomposeSpec; simp only [decide_eq_true_eq, show (523776 : Nat) / 2 = 261888 from rfl]
      · simp only [bytes_writeLE_outside _ (show a < SP - 7 ∨ SP - 7 + 1 ≤ a by omega),
          bytes_writeLE_outside _ (show a < SP - 2 ∨ SP - 2 + 1 ≤ a by omega)]
      · rw [hregs reg hreg]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; repeat rw [setRegF_ne (by decide)])
    · cases hpost

end MldsaX86
