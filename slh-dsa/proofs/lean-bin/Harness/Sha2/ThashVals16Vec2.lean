/-
More rewrite lemmas for thash_values::<16>'s address bytes (0x2191a8 to 0x219274): byte reads of the
byte-swapped tree and words, and shifts of zero-extended lanes.
-/
import Harness.Sha2.ThashVals16Vec
open Arm64 Harness.Adrs

namespace Harness.Sha2.ThashVals16.Vec

theorem sw_ushr {m : Nat} (y : BitVec m) (k : Nat) (h : m ≤ 128) :
    BitVec.setWidth 128 y >>> k = BitVec.setWidth 128 (y >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h1 : k + i < m
  · have : k + i < 128 := by omega
    simp [h1, this]
  · simp only [BitVec.getLsbD_of_ge y (k + i) (by omega), Bool.and_false]

theorem ex_shrN {n : Nat} (t : BitVec n) (j w k : Nat) (h : j + k + w ≤ n) :
    (t >>> k).extractLsb' j w = t.extractLsb' (j + k) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have : j + i < n := by omega
  simp [Nat.add_comm, Nat.add_left_comm]

theorem tr8 (x : BitVec 32) : BitVec.truncate 8 x = x.extractLsb' 0 8 := by bv_slice

theorem rb0 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t) = t.extractLsb' 56 8 := by
  simp only [rev64]; bv_slice

theorem rb1 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 8) = t.extractLsb' 48 8 := by
  simp only [rev64]; bv_slice

theorem rb2 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 16) = t.extractLsb' 40 8 := by
  simp only [rev64]; bv_slice

theorem rb3 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 24) = t.extractLsb' 32 8 := by
  simp only [rev64]; bv_slice

theorem rb4 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 32) = t.extractLsb' 24 8 := by
  simp only [rev64]; bv_slice

theorem rb5 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 40) = t.extractLsb' 16 8 := by
  simp only [rev64]; bv_slice

theorem rb6 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 48) = t.extractLsb' 8 8 := by
  simp only [rev64]; bv_slice

theorem rb7 (t : BitVec 64) : BitVec.zeroExtend 8 (rev64 t >>> 56) = t.extractLsb' 0 8 := by
  simp only [rev64]; bv_slice

theorem w3b0 (w : BitVec 32) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (be32 w) >>> 24) = w.extractLsb' 0 8 := by
  simp only [be32]; bv_slice

theorem sw8 {m : Nat} (x : BitVec m) (h : 8 ≤ m) : BitVec.setWidth 8 x = x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  simp

/-- The lane normal form, with the byte reads. -/
macro "lanes2" : tactic => `(tactic| simp (config := { decide := true }) only [BitVec.shiftLeft_zero, BitVec.zero_or, lane8, lane16,
  lane32, lane64, swm8, swm16, swm32, swm64, ex_self, ex_zero, ex_ex, sw_sw, asm4, asmU, asm2,
  ex_lo, ex_hi, ex_sw, ex_lo128, ex_hi128, ex_lo128', ex_hi128', sw_sw2, mask64_8, ex_shr, rvbe, bytes8, sw128_64, insL1, insL2, insL3, lo32or, ex128lo64, insL6,
  exl_8_8, exh_8_8, exl_16_8, exh_16_8, exl_24_8, exh_24_8, exl_32_8, exh_32_8, exl_40_8, exh_40_8, exl_48_8, exh_48_8, exl_56_8, exh_56_8, exl_64_8, exh_64_8, exl_72_8, exh_72_8, exl_80_8, exh_80_8, exl_88_8, exh_88_8, exl_96_8, exh_96_8, exl_104_8, exh_104_8, exl_112_8, exh_112_8, exl_120_8, exh_120_8, exl_8_16, exh_8_16, exl_16_16, exh_16_16, exl_24_16, exh_24_16, exl_32_16, exh_32_16, exl_40_16, exh_40_16, exl_48_16, exh_48_16, exl_56_16, exh_56_16, exl_64_16, exh_64_16, exl_72_16, exh_72_16, exl_80_16, exh_80_16, exl_88_16, exh_88_16, exl_96_16, exh_96_16, exl_104_16, exh_104_16, exl_112_16, exh_112_16, exl_8_32, exh_8_32, exl_16_32, exh_16_32, exl_24_32, exh_24_32, exl_32_32, exh_32_32, exl_40_32, exh_40_32, exl_48_32, exh_48_32, exl_56_32, exh_56_32, exl_64_32, exh_64_32, exl_72_32, exh_72_32, exl_80_32, exh_80_32, exl_88_32, exh_88_32, exl_96_32, exh_96_32, exl_8_64, exh_8_64, exl_16_64, exh_16_64, exl_24_64, exh_24_64, exl_32_64, exh_32_64, exl_40_64, exh_40_64, exl_48_64, exh_48_64, exl_56_64, exh_56_64, exl_64_64, exh_64_64, asmH, asm8,
  Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, sw_ushr, ex_shrN, tr8, rb0, rb1, rb2, rb3, rb4, rb5, rb6, rb7, w3b0])

end Harness.Sha2.ThashVals16.Vec
