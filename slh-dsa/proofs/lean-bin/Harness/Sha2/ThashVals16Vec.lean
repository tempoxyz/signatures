/-
Rewrite lemmas for the model's SIMD terms in thash_values::<16>'s address serialization: each
states what one stepped instruction pattern computes, so the stepped proofs rewrite instead of
comparing bits.
-/
import Harness.Sha2.ThashVals16Base
import ProofLib.BV.ReflectROBDD

namespace Harness.Sha2.ThashVals16.Vec

theorem sw_shr (y : BitVec 64) (k : Nat) :
    BitVec.setWidth 128 y >>> k &&& 18446744073709551615#128 = BitVec.setWidth 128 (y >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · have : (18446744073709551615#128).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [h]
    simp only [this, Bool.and_true, hi, decide_true]
    by_cases hk : k + i < 128
    · simp [hk]
    · simp only [hk, decide_false, Bool.false_and]
      exact (BitVec.getLsbD_of_ge y _ (by omega)).symm
  · have : (18446744073709551615#128).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp [h]
    simp only [this, Bool.and_false, BitVec.getLsbD_of_ge y (k + i) (by omega), Bool.and_false]

theorem dl (y : BitVec 64) :
    (0#128 ||| (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<< 0 |||
      (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<< 64) >>> 0 &&&
        18446744073709551615#128 = BitVec.setWidth 128 y := by
  bv_slice

theorem dh (y : BitVec 64) :
    (0#128 ||| (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<< 0 |||
      (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<< 64) >>> 64 &&&
        18446744073709551615#128 = BitVec.setWidth 128 y := by
  bv_slice

theorem pack (p q : BitVec 64) :
    0#128 ||| BitVec.setWidth 128 p <<< 0 ||| BitVec.setWidth 128 q <<< 64 = q ++ p := by
  bv_slice

/-- `ushl v.2d` of a duplicated doubleword by two right shifts. -/
theorem ush2d (y : BitVec 64) (a b : Nat) :
    0#128 |||
        (((0#128 |||
                      (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                        0 |||
                    (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                      64) >>>
                  0 &&&
                18446744073709551615#128) >>>
              a &&&
            18446744073709551615#128) <<<
          0 |||
      (((0#128 |||
                    (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                      0 |||
                  (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                    64) >>>
                64 &&&
              18446744073709551615#128) >>>
            b &&&
          18446744073709551615#128) <<<
        64 = (y >>> b) ++ (y >>> a) := by
  rw [dl, dh, sw_shr, sw_shr, pack]

/-- `ushl v.2d` of a duplicated doubleword by shift 0 (low lane) and a right shift (high lane). -/
theorem ush2d0 (y : BitVec 64) (b : Nat) :
    0#128 |||
        (((0#128 |||
                        (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                          0 |||
                      (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                        64) >>>
                    0 &&&
                  18446744073709551615#128) <<<
                Int.toNat 0 &&&
              18446744073709551615#128 &&&
            18446744073709551615#128) <<<
          0 |||
      (((0#128 |||
                    (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                      0 |||
                  (BitVec.setWidth 128 y &&& 18446744073709551615#128 &&& 18446744073709551615#128) <<<
                    64) >>>
                64 &&&
              18446744073709551615#128) >>>
            b &&&
          18446744073709551615#128) <<<
        64 = (y >>> b) ++ y := by
  rw [dl, dh, sw_shr]
  generalize y >>> b = z
  simp only [Int.reduceToNat]
  bv_slice


/-! ## Lane normal form

The model builds each SIMD result as an `|||` of lanes `x >>> k &&& mask` shifted into place.
`lane` turns a lane into an `extractLsb'`, the `ex_*` lemmas read it off an `++`, and the `asm*`
lemmas reassemble the shifted lanes into an `++`. -/

theorem mask_bit (w i : Nat) (hw : w ≤ 128) (hi : i < 128) :
    (BitVec.ofNat 128 (2 ^ w - 1)).getLsbD i = decide (i < w) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]

theorem lane_gen (x : BitVec 128) (k w : Nat) (hw : w ≤ 128) :
    x >>> k &&& BitVec.ofNat 128 (2 ^ w - 1) = BitVec.setWidth 128 (x.extractLsb' k w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask_bit w i hw hi, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < w <;> simp [h, hi]

theorem lane8 (x : BitVec 128) (k : Nat) :
    x >>> k &&& 255#128 = BitVec.setWidth 128 (x.extractLsb' k 8) := lane_gen x k 8 (by decide)
theorem lane16 (x : BitVec 128) (k : Nat) :
    x >>> k &&& 65535#128 = BitVec.setWidth 128 (x.extractLsb' k 16) := lane_gen x k 16 (by decide)
theorem lane32 (x : BitVec 128) (k : Nat) :
    x >>> k &&& 4294967295#128 = BitVec.setWidth 128 (x.extractLsb' k 32) := lane_gen x k 32 (by decide)
theorem lane64 (x : BitVec 128) (k : Nat) :
    x >>> k &&& 18446744073709551615#128 = BitVec.setWidth 128 (x.extractLsb' k 64) :=
  lane_gen x k 64 (by decide)

theorem swm_gen {m : Nat} (y : BitVec m) (w : Nat) (hw : w ≤ 128) (hm : m ≤ w) :
    BitVec.setWidth 128 y &&& BitVec.ofNat 128 (2 ^ w - 1) = BitVec.setWidth 128 y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, mask_bit w i hw hi, BitVec.getLsbD_setWidth]
  by_cases h : i < w
  · simp [h]
  · simp only [h, decide_false, Bool.and_false]
    rw [BitVec.getLsbD_of_ge y i (by omega)]; simp

theorem swm8 (y : BitVec 8) : BitVec.setWidth 128 y &&& 255#128 = BitVec.setWidth 128 y :=
  swm_gen y 8 (by decide) (by decide)
theorem swm16 (y : BitVec 16) : BitVec.setWidth 128 y &&& 65535#128 = BitVec.setWidth 128 y :=
  swm_gen y 16 (by decide) (by decide)
theorem swm32 (y : BitVec 32) : BitVec.setWidth 128 y &&& 4294967295#128 = BitVec.setWidth 128 y :=
  swm_gen y 32 (by decide) (by decide)
theorem swm64 (y : BitVec 64) :
    BitVec.setWidth 128 y &&& 18446744073709551615#128 = BitVec.setWidth 128 y :=
  swm_gen y 64 (by decide) (by decide)

theorem ex_lo {n m : Nat} (hi : BitVec n) (lo : BitVec m) (k w : Nat) (h : k + w ≤ m) :
    (hi ++ lo).extractLsb' k w = lo.extractLsb' k w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
  simp [show k + i < m by omega]

theorem ex_hi {n m : Nat} (hi : BitVec n) (lo : BitVec m) (k w : Nat) (h : m ≤ k) :
    (hi ++ lo).extractLsb' k w = hi.extractLsb' (k - m) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
  simp [show ¬ (k + i < m) by omega, show k + i - m = k - m + i by omega]

theorem ex_self {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]

theorem ex_zero (n k w : Nat) : (0#n).extractLsb' k w = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

theorem ex_sw {m : Nat} (y : BitVec m) (n k w : Nat) (h : k + w ≤ m) (hn : m ≤ n) :
    (BitVec.setWidth n y).extractLsb' k w = y.extractLsb' k w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  simp [show k + i < n by omega]

theorem ex_ex {m : Nat} (x : BitVec m) (k w j v : Nat) (h : j + v ≤ w) :
    (x.extractLsb' k w).extractLsb' j v = x.extractLsb' (k + j) v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  simp [show j + i < w by omega, Nat.add_assoc]

theorem sw_sw {m : Nat} (y : BitVec m) (n p : Nat) (h1 : m ≤ n) (h2 : n ≤ p) :
    BitVec.setWidth p (BitVec.setWidth n y) = BitVec.setWidth p y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth]
  by_cases h : i < m
  · simp [h, show i < n by omega]
  · rw [BitVec.getLsbD_of_ge y i (by omega)]; simp

/-- Four 32-bit lanes in order. -/
theorem asm4 (a b c d : BitVec 32) :
    BitVec.setWidth 128 d ||| BitVec.setWidth 128 c <<< 32 ||| BitVec.setWidth 128 b <<< 64 |||
      BitVec.setWidth 128 a <<< 96 = a ++ b ++ c ++ d := by bv_slice

/-- Four 32-bit lanes in `uzp1`'s order (0, 2, 1, 3). -/
theorem asmU (a b c d : BitVec 32) :
    BitVec.setWidth 128 d ||| BitVec.setWidth 128 b <<< 64 ||| BitVec.setWidth 128 c <<< 32 |||
      BitVec.setWidth 128 a <<< 96 = a ++ b ++ c ++ d := by bv_slice

/-- Two 32-bit lanes. -/
theorem asm2 (c d : BitVec 32) :
    BitVec.setWidth 128 d ||| BitVec.setWidth 128 c <<< 32 = 0#64 ++ c ++ d := by bv_slice

theorem ex_lo128 (hi lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h

theorem ex_hi128 (hi lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h

theorem ex_lo128' (hi : BitVec 96) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h

theorem ex_hi128' (hi : BitVec 96) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h

theorem sw_sw2 {m : Nat} (y : BitVec m) (n p : Nat) (h : p ≤ n) :
    BitVec.setWidth p (BitVec.setWidth n y) = BitVec.setWidth p y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth]
  have : i < n := by omega
  simp [this]

theorem mask64_8 (y : BitVec 64) : y &&& 255#64 = BitVec.setWidth 64 (y.extractLsb' 0 8) := by
  bv_slice

theorem ex_shr (t : BitVec 64) (j w k : Nat) (h : j + k + w ≤ 64) :
    (t >>> k).extractLsb' j w = t.extractLsb' (j + k) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have : j + i < 64 := by omega
  simp [this, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-! Width-specialized extractLsb' of ++ lemmas: the model types SIMD values at a literal width,
which the generic ex_lo/ex_hi (width n + m) do not match. -/
theorem exl_8_8 (hi : BitVec 8) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 16 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_8_8 (hi : BitVec 8) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 16 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_16_8 (hi : BitVec 16) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 24 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_16_8 (hi : BitVec 16) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 24 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_24_8 (hi : BitVec 24) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 32 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_24_8 (hi : BitVec 24) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 32 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_32_8 (hi : BitVec 32) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_32_8 (hi : BitVec 32) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_40_8 (hi : BitVec 40) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_40_8 (hi : BitVec 40) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_48_8 (hi : BitVec 48) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_48_8 (hi : BitVec 48) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_56_8 (hi : BitVec 56) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_56_8 (hi : BitVec 56) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_64_8 (hi : BitVec 64) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_64_8 (hi : BitVec 64) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_72_8 (hi : BitVec 72) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_72_8 (hi : BitVec 72) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_80_8 (hi : BitVec 80) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_80_8 (hi : BitVec 80) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_88_8 (hi : BitVec 88) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_88_8 (hi : BitVec 88) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_96_8 (hi : BitVec 96) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_96_8 (hi : BitVec 96) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_104_8 (hi : BitVec 104) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_104_8 (hi : BitVec 104) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_112_8 (hi : BitVec 112) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_112_8 (hi : BitVec 112) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_120_8 (hi : BitVec 120) (lo : BitVec 8) (k w : Nat) (h : k + w ≤ 8) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_120_8 (hi : BitVec 120) (lo : BitVec 8) (k w : Nat) (h : 8 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 8) w := ex_hi hi lo k w h
theorem exl_8_16 (hi : BitVec 8) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 24 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_8_16 (hi : BitVec 8) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 24 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_16_16 (hi : BitVec 16) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 32 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_16_16 (hi : BitVec 16) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 32 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_24_16 (hi : BitVec 24) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_24_16 (hi : BitVec 24) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_32_16 (hi : BitVec 32) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_32_16 (hi : BitVec 32) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_40_16 (hi : BitVec 40) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_40_16 (hi : BitVec 40) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_48_16 (hi : BitVec 48) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_48_16 (hi : BitVec 48) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_56_16 (hi : BitVec 56) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_56_16 (hi : BitVec 56) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_64_16 (hi : BitVec 64) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_64_16 (hi : BitVec 64) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_72_16 (hi : BitVec 72) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_72_16 (hi : BitVec 72) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_80_16 (hi : BitVec 80) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_80_16 (hi : BitVec 80) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_88_16 (hi : BitVec 88) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_88_16 (hi : BitVec 88) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_96_16 (hi : BitVec 96) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_96_16 (hi : BitVec 96) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_104_16 (hi : BitVec 104) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_104_16 (hi : BitVec 104) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_112_16 (hi : BitVec 112) (lo : BitVec 16) (k w : Nat) (h : k + w ≤ 16) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_112_16 (hi : BitVec 112) (lo : BitVec 16) (k w : Nat) (h : 16 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 16) w := ex_hi hi lo k w h
theorem exl_8_32 (hi : BitVec 8) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_8_32 (hi : BitVec 8) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 40 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_16_32 (hi : BitVec 16) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_16_32 (hi : BitVec 16) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 48 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_24_32 (hi : BitVec 24) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_24_32 (hi : BitVec 24) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 56 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_32_32 (hi : BitVec 32) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_32_32 (hi : BitVec 32) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 64 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_40_32 (hi : BitVec 40) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_40_32 (hi : BitVec 40) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_48_32 (hi : BitVec 48) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_48_32 (hi : BitVec 48) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_56_32 (hi : BitVec 56) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_56_32 (hi : BitVec 56) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_64_32 (hi : BitVec 64) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_64_32 (hi : BitVec 64) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_72_32 (hi : BitVec 72) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_72_32 (hi : BitVec 72) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_80_32 (hi : BitVec 80) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_80_32 (hi : BitVec 80) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_88_32 (hi : BitVec 88) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_88_32 (hi : BitVec 88) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_96_32 (hi : BitVec 96) (lo : BitVec 32) (k w : Nat) (h : k + w ≤ 32) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_96_32 (hi : BitVec 96) (lo : BitVec 32) (k w : Nat) (h : 32 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 32) w := ex_hi hi lo k w h
theorem exl_8_64 (hi : BitVec 8) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_8_64 (hi : BitVec 8) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 72 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_16_64 (hi : BitVec 16) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_16_64 (hi : BitVec 16) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 80 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_24_64 (hi : BitVec 24) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_24_64 (hi : BitVec 24) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 88 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_32_64 (hi : BitVec 32) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_32_64 (hi : BitVec 32) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 96 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_40_64 (hi : BitVec 40) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_40_64 (hi : BitVec 40) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 104 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_48_64 (hi : BitVec 48) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_48_64 (hi : BitVec 48) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 112 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_56_64 (hi : BitVec 56) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_56_64 (hi : BitVec 56) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 120 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h
theorem exl_64_64 (hi : BitVec 64) (lo : BitVec 64) (k w : Nat) (h : k + w ≤ 64) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = lo.extractLsb' k w := ex_lo hi lo k w h
theorem exh_64_64 (hi : BitVec 64) (lo : BitVec 64) (k w : Nat) (h : 64 ≤ k) :
    @BitVec.extractLsb' 128 k w (hi ++ lo) = hi.extractLsb' (k - 64) w := ex_hi hi lo k w h

theorem asmH (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) :
    BitVec.setWidth 128 h0 ||| BitVec.setWidth 128 h1 <<< 64 ||| BitVec.setWidth 128 h2 <<< 16 |||
      BitVec.setWidth 128 h3 <<< 80 ||| BitVec.setWidth 128 h4 <<< 32 |||
      BitVec.setWidth 128 h5 <<< 96 ||| BitVec.setWidth 128 h6 <<< 48 |||
      BitVec.setWidth 128 h7 <<< 112 = (h7 ++ h5 ++ h3 ++ h1) ++ (h6 ++ h4 ++ h2 ++ h0) := by bv_slice

theorem asm8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.setWidth 64 b0 ||| BitVec.setWidth 64 b1 <<< 8 ||| BitVec.setWidth 64 b2 <<< 16 |||
      BitVec.setWidth 64 b3 <<< 24 ||| BitVec.setWidth 64 b4 <<< 32 |||
      BitVec.setWidth 64 b5 <<< 40 ||| BitVec.setWidth 64 b6 <<< 48 |||
      BitVec.setWidth 64 b7 <<< 56 = b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by bv_slice

theorem rvbe (w : BitVec 32) : BitVec.setWidth 32 (Arm64.rev32_64 (BitVec.setWidth 64 w)) = Harness.Adrs.be32 w := by
  simp only [Arm64.rev32_64, Harness.Adrs.be32]; bv_slice

theorem bytes8 (t : BitVec 64) :
    t.extractLsb' 56 8 ++ t.extractLsb' 48 8 ++ t.extractLsb' 40 8 ++ t.extractLsb' 32 8 ++
      t.extractLsb' 24 8 ++ t.extractLsb' 16 8 ++ t.extractLsb' 8 8 ++ t.extractLsb' 0 8 = t := by
  bv_slice

theorem sw128_64 (t : BitVec 64) : BitVec.setWidth 128 t = 0#64 ++ t := by bv_slice

theorem insL1 (b c d : BitVec 32) :
    (0#64 ++ c ++ d) ||| BitVec.setWidth 128 b <<< 64 = 0#32 ++ b ++ c ++ d := by bv_slice

theorem insL2 (a b c d : BitVec 32) :
    (0#32 ++ b ++ c ++ d) ||| BitVec.setWidth 128 a <<< 96 = a ++ b ++ c ++ d := by bv_slice

theorem insL3 (c d z : BitVec 32) :
    (0#64 ++ c ++ d) &&& 340282366920938463444927863362353627135#128 ||| BitVec.setWidth 128 z <<< 32 =
      0#64 ++ z ++ d := by bv_slice

theorem lo32or (a b : BitVec 32) :
    (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32).extractLsb' 0 32 = a := by bv_slice

theorem ex128lo64 (h : BitVec 64) (c d : BitVec 32) :
    @BitVec.extractLsb' 128 0 64 (h ++ c ++ d) = c ++ d := by bv_slice

theorem insL6 (h : BitVec 64) (c d : BitVec 32) (e : BitVec 64) :
    (h ++ c ++ d) &&& 18446744073709551615#128 ||| (0#64 ++ e) <<< 64 = e ++ c ++ d := by
  bv_slice

/-- The lane normal form. -/
macro "lanes" : tactic => `(tactic| simp (config := { decide := true }) only [BitVec.shiftLeft_zero, BitVec.zero_or, lane8, lane16,
  lane32, lane64, swm8, swm16, swm32, swm64, ex_self, ex_zero, ex_ex, sw_sw, asm4, asmU, asm2,
  ex_lo, ex_hi, ex_sw, ex_lo128, ex_hi128, ex_lo128', ex_hi128', sw_sw2, mask64_8, ex_shr, rvbe, bytes8, sw128_64, insL1, insL2, insL3, lo32or, ex128lo64, insL6,
  exl_8_8, exh_8_8, exl_16_8, exh_16_8, exl_24_8, exh_24_8, exl_32_8, exh_32_8, exl_40_8, exh_40_8, exl_48_8, exh_48_8, exl_56_8, exh_56_8, exl_64_8, exh_64_8, exl_72_8, exh_72_8, exl_80_8, exh_80_8, exl_88_8, exh_88_8, exl_96_8, exh_96_8, exl_104_8, exh_104_8, exl_112_8, exh_112_8, exl_120_8, exh_120_8, exl_8_16, exh_8_16, exl_16_16, exh_16_16, exl_24_16, exh_24_16, exl_32_16, exh_32_16, exl_40_16, exh_40_16, exl_48_16, exh_48_16, exl_56_16, exh_56_16, exl_64_16, exh_64_16, exl_72_16, exh_72_16, exl_80_16, exh_80_16, exl_88_16, exh_88_16, exl_96_16, exh_96_16, exl_104_16, exh_104_16, exl_112_16, exh_112_16, exl_8_32, exh_8_32, exl_16_32, exh_16_32, exl_24_32, exh_24_32, exl_32_32, exh_32_32, exl_40_32, exh_40_32, exl_48_32, exh_48_32, exl_56_32, exh_56_32, exl_64_32, exh_64_32, exl_72_32, exh_72_32, exl_80_32, exh_80_32, exl_88_32, exh_88_32, exl_96_32, exh_96_32, exl_8_64, exh_8_64, exl_16_64, exh_16_64, exl_24_64, exh_24_64, exl_32_64, exh_32_64, exl_40_64, exh_40_64, exl_48_64, exh_48_64, exl_56_64, exh_56_64, exl_64_64, exh_64_64, asmH, asm8,
  Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub])

end Harness.Sha2.ThashVals16.Vec
