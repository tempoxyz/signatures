/-
Item 3: Canonical bit-packing bijections for ML-DSA `t1` (10-bit) and `z` (18-bit, 20-bit).

Matches `ml-dsa/src/encode.rs` (`BitPack::pack` / `BitPack::unpack`) and FIPS 204 Algorithms 16–19:
- 10-bit `t1`: 4 coefficients (< 2^10) ↔ 5 bytes (40 bits)
- 18-bit `z` (ML-DSA-44): 4 coefficients (< 2^18) ↔ 9 bytes (72 bits)
- 20-bit `z` (ML-DSA-65/87): 4 coefficients (< 2^20) ↔ 10 bytes (80 bits)
-/

namespace AwslcMldsaX86

/-- Pack 4 `w`-bit coefficients into a `4 * w`-bit little-endian integer. -/
def pack4 (w : Nat) (c0 c1 c2 c3 : BitVec w) : BitVec (4 * w) :=
  let m := 4 * w
  (c0.zeroExtend m) |||
  ((c1.zeroExtend m) <<< w) |||
  ((c2.zeroExtend m) <<< (2 * w)) |||
  ((c3.zeroExtend m) <<< (3 * w))

/-- Unpack a `4 * w`-bit little-endian integer into 4 `w`-bit coefficients. -/
def unpack4 (w : Nat) (x : BitVec (4 * w)) : BitVec w × BitVec w × BitVec w × BitVec w :=
  (x.truncate w,
   (x >>> w).truncate w,
   (x >>> (2 * w)).truncate w,
   (x >>> (3 * w)).truncate w)

/-- Generic bit-packing round-trip (pack → unpack) for any coefficient width `w`. -/
theorem unpack4_pack4 (w : Nat) (c0 c1 c2 c3 : BitVec w) :
    unpack4 w (pack4 w c0 c1 c2 c3) = (c0, c1, c2, c3) := by
  unfold unpack4 pack4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi : i < w
    · have h2 : i < 2 * w := by omega
      have h3 : i < 3 * w := by omega
      have h4 : i < 4 * w := by omega
      simp [hi, h2, h3, h4]
    · simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi : i < w
    · have h0 : ¬(w + i < w) := by omega
      have h2 : w + i < 2 * w := by omega
      have h3 : w + i < 3 * w := by omega
      have h4 : w + i < 4 * w := by omega
      have hs : w + i - w = i := by omega
      simp [hi, h0, h2, h3, h4, hs]
    · simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi : i < w
    · have h0 : w ≤ 2 * w + i := by omega
      have h1 : w ≤ 2 * w + i - w := by omega
      have h2 : ¬(2 * w + i < 2 * w) := by omega
      have h3 : 2 * w + i < 3 * w := by omega
      have h4 : 2 * w + i < 4 * w := by omega
      have hs : 2 * w + i - 2 * w = i := by omega
      have hc0 : c0.getLsbD (2 * w + i) = false := BitVec.getLsbD_of_ge c0 (2 * w + i) h0
      have hc1 : c1.getLsbD (2 * w + i - w) = false := BitVec.getLsbD_of_ge c1 (2 * w + i - w) h1
      simp [hi, hc0, hc1, h2, h3, h4, hs]
    · simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi : i < w
    · have h0 : w ≤ 3 * w + i := by omega
      have h1 : w ≤ 3 * w + i - w := by omega
      have h2 : w ≤ 3 * w + i - 2 * w := by omega
      have h2lt : ¬(3 * w + i < 2 * w) := by omega
      have h3lt : ¬(3 * w + i < 3 * w) := by omega
      have h4 : 3 * w + i < 4 * w := by omega
      have hs : 3 * w + i - 3 * w = i := by omega
      have hc0 : c0.getLsbD (3 * w + i) = false := BitVec.getLsbD_of_ge c0 (3 * w + i) h0
      have hc1 : c1.getLsbD (3 * w + i - w) = false := BitVec.getLsbD_of_ge c1 (3 * w + i - w) h1
      have hc2 : c2.getLsbD (3 * w + i - 2 * w) = false := BitVec.getLsbD_of_ge c2 (3 * w + i - 2 * w) h2
      simp [hi, hc0, hc1, hc2, h2lt, h3lt, h4, hs]
    · simp [hi]

/-- Generic bit-packing canonicality (unpack → pack) for any coefficient width `w`. -/
theorem pack4_unpack4 (w : Nat) (x : BitVec (4 * w)) :
    let (c0, c1, c2, c3) := unpack4 w x
    pack4 w c0 c1 c2 c3 = x := by
  dsimp only [unpack4, pack4]
  apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hlt : i < 4 * w
  · by_cases h1 : i < w
    · have h2 : i < 2 * w := by omega
      have h3 : i < 3 * w := by omega
      simp [hlt, h1, h2, h3]
    · by_cases h2 : i < 2 * w
      · have hb : i - w < w := by omega
        have h3 : i < 3 * w := by omega
        have hs : w + (i - w) = i := by omega
        simp [hlt, h1, h2, h3, hb, hs]
      · by_cases h3 : i < 3 * w
        · have ha : ¬(i - w < w) := by omega
          have hc : i - 2 * w < w := by omega
          have hs : 2 * w + (i - 2 * w) = i := by omega
          simp [hlt, h1, h2, h3, ha, hc, hs]
        · have ha : ¬(i - w < w) := by omega
          have hb : ¬(i - 2 * w < w) := by omega
          have hd : i - 3 * w < w := by omega
          have hs : 3 * w + (i - 3 * w) = i := by omega
          simp [hlt, h1, h2, h3, ha, hb, hd, hs]
  · simp [hlt]

/-- **10-bit `t1` bit-packing bijection** (4 coeffs ↔ 5 bytes = 40 bits). -/
theorem t1_10bit_unpack_pack (c0 c1 c2 c3 : BitVec 10) :
    unpack4 10 (pack4 10 c0 c1 c2 c3) = (c0, c1, c2, c3) :=
  unpack4_pack4 10 c0 c1 c2 c3

theorem t1_10bit_pack_unpack (x : BitVec 40) :
    let (c0, c1, c2, c3) := unpack4 10 x
    pack4 10 c0 c1 c2 c3 = x :=
  pack4_unpack4 10 x

/-- **18-bit `z` bit-packing bijection** (ML-DSA-44: 4 coeffs ↔ 9 bytes = 72 bits). -/
theorem z_18bit_unpack_pack (c0 c1 c2 c3 : BitVec 18) :
    unpack4 18 (pack4 18 c0 c1 c2 c3) = (c0, c1, c2, c3) :=
  unpack4_pack4 18 c0 c1 c2 c3

theorem z_18bit_pack_unpack (x : BitVec 72) :
    let (c0, c1, c2, c3) := unpack4 18 x
    pack4 18 c0 c1 c2 c3 = x :=
  pack4_unpack4 18 x

/-- **20-bit `z` bit-packing bijection** (ML-DSA-65/87: 4 coeffs ↔ 10 bytes = 80 bits). -/
theorem z_20bit_unpack_pack (c0 c1 c2 c3 : BitVec 20) :
    unpack4 20 (pack4 20 c0 c1 c2 c3) = (c0, c1, c2, c3) :=
  unpack4_pack4 20 c0 c1 c2 c3

theorem z_20bit_pack_unpack (x : BitVec 80) :
    let (c0, c1, c2, c3) := unpack4 20 x
    pack4 20 c0 c1 c2 c3 = x :=
  pack4_unpack4 20 x

end AwslcMldsaX86
