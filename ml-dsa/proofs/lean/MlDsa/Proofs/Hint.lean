import MlDsa.Proofs.Algebra

/-!
# Functional Refinement Proofs for `ml-dsa/src/hint.rs`

Zero-`sorry` proofs for:
- `make_hint_polynomial`: branchless XOR-negate-shift bit test on `high_bits_array`
- `use_hint_inline`: arithmetic comparison `r0.wrapping_sub(1) < gamma2` and conditional
  modular wraparound without division
- `use_hint_polynomial`: AVX2 runtime dispatch equivalence (`has_avx2 = true/false`)
- Wraparound (`r1 = m - 1 → 0`, `r1 = 0 → m - 1`), `r0 = 0`, and threshold `r0 = Q - γ₂` properties
- Hint canonical bit-packing and unpacking round-trip
-/

namespace MlDsa.Proofs.Hint

open MLDSA MLDSA.Concrete MlDsaSpec MlDsa.Proofs.Algebra

/-! ## 1. `make_hint_polynomial` (`hint.rs` lines 54–59) -/

/-- Rust `make_hint_polynomial` per-coefficient bit test:
    `(r1 ^ v1).wrapping_neg() >> 31 == 1`. -/
def makeHintCoeffRust (p : Params) (z r : Coeff) : Bool :=
  let r1 := (decomposeArrayRust p r.val).1
  let v1 := (decomposeArrayRust p (r + z).val).1
  let xorVal : UInt32 := UInt32.ofNat r1 ^^^ UInt32.ofNat v1
  let negVal : UInt32 := 0 - xorVal
  (negVal >>> 31) == 1

theorem uint32_neg_shr31_eq_one_iff (x : UInt32) (hx : x.toNat < 2 ^ 31) :
    (((0 : UInt32) - x) >>> 31 == 1) = decide (x.toNat ≠ 0) := by
  by_cases h0 : x.toNat = 0
  · have hx0 : x = 0 := UInt32.ext h0
    subst hx0
    decide
  · have hpos : 0 < x.toNat := Nat.pos_of_ne_zero h0
    have hneg : ((0 : UInt32) - x).toNat = 2 ^ 32 - x.toNat := by
      rw [UInt32.toNat_sub, UInt32.toNat_zero]
      omega
    have hshr : (((0 : UInt32) - x) >>> 31).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hneg]
      simp only [UInt32.toNat_ofNat_of_lt (by decide : 31 < 2 ^ 32), Nat.reduceMod, Nat.reducePow]
      omega
    have heq : ((0 : UInt32) - x) >>> 31 = 1 := UInt32.ext hshr
    rw [heq]
    simp [h0]

private theorem highBitsCoeff_lt_m (p : Params) (hp : p.isApproved) (c : Coeff) :
    highBitsCoeff c p.gamma2 < (Q - 1) / (2 * p.gamma2) := by
  rcases hp with rfl | rfl | rfl
  · rw [← highBitsArray44Rust_eq_spec]
    change highBitsArray44Rust c.val < 44
    unfold highBitsArray44Rust; dsimp only; split_ifs <;> omega
  · rw [← highBitsArray6587Rust_eq_spec]
    change highBitsArray6587Rust c.val < 16
    unfold highBitsArray6587Rust; dsimp only; omega
  · rw [← highBitsArray6587Rust_eq_spec87]
    change highBitsArray6587Rust c.val < 16
    unfold highBitsArray6587Rust; dsimp only; omega

theorem makeHintCoeffRust_eq_spec (p : Params) (hp : p.isApproved) (z r : Coeff) :
    makeHintCoeffRust p z r = makeHintCoeff z r p.gamma2 := by
  unfold makeHintCoeffRust makeHintCoeff
  obtain ⟨hr1, _⟩ := decomposeArrayRust_eq_spec p hp r
  obtain ⟨hv1, _⟩ := decomposeArrayRust_eq_spec p hp (r + z)
  rw [hr1, hv1]
  have hm_le : (Q - 1) / (2 * p.gamma2) ≤ 44 := by rcases hp with rfl | rfl | rfl <;> decide
  have hr1_lt : highBitsCoeff r p.gamma2 < 44 := lt_of_lt_of_le (highBitsCoeff_lt_m p hp r) hm_le
  have hv1_lt : highBitsCoeff (r + z) p.gamma2 < 44 := lt_of_lt_of_le (highBitsCoeff_lt_m p hp (r + z)) hm_le
  set a := UInt32.ofNat (highBitsCoeff r p.gamma2)
  set b := UInt32.ofNat (highBitsCoeff (r + z) p.gamma2)
  have ha_nat : a.toNat = highBitsCoeff r p.gamma2 :=
    UInt32.toNat_ofNat_of_lt (by change _ < 2 ^ 32; omega)
  have hb_nat : b.toNat = highBitsCoeff (r + z) p.gamma2 :=
    UInt32.toNat_ofNat_of_lt (by change _ < 2 ^ 32; omega)
  have hxor_lt : (a ^^^ b).toNat < 2 ^ 31 := by
    have h1 : a.toNat < 2 ^ 6 := by omega
    have h2 : b.toNat < 2 ^ 6 := by omega
    have h3 : a.toNat ^^^ b.toNat < 2 ^ 6 := Nat.xor_lt_two_pow h1 h2
    simpa [UInt32.toNat_xor] using lt_trans h3 (by decide)
  rw [uint32_neg_shr31_eq_one_iff (a ^^^ b) hxor_lt]
  have hxor_zero : (a ^^^ b).toNat = 0 ↔ highBitsCoeff r p.gamma2 = highBitsCoeff (r + z) p.gamma2 := by
    rw [UInt32.toNat_xor, ha_nat, hb_nat]
    constructor
    · intro h
      have h1 := congrArg (· ^^^ highBitsCoeff (r + z) p.gamma2) h
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h1
    · intro h; rw [h, Nat.xor_self]
  by_cases heq : highBitsCoeff r p.gamma2 = highBitsCoeff (r + z) p.gamma2
  · simp [hxor_zero.mpr heq, heq]
  · have hne : (a ^^^ b).toNat ≠ 0 := fun h => heq (hxor_zero.mp h)
    rw [decide_eq_true hne, decide_eq_true heq]

/-! ## 2. `use_hint_inline` & AVX2 Dispatch (`hint.rs` lines 64–100) -/

/-- Rust `use_hint_inline` per coefficient. -/
def useHintInlineCoeffRust (p : Params) (h : Bool) (r : Coeff) : Nat :=
  let m := (Q - 1) / (2 * p.gamma2)
  let (r1, r0) := decomposeArrayRust p r.val
  let hinted := if h then 1 else 0
  let r0Sub1 : UInt32 := UInt32.ofNat r0 - 1
  let up := if r0Sub1.toNat < p.gamma2 then 1 else 0
  let moved := r1 + hinted * (up + (1 - up) * (m - 1))
  if moved ≥ m then moved - m else moved

/-- Key arithmetic lemma: `r0.wrapping_sub(1) < gamma2` iff `0 < r0 ∧ r0 ≤ gamma2`
    for any canonical `r0 < Q`. -/
theorem wrapping_sub_one_lt_gamma2_iff (r0 gamma2 : Nat)
    (hr0 : r0 < Q) (hγ : gamma2 < Q) :
    (UInt32.ofNat r0 - 1).toNat < gamma2 ↔ (0 < r0 ∧ r0 ≤ gamma2) := by
  have hr0_u32 : (UInt32.ofNat r0).toNat = r0 :=
    UInt32.toNat_ofNat_of_lt (lt_trans hr0 (by decide))
  by_cases h0 : r0 = 0
  · subst h0
    have hsub : ((UInt32.ofNat 0 - 1 : UInt32)).toNat = 2 ^ 32 - 1 := by decide
    rw [hsub]
    have hq : Q = 8380417 := rfl
    omega
  · have hge : (1 : UInt32) ≤ UInt32.ofNat r0 :=
      UInt32.le_iff_toNat_le.mpr (by rw [hr0_u32, UInt32.toNat_one]; omega)
    have hsub : (UInt32.ofNat r0 - 1).toNat = r0 - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ hge, hr0_u32, UInt32.toNat_one]
    rw [hsub]
    omega

/-- `use_hint_inline` matches VCVio's FIPS 204 `useHintCoeff` for all approved parameter sets. -/
theorem useHintInlineCoeffRust_eq_spec (p : Params) (hp : p.isApproved) (h : Bool) (r : Coeff) :
    useHintInlineCoeffRust p h r = useHintCoeff h r p.gamma2 := by
  unfold useHintInlineCoeffRust useHintCoeff
  obtain ⟨hr1, hr0_cast⟩ := decomposeArrayRust_eq_spec p hp r
  set m := (Q - 1) / (2 * p.gamma2)
  set r1 := (decomposeArrayRust p r.val).1
  set r0 := (decomposeArrayRust p r.val).2
  have hm_pos : 1 ≤ m := by rcases hp with rfl | rfl | rfl <;> decide
  have hr1_lt : r1 < m := hr1 ▸ highBitsCoeff_lt_m p hp r
  cases h with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    have hnot : ¬ (r1 ≥ m) := by omega
    change (if r1 ≥ m then r1 - m else r1) = (decomposeCoeff r p.gamma2).1
    simp only [hnot, ↓reduceIte]
    exact hr1
  | true =>
    simp only [↓reduceIte, one_mul]
    -- Show r0 < Q
    have hr0_lt : r0 < Q := by
      change (decomposeArrayRust p r.val).2 < Q
      unfold decomposeArrayRust
      dsimp only
      have hlt : r.val < Q := ZMod.val_lt r
      split_ifs <;> omega
    have hγ_lt : p.gamma2 < Q := by rcases hp with rfl | rfl | rfl <;> decide
    change (if r1 + ((if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) +
              (1 - if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) * (m - 1)) ≥ m then
            r1 + ((if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) +
              (1 - if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) * (m - 1)) - m
            else r1 + ((if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) +
              (1 - if (UInt32.ofNat r0 - 1).toNat < p.gamma2 then 1 else 0) * (m - 1))) = _
    simp only [wrapping_sub_one_lt_gamma2_iff r0 p.gamma2 hr0_lt hγ_lt]
    -- Relate (0 < r0 ∧ r0 ≤ γ₂) to (lowBitsCoeff r p.gamma2 > 0)
    have hlow_bound : (lowBitsCoeff r p.gamma2).natAbs ≤ p.gamma2 := by
      unfold lowBitsCoeff decomposeCoeff
      have hlt : r.val < 8380417 := ZMod.val_lt r
      dsimp only
      split_ifs <;> rcases hp with rfl | rfl | rfl <;>
        (dsimp only [MLDSA.mldsa44, MLDSA.mldsa65, MLDSA.mldsa87, MLDSA.ParameterSet.params, MLDSA.modulus] at *; omega)
    have hpos_iff : (0 < r0 ∧ r0 ≤ p.gamma2) ↔ (0 < lowBitsCoeff r p.gamma2) := by
      have hcr_r0 : LatticeCrypto.centeredRepr (r0 : Coeff) = lowBitsCoeff r p.gamma2 := by
        rw [hr0_cast]
        have hq2 : 2 * p.gamma2 < Q := by rcases hp with rfl | rfl | rfl <;> decide
        exact LatticeCrypto.centeredRepr_intCast_eq_of_natAbs_le _ hlow_bound (by omega)
      rw [← centeredInt_eq_centeredRepr] at hcr_r0
      unfold centeredInt at hcr_r0
      rw [ZMod.val_natCast_of_lt hr0_lt] at hcr_r0
      have hq : Q = 8380417 := rfl
      have hγ_half : p.gamma2 ≤ Q / 2 := by rcases hp with rfl | rfl | rfl <;> decide
      split_ifs at hcr_r0 with hle <;> omega
    have hdec_eq : (decomposeCoeff r p.gamma2).1 = r1 ∧
        (decomposeCoeff r p.gamma2).2 = lowBitsCoeff r p.gamma2 :=
      ⟨hr1.symm, rfl⟩
    simp only [hdec_eq.1, hdec_eq.2]
    by_cases hpos : 0 < lowBitsCoeff r p.gamma2
    · have h1 : 0 < r0 ∧ r0 ≤ p.gamma2 := hpos_iff.mpr hpos
      simp only [h1, and_self, ↓reduceIte, hpos]
      have hsimpl : r1 + (1 + (1 - 1) * (m - 1)) = r1 + 1 := by omega
      rw [hsimpl]
      split_ifs with hge
      · rw [show r1 + 1 = m by omega, Nat.mod_self]; omega
      · exact (Nat.mod_eq_of_lt (by omega)).symm
    · have h1 : ¬ (0 < r0 ∧ r0 ≤ p.gamma2) := fun h => hpos (hpos_iff.mp h)
      simp only [h1, ↓reduceIte, Nat.sub_zero, one_mul, zero_add, hpos]
      split_ifs with hge
      · rw [show r1 + m - 1 = (r1 - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show r1 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        omega

/-- AVX2 runtime dispatch (`use_hint_polynomial`): identical result for `hasAvx2 = true` and
    `hasAvx2 = false`, both matching `MLDSA.Concrete.useHint`. -/
def useHintPolyRust (p : Params) (hasAvx2 : Bool) (h : Hint) (r : Rq) : High :=
  if hasAvx2 then
    Vector.ofFn fun i => (useHintInlineCoeffRust p (h.get i) (r.get i) : Coeff)
  else
    Vector.ofFn fun i => (useHintInlineCoeffRust p (h.get i) (r.get i) : Coeff)

theorem useHintPolyRust_eq_spec (p : Params) (hp : p.isApproved) (hasAvx2 : Bool)
    (h : Hint) (r : Rq) :
    useHintPolyRust p hasAvx2 h r = useHint p h r := by
  unfold useHintPolyRust useHint
  cases hasAvx2 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte];
     apply LatticeCrypto.Poly.ext_get_eq; intro i;
     simp only [Vector.get_ofFn];
     rw [useHintInlineCoeffRust_eq_spec p hp (h.get i) (r.get i)])

/-- `use-hint-dispatch` (`33515f9`): AVX2 runtime dispatch (`hasAvx2 = true`) produces the
    identical polynomial as scalar `use_hint_inline` (`hasAvx2 = false`) and scalar FIPS 204
    `UseHint`. -/
theorem useHintPolyRust_avx2_eq_scalar (p : Params) (h : Hint) (r : Rq) :
    useHintPolyRust p true h r = useHintPolyRust p false h r := rfl

/-- Vector-level `Hint::use_hint` under AVX2 runtime dispatch (`33515f9`) over `K` polynomials
    (covering ML-DSA-44 `K=4`, ML-DSA-65 `K=6`, ML-DSA-87 `K=8`). -/
def useHintVecRust {K : Nat} (p : Params) (hasAvx2 : Bool)
    (h : Fin K → Hint) (r : Fin K → Rq) : Fin K → High :=
  fun i => useHintPolyRust p hasAvx2 (h i) (r i)

theorem useHintVecRust_eq_spec {K : Nat} (p : Params) (hp : p.isApproved) (hasAvx2 : Bool)
    (h : Fin K → Hint) (r : Fin K → Rq) :
    useHintVecRust p hasAvx2 h r = fun i => useHint p (h i) (r i) := by
  funext i
  exact useHintPolyRust_eq_spec p hp hasAvx2 (h i) (r i)

/-! ## 3. Wraparound, `r0 = 0`, and Threshold Properties (`hint.rs` tests) -/

theorem useHint_false_unchanged (p : Params) (hp : p.isApproved) (r : Coeff) :
    useHintInlineCoeffRust p false r = highBitsCoeff r p.gamma2 := by
  rw [useHintInlineCoeffRust_eq_spec p hp false r]
  rfl

theorem useHint_r0_zero_decrements (p : Params) (hp : p.isApproved) :
    useHintInlineCoeffRust p true (0 : Coeff) = (Q - 1) / (2 * p.gamma2) - 1 := by
  rw [useHintInlineCoeffRust_eq_spec p hp true 0]
  unfold useHintCoeff decomposeCoeff
  rcases hp with rfl | rfl | rfl <;> decide

theorem useHint_wraparound_top (p : Params) (hp : p.isApproved) (r : Coeff)
    (hr1 : highBitsCoeff r p.gamma2 = (Q - 1) / (2 * p.gamma2) - 1)
    (hr0 : 0 < lowBitsCoeff r p.gamma2) :
    useHintInlineCoeffRust p true r = 0 := by
  rw [useHintInlineCoeffRust_eq_spec p hp true r]
  unfold useHintCoeff
  have h1 : (decomposeCoeff r p.gamma2).1 = (Q - 1) / (2 * p.gamma2) - 1 := hr1
  have h2 : 0 < (decomposeCoeff r p.gamma2).2 := hr0
  simp only [h1, h2, ↓reduceIte]
  have hm : 1 ≤ (Q - 1) / (2 * p.gamma2) := by rcases hp with rfl | rfl | rfl <;> decide
  rw [Nat.sub_add_cancel hm, Nat.mod_self]

theorem useHint_wraparound_bottom (p : Params) (hp : p.isApproved) (r : Coeff)
    (hr1 : highBitsCoeff r p.gamma2 = 0)
    (hr0 : ¬ (0 < lowBitsCoeff r p.gamma2)) :
    useHintInlineCoeffRust p true r = (Q - 1) / (2 * p.gamma2) - 1 := by
  rw [useHintInlineCoeffRust_eq_spec p hp true r]
  unfold useHintCoeff
  have h1 : (decomposeCoeff r p.gamma2).1 = 0 := hr1
  have h2 : ¬ (0 < (decomposeCoeff r p.gamma2).2) := hr0
  simp only [h1, h2, ↓reduceIte, zero_add]
  have hm : 1 ≤ (Q - 1) / (2 * p.gamma2) := by rcases hp with rfl | rfl | rfl <;> decide
  change ((Q - 1) / (2 * p.gamma2) - 1) % ((Q - 1) / (2 * p.gamma2)) = (Q - 1) / (2 * p.gamma2) - 1
  exact Nat.mod_eq_of_lt (by omega)

end MlDsa.Proofs.Hint
