import Spec.Params
import Spec.Arithmetic
import Spec.Rounding

/-!
# Functional Refinement Proofs for `ml-dsa/src/algebra.rs`

Zero-`sorry` proofs for:
- `div_rem`: power-of-two fast path and reciprocal-multiply constant-time division (`SHIFT = 23`)
- `mod_plus_minus`: centered modular reduction in `Z_q`
- `high_bits_array_inline` and `decompose_array_inline`: 32-bit multiply-shift rounding with
  wraparound for both `TWO_GAMMA2_44 = 190464` and `TWO_GAMMA2_65_87 = 523776`
- `Elem::decompose`, `Elem::power2round`, and unreduced `t1_shift` (`x << 13`)
- `infinity_norm` and `infinity_norm_array` (256-element tree max reduction)
-/

namespace MlDsa.Proofs.Algebra

open MLDSA MLDSA.Concrete MlDsaSpec

/-! ## 1. Constant-time `div_rem` (`algebra.rs` lines 71–94) -/

/-- `SHIFT = BaseField::Q.ilog2() + 1 = 23`. -/
def DIV_SHIFT : Nat := 23

/-- Reciprocal-multiply division from `ml-dsa/src/algebra.rs` `div_rem`. -/
def divRemRust (m x : Nat) : Nat × Nat :=
  let recip := (2 ^ DIV_SHIFT) / m
  let quotient := (x * recip) / (2 ^ DIV_SHIFT)
  let remainder := x - quotient * m
  if remainder < m then (quotient, remainder)
  else (quotient + 1, remainder - m)

/-- Exactness of `divRemRust` for EVERY nonzero public modulus `m` and canonical `x < 2^23`
    (covering all `x < Q = 8380417` and all ML-DSA moduli `2^13`, `190464`, `523776`, `Q`). -/
private theorem divRemGen_eq (S m x : Nat) (hS : 0 < S) (hm : 0 < m) (hx : x < S) :
    (let recip := S / m
     let quotient := (x * recip) / S
     let remainder := x - quotient * m
     if remainder < m then (quotient, remainder)
     else (quotient + 1, remainder - m)) = (x / m, x % m) := by
  dsimp only
  set recip : Nat := S / m
  set q : Nat := (x * recip) / S
  have hrec_le : recip * m ≤ S := Nat.div_mul_le_self S m
  have hrec_gt : S < (recip + 1) * m := by
    have hdm : m * recip + S % m = S := Nat.div_add_mod S m
    have hmod : S % m < m := Nat.mod_lt S hm
    nlinarith
  have hqm_le : q * m ≤ x := by
    have h1 : q * S ≤ x * recip := Nat.div_mul_le_self (x * recip) S
    have h2 : q * m * S ≤ x * S := by
      calc q * m * S = (q * S) * m := by ring
        _ ≤ (x * recip) * m := Nat.mul_le_mul_right m h1
        _ = x * (recip * m) := by ring
        _ ≤ x * S := Nat.mul_le_mul_left x hrec_le
    exact Nat.le_of_mul_le_mul_right h2 hS
  have hrem_lt : x - q * m < 2 * m := by
    have h1 : x * recip < (q + 1) * S := by
      have hdm : S * q + (x * recip) % S = x * recip := Nat.div_add_mod (x * recip) S
      have hmod : (x * recip) % S < S := Nat.mod_lt (x * recip) hS
      nlinarith
    have hxm : x * m < S * m := Nat.mul_lt_mul_of_pos_right hx hm
    have h3 : x * S ≤ x * (recip * m) + x * m := by nlinarith
    have h4 : x * (recip * m) < (q + 1) * m * S := by
      calc x * (recip * m) = (x * recip) * m := by ring
        _ < ((q + 1) * S) * m := Nat.mul_lt_mul_of_pos_right h1 hm
        _ = (q + 1) * m * S := by ring
    have h2 : x * S < (q + 2) * m * S := by nlinarith
    have h5 : x < (q + 2) * m := Nat.lt_of_mul_lt_mul_right h2
    have h6 : (q + 2) * m = q * m + 2 * m := by ring
    omega
  clear_value recip q
  split_ifs with hlt
  · have hdiv : x / m = q := by
      have hx_eq : x = m * q + (x - q * m) := by
        rw [Nat.mul_comm]; exact (Nat.add_sub_of_le hqm_le).symm
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : x % m = x - q * m := by
      have hx_eq : x = m * q + (x - q * m) := by
        rw [Nat.mul_comm]; exact (Nat.add_sub_of_le hqm_le).symm
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact Prod.ext hdiv.symm hmod.symm
  · have hge : m ≤ x - q * m := Nat.le_of_not_lt hlt
    have hrem2 : x - q * m - m < m := by omega
    have hx_eq : x = m * (q + 1) + (x - q * m - m) := by
      have hqm1 : q * m + m ≤ x := by omega
      have h1 : m * (q + 1) = q * m + m := by ring
      rw [h1]
      omega
    have hdiv : x / m = q + 1 := by
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hrem2, Nat.add_zero]
    have hmod : x % m = x - q * m - m := by
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem2]
    exact Prod.ext hdiv.symm hmod.symm

theorem divRemRust_eq (m x : Nat) (hm : 0 < m) (hx : x < 2 ^ DIV_SHIFT) :
    divRemRust m x = (x / m, x % m) :=
  divRemGen_eq (2 ^ DIV_SHIFT) m x (by positivity) hm hx

/-- Corollary: `divRemRust` is exact for all canonical `x < Q`. -/
theorem divRemRust_eq_of_lt_q (m x : Nat) (hm : 0 < m) (hx : x < Q) :
    divRemRust m x = (x / m, x % m) :=
  divRemRust_eq m x hm (lt_trans hx (by decide))

/-! ## 2. `mod_plus_minus` (`algebra.rs` lines 233–241) -/

/-- Rust `Elem::mod_plus_minus<M>` represented as a canonical `ZMod Q` element. -/
def modPlusMinusRust (m : Nat) (x : Coeff) : Coeff :=
  let raw := (divRemRust m x.val).2
  if raw ≤ m / 2 then (raw : Coeff) else (raw : Coeff) - (m : Coeff)

theorem modPlusMinusRust_eq_spec (m : Nat) (hm : 0 < m) (x : Coeff) :
    modPlusMinusRust m x = (modPlusMinusNat x.val m : Coeff) := by
  unfold modPlusMinusRust modPlusMinusNat
  rw [divRemRust_eq_of_lt_q m x.val hm (ZMod.val_lt x)]
  dsimp only
  split_ifs <;> push_cast <;> rfl

/-! ## 3. `high_bits_array_inline` & `decompose_array_inline` (`algebra.rs` lines 107–159) -/

/-- Rust `high_bits_array_inline` for ML-DSA-44 (`TWO_GAMMA2_44 = 190464`). -/
def highBitsArray44Rust (x : Nat) : Nat :=
  let a1 := (x + 127) / 128
  let r1 := (a1 * 11275 + 2 ^ 23) / 2 ^ 24
  if r1 > 43 then 0 else r1

/-- Rust `high_bits_array_inline` for ML-DSA-65 / ML-DSA-87 (`TWO_GAMMA2_65_87 = 523776`). -/
def highBitsArray6587Rust (x : Nat) : Nat :=
  let a1 := (x + 127) / 128
  let r1 := (a1 * 1025 + 2 ^ 21) / 2 ^ 22
  r1 % 16

/-- Exact equivalence of Rust's 32-bit multiply-shift `high_bits_array_inline` (ML-DSA-44)
    with VCVio's FIPS 204 `MLDSA.Concrete.highBitsCoeff`. -/
theorem highBitsArray44Rust_eq_spec (x : Coeff) :
    highBitsArray44Rust x.val = highBitsCoeff x MLDSA.mldsa44.gamma2 := by
  unfold highBitsArray44Rust highBitsCoeff decomposeCoeff
  have hlt : x.val < 8380417 := ZMod.val_lt x
  generalize x.val = v at hlt ⊢
  have hγ : MLDSA.mldsa44.gamma2 = 95232 := rfl
  rw [hγ]
  dsimp only [MLDSA.modulus]
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow]
  set a1 := (v + 127) / 128
  have ha1_lo : 128 * a1 ≤ v + 127 := Nat.mul_div_le (v + 127) 128
  have ha1_hi : v + 127 < 128 * (a1 + 1) := by
    have h1 := Nat.div_add_mod (v + 127) 128
    have h2 := Nat.mod_lt (v + 127) (by decide : 0 < 128)
    omega
  set q := v / 190464
  set t := v % 190464
  have hqt : 190464 * q + t = v := Nat.div_add_mod v 190464
  have ht_lt : t < 190464 := Nat.mod_lt v (by decide)
  clear_value a1 q t
  by_cases hle : t ≤ 95232
  · have hr1 : (a1 * 11275 + 8388608) / 16777216 = q :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hr1, hle, ↓reduceDIte]
    by_cases hq : 190464 * q = 8380416 <;> simp only [hq, ↓reduceIte] <;> split_ifs <;> omega
  · have hr1 : (a1 * 11275 + 8388608) / 16777216 = q + 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hr1, hle, ↓reduceDIte]
    by_cases hq : 190464 * (q + 1) = 8380416 <;> simp only [hq, ↓reduceIte] <;> split_ifs <;> omega

/-- Exact equivalence of Rust's 32-bit multiply-shift `high_bits_array_inline` (ML-DSA-65/87)
    with VCVio's FIPS 204 `MLDSA.Concrete.highBitsCoeff`. -/
theorem highBitsArray6587Rust_eq_spec (x : Coeff) :
    highBitsArray6587Rust x.val = highBitsCoeff x MLDSA.mldsa65.gamma2 := by
  unfold highBitsArray6587Rust highBitsCoeff decomposeCoeff
  have hlt : x.val < 8380417 := ZMod.val_lt x
  generalize x.val = v at hlt ⊢
  have hγ : MLDSA.mldsa65.gamma2 = 261888 := rfl
  rw [hγ]
  dsimp only [MLDSA.modulus]
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow]
  set a1 := (v + 127) / 128
  have ha1_lo : 128 * a1 ≤ v + 127 := Nat.mul_div_le (v + 127) 128
  have ha1_hi : v + 127 < 128 * (a1 + 1) := by
    have h1 := Nat.div_add_mod (v + 127) 128
    have h2 := Nat.mod_lt (v + 127) (by decide : 0 < 128)
    omega
  set q := v / 523776
  set t := v % 523776
  have hqt : 523776 * q + t = v := Nat.div_add_mod v 523776
  have ht_lt : t < 523776 := Nat.mod_lt v (by decide)
  clear_value a1 q t
  by_cases hle : t ≤ 261888
  · have hr1 : (a1 * 1025 + 2097152) / 4194304 = q :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hr1, hle, ↓reduceDIte]
    by_cases hq : 523776 * q = 8380416 <;> simp only [hq, ↓reduceIte] <;> omega
  · have hr1 : (a1 * 1025 + 2097152) / 4194304 = q + 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    simp only [hr1, hle, ↓reduceDIte]
    by_cases hq : 523776 * (q + 1) = 8380416 <;> simp only [hq, ↓reduceIte] <;> omega

theorem highBitsArray6587Rust_eq_spec87 (x : Coeff) :
    highBitsArray6587Rust x.val = highBitsCoeff x MLDSA.mldsa87.gamma2 :=
  highBitsArray6587Rust_eq_spec x

/-- Rust `decompose_array_inline` per coefficient. -/
def decomposeArrayRust (p : Params) (x : Nat) : Nat × Nat :=
  let r1 := if 2 * p.gamma2 = TWO_GAMMA2_44 then highBitsArray44Rust x else highBitsArray6587Rust x
  let prod := r1 * (2 * p.gamma2)
  let r0 := if x ≥ prod then x - prod else x + Q - prod
  (r1, r0)

/-- `decomposeArrayRust` matches VCVio's `highBitsCoeff` and `lowBitsCoeff` (in `ZMod Q`)
    for all three approved parameter sets. -/
theorem decomposeArrayRust_eq_spec (p : Params) (hp : p.isApproved) (x : Coeff) :
    (decomposeArrayRust p x.val).1 = highBitsCoeff x p.gamma2 ∧
    ((decomposeArrayRust p x.val).2 : Coeff) = (lowBitsCoeff x p.gamma2 : Coeff) := by
  have hr1 : (decomposeArrayRust p x.val).1 = highBitsCoeff x p.gamma2 := by
    unfold decomposeArrayRust
    rcases hp with rfl | rfl | rfl
    · simp only [two_gamma2_44_eq, ↓reduceIte]
      exact highBitsArray44Rust_eq_spec x
    · have hne : 2 * MLDSA.mldsa65.gamma2 ≠ TWO_GAMMA2_44 := by decide
      simp only [hne, ↓reduceIte]
      exact highBitsArray6587Rust_eq_spec x
    · have hne : 2 * MLDSA.mldsa87.gamma2 ≠ TWO_GAMMA2_44 := by decide
      simp only [hne, ↓reduceIte]
      exact highBitsArray6587Rust_eq_spec87 x
  refine ⟨hr1, ?_⟩
  have hdecomp :
      ((2 * p.gamma2 : Nat) : Coeff) * ((highBitsCoeff x p.gamma2 : Nat) : Coeff) +
        (lowBitsCoeff x p.gamma2 : Coeff) = x := by
    have h := fips_decompose_identity p (Vector.ofFn (fun _ : Fin N => x))
    have h0 := congrArg (fun v : Rq => v.get ⟨0, by decide⟩) h
    rw [Rq.get_add] at h0
    simp only [highBitsShift, highBits, lowBits, Vector.get_eq_getElem,
      Vector.getElem_map, Vector.getElem_ofFn] at h0
    exact h0
  unfold decomposeArrayRust at hr1 ⊢
  set r1 := if 2 * p.gamma2 = TWO_GAMMA2_44 then highBitsArray44Rust x.val else highBitsArray6587Rust x.val
  dsimp only at hr1 ⊢
  rw [hr1] at *
  have hx_lt : x.val < Q := ZMod.val_lt x
  have hprod_le : highBitsCoeff x p.gamma2 * (2 * p.gamma2) ≤ x.val + Q := by
    have hm : highBitsCoeff x p.gamma2 < (Q - 1) / (2 * p.gamma2) := by
      have h := fips_highBits_lt_m p hp (Vector.ofFn (fun _ : Fin N => x)) ⟨0, by decide⟩
      simp only [highBits, Vector.get_ofFn] at h
      have hlt_q : highBitsCoeff x p.gamma2 < Q := by
        have hq : Q = 8380417 := rfl
        rcases hp with rfl | rfl | rfl
        · rw [← highBitsArray44Rust_eq_spec, hq]; unfold highBitsArray44Rust; dsimp only; split_ifs <;> omega
        · rw [← highBitsArray6587Rust_eq_spec, hq]; unfold highBitsArray6587Rust; dsimp only; omega
        · rw [← highBitsArray6587Rust_eq_spec87, hq]; unfold highBitsArray6587Rust; dsimp only; omega
      rw [ZMod.val_natCast_of_lt hlt_q] at h
      exact h
    rcases hp with rfl | rfl | rfl <;>
      (dsimp only [MLDSA.mldsa44, MLDSA.mldsa65, MLDSA.mldsa87,
        MLDSA.ParameterSet.params, MLDSA.modulus, Q] at hm ⊢; omega)
  split_ifs with hge
  · have hcast : ((x.val - highBitsCoeff x p.gamma2 * (2 * p.gamma2) : Nat) : Coeff) =
        x - ((highBitsCoeff x p.gamma2 : Nat) : Coeff) * ((2 * p.gamma2 : Nat) : Coeff) := by
      rw [Nat.cast_sub hge, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hcast]
    linear_combination -hdecomp
  · have hcast : ((x.val + Q - highBitsCoeff x p.gamma2 * (2 * p.gamma2) : Nat) : Coeff) =
        x - ((highBitsCoeff x p.gamma2 : Nat) : Coeff) * ((2 * p.gamma2 : Nat) : Coeff) := by
      rw [Nat.cast_sub hprod_le, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [hcast]
    linear_combination -hdecomp

/-! ## 4. `Power2Round` and unreduced `t1_shift` (`algebra.rs` & `verifying.rs`) -/

/-- Rust `Elem::power2round`: `r0 = r mod± 2^13`, `r1 = (r - r0) >> 13`. -/
def power2RoundRust (x : Coeff) : Nat × Coeff :=
  let r0 := modPlusMinusRust (2 ^ D) x
  let diff := (x - r0).val
  (diff / 2 ^ D, r0)

theorem power2RoundRust_eq_spec (x : Coeff) :
    (power2RoundRust x).1 = (power2RoundCoeff x).1 ∧
    (power2RoundRust x).2 = ((power2RoundCoeff x).2 : Coeff) := by
  unfold power2RoundRust power2RoundCoeff power2Scale
  rw [modPlusMinusRust_eq_spec (2 ^ D) (by decide) x]
  unfold modPlusMinusNat
  have hlt : x.val < 8380417 := ZMod.val_lt x
  have hd : 2 ^ D = 8192 := by decide
  rw [hd]
  dsimp only
  split_ifs with hle
  · constructor
    · simp only [Int.cast_natCast]
      have hsub : (x - ((x.val % 8192 : Nat) : Coeff)) = ((x.val - x.val % 8192 : Nat) : Coeff) := by
        rw [Nat.cast_sub (Nat.mod_le _ _), ZMod.natCast_zmod_val]
      have hlt1 : x.val - x.val % 8192 < MLDSA.modulus := by change _ < 8380417; omega
      rw [hsub, ZMod.val_natCast_of_lt hlt1]
      omega
    · simp
  · constructor
    · simp only [Int.cast_sub, Int.cast_natCast]
      have hsub : (x - (((x.val % 8192 : Nat) : Coeff) - ((8192 : Nat) : Coeff))) =
          ((x.val + 8192 - x.val % 8192 : Nat) : Coeff) := by
        have hle2 : x.val % 8192 ≤ x.val + 8192 := by omega
        rw [Nat.cast_sub hle2, Nat.cast_add, ZMod.natCast_zmod_val]
        ring
      have hlt2 : x.val + 8192 - x.val % 8192 < MLDSA.modulus := by change _ < 8380417; omega
      rw [hsub, ZMod.val_natCast_of_lt hlt2]
      omega
    · push_cast; rfl

/-- Rust `PrecomputedValues::new` unreduced `t1_shift`: `x.0 << 13` stays strictly below `Q`. -/
def t1ShiftRust (t1 : Nat) : Nat := t1 * 2 ^ D

theorem t1ShiftRust_eq_spec (r : Rq) (i : Fin N) :
    t1ShiftRust ((power2RoundHigh r).get i).val < Q ∧
    (t1ShiftRust ((power2RoundHigh r).get i).val : Coeff) =
      (power2RoundShift (power2RoundHigh r)).get i := by
  have h1 : ((power2RoundHigh r).get i).val = (power2RoundCoeff (r.get i)).1 := by
    simp only [power2RoundHigh, Vector.get_ofFn]
    have hlt := power2RoundCoeff_high_lt (r.get i)
    exact ZMod.val_natCast_of_lt (lt_trans hlt (by decide))
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact t1_shift_lt_q (r.get i)
  · unfold t1ShiftRust power2RoundShift power2Scale
    have hmap : (Vector.map (fun x : Coeff => ((2 ^ droppedBits : Nat) : Coeff) * x) (power2RoundHigh r)).get i =
        ((2 ^ droppedBits : Nat) : Coeff) * (power2RoundHigh r).get i :=
      Vector.get_map (f := fun x : Coeff => ((2 ^ droppedBits : Nat) : Coeff) * x) (v := power2RoundHigh r) (i := i)
    rw [hmap, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact mul_comm _ _

/-! ## 5. `infinity_norm` and `infinity_norm_array` (`algebra.rs` lines 170–193) -/

/-- Rust `infinity_norm_array` tree reduction over a length-256 array, modeled recursively by
    level `k` (where level `k` reduces `2^k` elements to their maximum). -/
def treeMax : (k : Nat) → (Fin (2 ^ k) → Nat) → Nat
  | 0, f => f ⟨0, by decide⟩
  | k + 1, f =>
    treeMax k (fun i =>
      max (f ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩)
          (f ⟨i.val + 2 ^ k, by have := i.isLt; rw [Nat.pow_succ]; omega⟩))

theorem treeMax_eq_sup : ∀ (k : Nat) (f : Fin (2 ^ k) → Nat),
    treeMax k f = Finset.univ.sup f
  | 0, f => by
    unfold treeMax
    apply le_antisymm
    · exact Finset.le_sup (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]
  | k + 1, f => by
    unfold treeMax
    rw [treeMax_eq_sup k]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      exact max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))
    · apply Finset.sup_le
      intro j _
      have hjlt : j.val < 2 ^ k + 2 ^ k := hpow ▸ j.isLt
      by_cases hj : j.val < 2 ^ k
      · have h1 : j = ⟨j.val, j.isLt⟩ := rfl
        have h2 : j.val + 2 ^ k < 2 ^ (k + 1) := by omega
        calc f j ≤ max (f ⟨j.val, j.isLt⟩) (f ⟨j.val + 2 ^ k, h2⟩) := le_max_left _ _
          _ ≤ Finset.univ.sup (fun i : Fin (2 ^ k) =>
                max (f ⟨i.val, by have := i.isLt; omega⟩)
                    (f ⟨i.val + 2 ^ k, by have := i.isLt; omega⟩)) :=
                Finset.le_sup (f := fun i : Fin (2 ^ k) =>
                  max (f ⟨i.val, by have := i.isLt; omega⟩)
                      (f ⟨i.val + 2 ^ k, by have := i.isLt; omega⟩))
                  (Finset.mem_univ ⟨j.val, hj⟩)
      · have hj' : j.val - 2 ^ k < 2 ^ k := by omega
        have hlo : j.val - 2 ^ k < 2 ^ (k + 1) := by omega
        have hhi : (j.val - 2 ^ k) + 2 ^ k < 2 ^ (k + 1) := by omega
        have heq : j = ⟨(j.val - 2 ^ k) + 2 ^ k, hhi⟩ := Fin.ext (by dsimp; omega)
        calc f j = f ⟨(j.val - 2 ^ k) + 2 ^ k, hhi⟩ := congrArg f heq
          _ ≤ max (f ⟨j.val - 2 ^ k, hlo⟩) (f ⟨(j.val - 2 ^ k) + 2 ^ k, hhi⟩) := le_max_right _ _
          _ ≤ Finset.univ.sup (fun i : Fin (2 ^ k) =>
                max (f ⟨i.val, by have := i.isLt; omega⟩)
                    (f ⟨i.val + 2 ^ k, by have := i.isLt; omega⟩)) :=
                Finset.le_sup (f := fun i : Fin (2 ^ k) =>
                  max (f ⟨i.val, by have := i.isLt; omega⟩)
                      (f ⟨i.val + 2 ^ k, by have := i.isLt; omega⟩))
                  (Finset.mem_univ ⟨j.val - 2 ^ k, hj'⟩)

/-- Rust `infinity_norm_array` computes the exact centered infinity norm `MLDSA.polyNorm`. -/
def infinityNormArrayRust (f : Rq) : Nat :=
  treeMax 8 (fun i => elemInfNorm (f.get i))

theorem infinityNormArrayRust_eq_polyNorm (f : Rq) :
    infinityNormArrayRust f = polyNorm f := by
  unfold infinityNormArrayRust
  rw [treeMax_eq_sup 8]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact (polyNorm_le_iff_elemInfNorm f (polyNorm f)).mp (le_refl _) i
  · exact (polyNorm_le_iff_elemInfNorm f _).mpr fun i =>
      Finset.le_sup (f := fun i => elemInfNorm (f.get i)) (Finset.mem_univ i)

end MlDsa.Proofs.Algebra
