import PebbleExtracted.Funs
import PebbleExtracted.Spec
import Mathlib

open Aeneas Aeneas.Std Result
open PebbleExtracted.Spec
open Real

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-!
# Formal Refinement and Security Proofs over Charon+Aeneas-Extracted `ml-dsa-pebble-core`

Every theorem in this file reasons directly over the Rust functions extracted by
Charon + Aeneas in `PebbleExtracted.Funs` (zero disconnected models).
-/

namespace PebbleExtracted.Proofs

open ml_dsa_pebble_core

/-! ## Helper lemmas for signed/unsigned bit-level arithmetic -/

private theorem bmod_nat_small (x : ℕ) (k : ℕ) (hk : 0 < k) (h : x < 2 ^ (k - 1)) :
    Int.bmod (x : ℤ) (2 ^ k) = x := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hx : x < 2 ^ k := by omega
  have h2' : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by rw [h2]; push_cast; ring
  have h3 : (x : ℤ) < ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.bmod_def, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)]
  split_ifs <;> omega

private theorem u128_not_val (m : U128) : (~~~m).val = 2 ^ 128 - 1 - m.val := by
  have h : (~~~m).val = (~~~m.bv).toNat := rfl
  rw [h, BitVec.toNat_not]
  simp

private theorem i32_and_sign_mask (v m : I32) (p : Prop) [Decidable p]
    (hm : m.val = if p then -1 else 0) :
    (v &&& m).val = if p then v.val else 0 := by
  have ev : v.val = v.bv.toInt := rfl
  have em : m.val = m.bv.toInt := rfl
  change (v.bv &&& m.bv).toInt = _
  by_cases h : p
  · have hmbv : m.bv = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.and_allOnes, ← ev]; simp [h]
  · have hmbv : m.bv = 0#32 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.and_zero]; simp [h]

private theorem i128_and_sign_mask (v m : I128) (p : Prop) [Decidable p]
    (hm : m.val = if p then -1 else 0) :
    (v &&& m).val = if p then v.val else 0 := by
  have ev : v.val = v.bv.toInt := rfl
  have em : m.val = m.bv.toInt := rfl
  change (v.bv &&& m.bv).toInt = _
  by_cases h : p
  · have hmbv : m.bv = BitVec.allOnes 128 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.and_allOnes, ← ev]; simp [h]
  · have hmbv : m.bv = 0#128 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.and_zero]; simp [h]

private theorem i64_and_one_sign_mask (m : I64) (p : Prop) [Decidable p]
    (hm : m.val = if p then -1 else 0) :
    (m &&& 1#i64).val = if p then 1 else 0 := by
  have em : m.val = m.bv.toInt := rfl
  have h1 : (m &&& 1#i64).val = (m.bv &&& (1#64 : BitVec 64)).toInt := rfl
  rw [h1]
  by_cases h : p
  · have hmbv : m.bv = BitVec.allOnes 64 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.allOnes_and]; simp [h]
  · have hmbv : m.bv = 0#64 := by
      apply BitVec.eq_of_toInt_eq; rw [← em, hm]; simp [h]
    rw [hmbv, BitVec.zero_and]; simp [h]

private theorem i32_xor_sign_mask (x s : I32) (p : Prop) [Decidable p]
    (hs : s.val = if p then -1 else 0) :
    (x ^^^ s).val = if p then -x.val - 1 else x.val := by
  have ex : x.val = x.bv.toInt := rfl
  have es : s.val = s.bv.toInt := rfl
  change (x.bv ^^^ s.bv).toInt = _
  by_cases h : p
  · have hsbv : s.bv = BitVec.allOnes 32 := by
      apply BitVec.eq_of_toInt_eq; rw [← es, hs]; simp [h]
    rw [hsbv, BitVec.xor_allOnes, ex, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond x.bv,
      BitVec.toNat_not]
    have := x.bv.isLt
    simp only [h, ite_true]
    split <;> split <;> omega
  · have hsbv : s.bv = 0#32 := by
      apply BitVec.eq_of_toInt_eq; rw [← es, hs]; simp [h]
    rw [hsbv, BitVec.xor_zero, ← ex]; simp [h]

/-! ## 1. Branchless Checks & Per-Party Share Norms (`core/src/checks.rs`) -/

theorem Q_val : checks.Q.val = 8380417 := by simp [checks.Q]
theorem Q_HALF_val : checks.Q_HALF.val = 4190208 := by simp [checks.Q_HALF]
theorem BARRETT_MU_val : checks.BARRETT_MU.val = 9232386939138740611 := by simp [checks.BARRETT_MU]

/-- Extracted branchless `checks.center` computes the exact centred representative
in `[-checks.Q_HALF, checks.Q_HALF]` for every `r < checks.Q` with zero branches. -/
@[step]
theorem checks_center_spec (r : U32) (hr : r.val < checks.Q.val) :
    checks.center r ⦃ x => x.val = Spec.center r.val ∧ -checks.Q_HALF.val ≤ x.val ∧ x.val ≤ checks.Q_HALF.val ⦄ := by
  unfold checks.center
  have hQ := Q_val
  have hQH := Q_HALF_val
  have hr' : r.val < 8380417 := by rw [← hQ]; exact hr
  have hri_b : Int.bmod (r.val : ℤ) (2 ^ 32) = r.val := bmod_nat_small _ 32 (by omega) (by omega)
  have hq_b : Int.bmod (checks.Q.val : ℤ) (2 ^ 32) = 8380417 := by
    rw [bmod_nat_small _ 32 (by omega) (by simp [hQ]), hQ]; rfl
  step
  have hri : ri.val = r.val := by
    rw [ri_post, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact hri_b
  step
  have hi : i.val = 4190208 - (r.val : ℤ) := by rw [i_post, hQH, hri]
  step
  have hmask : mask.val = if r.val > 4190208 then -1 else 0 := by
    rw [mask_post, Int.shiftRight_eq_div_pow, hi]
    by_cases hgt : r.val > 4190208
    · simp only [hgt, ite_true]
      have h1 : -(2 ^ 31 : ℤ) ≤ 4190208 - (r.val : ℤ) := by omega
      have h2 : 4190208 - (r.val : ℤ) < 0 := by omega
      omega
    · simp only [hgt, ite_false]
      have h1 : 0 ≤ 4190208 - (r.val : ℤ) := by omega
      have h2 : 4190208 - (r.val : ℤ) < 2 ^ 31 := by omega
      omega
  step
  have hi1 : i1.val = 8380417 := by
    rw [i1_post, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact hq_b
  step
  have hi2 : i2.val = if r.val > 4190208 then 8380417 else 0 := by
    rw [i2_post, i32_and_sign_mask i1 mask (r.val > 4190208) hmask, hi1]
  step
  · have : I32.min = -2 ^ 31 := by simp [I32.min, I32.numBits]
    have : I32.max = 2 ^ 31 - 1 := by simp [I32.max, I32.numBits]
    rw [hri, hi2]; split_ifs <;> omega
  simp only [Spec.center, Spec.q, hQH]
  rw [x_post, hri, hi2]
  split_ifs <;> omega

/-- Pure integer Barrett accuracy lemma for `S = 86, Q = 8380417, MU = 9232386939138740611`. -/
private theorem barrett_r0_bounds (x : ℤ) (hx1 : -(2 ^ 63) ≤ x) (hx2 : x < 2 ^ 63) :
    let q_est := (x * 9232386939138740611) / 2 ^ 86;
    let r0 := x - q_est * 8380417;
    -8380417 ≤ r0 ∧ r0 < 2 * 8380417 ∧ r0 % 8380417 = x % 8380417 := by
  intro q_est r0
  have hId : (9232386939138740611 : ℤ) * 8380417 + 6180477 = 2 ^ 86 := by norm_num
  have hmod : r0 % 8380417 = x % 8380417 := by dsimp only [r0]; omega
  have hq_lo : q_est * 2 ^ 86 ≤ x * 9232386939138740611 := by
    dsimp only [q_est]; exact Int.ediv_mul_le _ (by norm_num)
  have hq_hi : x * 9232386939138740611 < (q_est + 1) * 2 ^ 86 := by
    dsimp only [q_est]
    have hrem := Int.emod_lt_of_pos (x * 9232386939138740611) (show (0:ℤ) < 2 ^ 86 by norm_num)
    have hdiv := Int.mul_ediv_add_emod (x * 9232386939138740611) (2 ^ 86)
    linarith
  have h1 : r0 * 2 ^ 86 = x * 6180477 + (x * 9232386939138740611 - q_est * 2 ^ 86) * 8380417 := by
    dsimp only [r0]; nlinarith [hId]
  have hd_lo : 0 ≤ x * 9232386939138740611 - q_est * 2 ^ 86 := by linarith
  have hd_hi : x * 9232386939138740611 - q_est * 2 ^ 86 < 2 ^ 86 := by linarith
  refine ⟨?_, ?_, hmod⟩ <;> nlinarith

/-- Extracted branchless Barrett `checks.reduce_signed` computes exact `x mod Q`
in `[0, Q)` for **EVERY** `x : I64` with zero `% Q` division and zero branches. -/
@[step]
theorem checks_reduce_signed_spec (x : I64) :
    checks.reduce_signed x ⦃ r => r.val = Spec.reduceSigned x.val ∧ r.val < checks.Q.val ⦄ := by
  unfold checks.reduce_signed
  have hQ := Q_val
  have hMU := BARRETT_MU_val
  have hmin128 : I128.min = -2 ^ 127 := by simp [I128.min, I128.numBits]
  have hmax128 : I128.max = 2 ^ 127 - 1 := by simp [I128.max, I128.numBits]
  have hxb : -(2 ^ 63 : ℤ) ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  have hqb : Int.bmod (checks.Q.val : ℤ) (2 ^ 128) = 8380417 := by
    rw [bmod_nat_small _ 128 (by omega) (by simp [hQ]), hQ]; rfl
  obtain ⟨hr0_lo, hr0_hi, hr0_mod⟩ := barrett_r0_bounds x.val hxb.1 hxb.2
  step with IScalar.cast_inBounds_spec
  all_goals try (rw [hmin128, hmax128]; constructor <;> omega)
  step
  have hqv : q.val = 8380417 := by
    rw [q_post, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]; exact hqb
  step
  all_goals try (rw [xi_post, hMU, hmin128, hmax128]; constructor <;> nlinarith)
  step
  have hqest : q_est.val = (x.val * 9232386939138740611) / 2 ^ 86 := by
    rw [q_est_post, Int.shiftRight_eq_div_pow, i_post, xi_post, hMU]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hqest_b : -(2 ^ 64 : ℤ) ≤ q_est.val ∧ q_est.val ≤ 2 ^ 64 := by
    rw [hqest]; constructor <;> omega
  step
  all_goals try (rw [hqv, hmin128, hmax128]; constructor <;> nlinarith)
  step
  all_goals try (rw [xi_post, i1_post, hqv, hmin128, hmax128]; constructor <;> nlinarith)
  have hr0v : r0.val = x.val - ((x.val * 9232386939138740611) / 2 ^ 86) * 8380417 := by
    rw [r0_post, xi_post, i1_post, hqest, hqv]
  have hr0_b : -8380417 ≤ r0.val ∧ r0.val < 2 * 8380417 ∧ r0.val % 8380417 = x.val % 8380417 := by
    rw [hr0v]; exact ⟨hr0_lo, hr0_hi, hr0_mod⟩
  step
  have hmneg : m_neg.val = if r0.val < 0 then -1 else 0 := by
    rw [m_neg_post, Int.shiftRight_eq_div_pow]
    by_cases h : r0.val < 0
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega
  step
  have hi2 : i2.val = if r0.val < 0 then 8380417 else 0 := by
    rw [i2_post, i128_and_sign_mask q m_neg (r0.val < 0) hmneg, hqv]
  have hi2_b : 0 ≤ i2.val ∧ i2.val ≤ 8380417 := by rw [hi2]; split_ifs <;> omega
  step
  all_goals try (try rw [hmin128]; try rw [hmax128]; omega)
  have hr1_b : 0 ≤ r1.val ∧ r1.val < 2 * 8380417 ∧ r1.val % 8380417 = x.val % 8380417 := by
    rw [r1_post, hi2]; split_ifs <;> omega
  step
  all_goals try (try rw [hqv]; try rw [hmin128]; try rw [hmax128]; omega)
  step
  all_goals try (try rw [i3_post]; try rw [hqv]; try rw [hmin128]; try rw [hmax128]; omega)
  have hi4 : i4.val = 8380416 - r1.val := by rw [i4_post, i3_post, hqv]; omega
  step
  have hmge : m_ge.val = if r1.val ≥ 8380417 then -1 else 0 := by
    rw [m_ge_post, Int.shiftRight_eq_div_pow, hi4]
    by_cases h : r1.val ≥ 8380417
    · simp only [h, ite_true]
      have : -(2 ^ 127 : ℤ) ≤ 8380416 - r1.val := by omega
      have : 8380416 - r1.val < 0 := by omega
      omega
    · simp only [h, ite_false]
      have : 0 ≤ 8380416 - r1.val := by omega
      have : 8380416 - r1.val < 2 ^ 127 := by omega
      omega
  step
  have hi5 : i5.val = if r1.val ≥ 8380417 then 8380417 else 0 := by
    rw [i5_post, i128_and_sign_mask q m_ge (r1.val ≥ 8380417) hmge, hqv]
  have hi5_b : 0 ≤ i5.val ∧ i5.val ≤ 8380417 := by rw [hi5]; split_ifs <;> omega
  step
  all_goals try (try rw [hmin128]; try rw [hmax128]; omega)
  have hr2_b : 0 ≤ r2.val ∧ r2.val < 8380417 ∧ r2.val = x.val % 8380417 := by
    rw [r2_post, hi5]; split_ifs <;> omega
  simp only [WP.spec_ok, IScalar.hcast_val_eq, UScalarTy.numBits, Spec.reduceSigned, Spec.q, hQ]
  have hmod : (r2.val % 2 ^ 32).toNat = r2.val.toNat := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod, hr2_b.2.2]
  exact ⟨rfl, by omega⟩

/-- Extracted branchless `checks.inf_norm_lt` loop refinement. -/
@[step]
theorem checks_inf_norm_lt_loop_spec (v : Slice I32) (bound : I32)
    (hv : ∀ x ∈ v.val, -2147483648 < x.val) (ok0 : U32) (hok : ok0.val = 0 ∨ ok0.val = 1)
    (j : Usize) (hj : j.val ≤ v.length) :
    checks.inf_norm_lt_loop v bound ok0 j ⦃ r =>
      r.val = (if (ok0.val == 1) && infNormLt ((v.val.map (·.val)).drop j.val) bound.val then 1 else 0) ⦄ := by
  unfold checks.inf_norm_lt_loop
  apply loop.spec_decr_nat (measure := fun (p : U32 × Usize) => v.length - p.2.val)
    (inv := fun p => p.2.val ≤ v.length ∧ (p.1.val = 0 ∨ p.1.val = 1) ∧
      ((p.1.val == 1) && infNormLt ((v.val.map (·.val)).drop p.2.val) bound.val) =
        ((ok0.val == 1) && infNormLt ((v.val.map (·.val)).drop j.val) bound.val))
  · rintro ⟨ok1, j1⟩ ⟨hj1, hok1, hinv⟩
    simp only [checks.inf_norm_lt_loop.body]
    simp only at hj1 hok1 hinv
    split
    · have hjlt : j1.val < v.length := by scalar_tac
      step
      have hx : -2147483648 < x.val := by rw [x_post]; exact hv _ (List.getElem_mem _)
      have hxb : -(2 ^ 31 : ℤ) ≤ x.val ∧ x.val < 2 ^ 31 := by scalar_tac
      step
      have hs : s.val = if x.val < 0 then -1 else 0 := by
        rw [s_post, Int.shiftRight_eq_div_pow]
        by_cases hneg : x.val < 0
        · simp only [hneg, ite_true]; omega
        · simp only [hneg, ite_false]; omega
      step
      have hi1 : i1.val = if x.val < 0 then -x.val - 1 else x.val := by
        rw [i1_post]; exact i32_xor_sign_mask x s (x.val < 0) hs
      step
      · have : I32.min = -2 ^ 31 := by simp [I32.min, I32.numBits]
        have : I32.max = 2 ^ 31 - 1 := by simp [I32.max, I32.numBits]
        rw [hi1, hs]; split_ifs <;> omega
      have ha : a.val = |x.val| := by
        rw [a_post, hi1, hs]; split_ifs with hneg
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hmin64 : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
      have hmax64 : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
      have hbb : -(2 ^ 31 : ℤ) ≤ bound.val ∧ bound.val < 2 ^ 31 := by scalar_tac
      step with IScalar.cast_inBounds_spec
      all_goals try (rw [hmin64, hmax64, ha]; constructor <;> omega)
      step with IScalar.cast_inBounds_spec
      all_goals try (rw [hmin64, hmax64]; constructor <;> omega)
      step
      all_goals try (rw [i2_post, i3_post, ha, hmin64, hmax64]; constructor <;> omega)
      have hi4 : i4.val = |x.val| - bound.val := by rw [i4_post, i2_post, i3_post, ha]
      step
      have hlt : lt.val = if |x.val| < bound.val then -1 else 0 := by
        rw [lt_post, Int.shiftRight_eq_div_pow, hi4]
        by_cases h : |x.val| < bound.val
        · simp only [h, ite_true]
          have : -(2 ^ 63 : ℤ) ≤ |x.val| - bound.val := by omega
          omega
        · simp only [h, ite_false]
          have : |x.val| - bound.val < 2 ^ 63 := by omega
          omega
      step
      have hi5 : i5.val = if |x.val| < bound.val then 1 else 0 := by
        rw [i5_post]; exact i64_and_one_sign_mask lt (|x.val| < bound.val) hlt
      step
      have hi6 : i6.val = if |x.val| < bound.val then 1 else 0 := by
        rw [i6_post, IScalar.hcast_val_eq, hi5]; simp only [UScalarTy.numBits]
        split_ifs <;> rfl
      step
      have hok2 : ok2.val = if (ok1.val == 1) && decide (|x.val| < bound.val) then 1 else 0 := by
        rw [ok2_post, UScalar.val_and, hi6]
        rcases hok1 with h0 | h0 <;> by_cases h : |x.val| < bound.val <;> simp [h0, h]
      have hd : (v.val.map (·.val)).drop j1.val = x.val :: (v.val.map (·.val)).drop (j1.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; scalar_tac)]; simp [x_post]
      step
      rw [hd] at hinv
      simp only [infNormLt, List.all_cons] at hinv
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hok2]; split_ifs <;> simp
      · rw [j1_post, hok2]
        simp only [infNormLt] at hinv ⊢
        rw [← hinv]
        rcases hok1 with h0 | h0 <;> by_cases h : |x.val| < bound.val <;> simp [h0, h]
    · simp only [WP.spec_ok]
      have hjeq : j1.val = v.length := by scalar_tac
      have hdrop : (v.val.map (·.val)).drop j1.val = [] := by
        rw [List.drop_eq_nil_iff]; simp [hjeq]
      rw [hdrop] at hinv
      simp only [infNormLt, List.all_nil, Bool.and_true] at hinv ⊢
      simp only [← hinv]
      rcases hok1 with h0 | h0 <;> simp [h0]
  · exact ⟨hj, hok, rfl⟩

/-- Extracted branchless `checks.inf_norm_lt` refines `Spec.infNormLt`. -/
@[step]
theorem checks_inf_norm_lt_spec (v : Slice I32) (bound : I32)
    (hv : ∀ x ∈ v.val, -2147483648 < x.val) :
    checks.inf_norm_lt v bound ⦃ b => b = infNormLt (v.val.map (·.val)) bound.val ⦄ := by
  unfold checks.inf_norm_lt
  have h0 : (0#usize : Usize).val ≤ v.length := Nat.zero_le _
  step with checks_inf_norm_lt_loop_spec v bound hv 1#u32 (Or.inr rfl) 0#usize h0
  have hne : (ok1 != 0#u32) = decide (ok1.val ≠ 0) := by
    by_cases h : ok1.val = 0
    · have : ok1 = 0#u32 := UScalar.eq_of_val_eq h
      simp [this, h]
    · have : ok1 ≠ 0#u32 := fun heq => h (by rw [heq]; rfl)
      simp [this, h]
  simp only [List.drop_zero] at ok1_post
  have h11 : ((1 : ℕ) == 1) = true := rfl
  rw [h11, Bool.true_and] at ok1_post
  rw [hne, ok1_post]
  cases infNormLt (v.val.map (·.val)) bound.val <;> rfl

/-- Extracted `checks.party_share_norm_ok` enforces `bound > 0 ∧ ‖z_party‖∞ < bound`. -/
@[step]
theorem checks_party_share_norm_ok_spec (z : Slice I32) (bound : I32)
    (hz : ∀ x ∈ z.val, -2147483648 < x.val) :
    checks.party_share_norm_ok z bound ⦃ b =>
      b = (decide (0 < bound.val) && infNormLt (z.val.map (·.val)) bound.val) ⦄ := by
  unfold checks.party_share_norm_ok
  by_cases h : bound > 0#i32
  · have hpos : 0 < bound.val := h
    simp only [h, ite_true]
    step with checks_inf_norm_lt_spec z bound hz
    simp [hpos, b_post]
  · have hnpos : ¬ 0 < bound.val := h
    simp [h, hnpos]

/-- **Malicious Round-3 share / retry-amplification impossibility**: if `bound ≤ 0` or ANY
coefficient `x ∈ z` violates `|x| < bound`, extracted `checks.party_share_norm_ok z bound`
ALWAYS returns `false`, forcing immediate abort rather than silent retry amplification. -/
theorem checks_party_share_norm_rejects_oversized (z : Slice I32) (bound : I32)
    (hz : ∀ x ∈ z.val, -2147483648 < x.val)
    (hbad : bound.val ≤ 0 ∨ ∃ x ∈ z.val, bound.val ≤ |x.val|) :
    checks.party_share_norm_ok z bound ⦃ b => b = false ⦄ := by
  refine WP.spec_mono (checks_party_share_norm_ok_spec z bound hz) fun b hb => ?_
  rw [hb]
  rcases hbad with hle | ⟨x, hx, hge⟩
  · have : ¬ (0 < bound.val) := by omega
    simp [this]
  · have hnotall : infNormLt (z.val.map (·.val)) bound.val = false := by
      unfold infNormLt
      rw [List.all_eq_false]
      exact ⟨x.val, List.mem_map_of_mem hx, by simp [not_lt.mpr hge]⟩
    simp [hnotall]

/-- Extracted `checks.hint_weight` loop refinement. -/
@[step]
theorem checks_hint_weight_loop_spec (h : Slice U32) (hh : h.length ≤ U32.max)
    (c : U32) (j : Usize) (hj : j.val ≤ h.length)
    (hc : c.val = hintWeight ((h.val.map (·.val)).take j.val)) :
    checks.hint_weight_loop h c j ⦃ r => r.val = hintWeight (h.val.map (·.val)) ⦄ := by
  unfold checks.hint_weight_loop
  apply loop.spec_decr_nat (measure := fun (p : U32 × Usize) => h.length - p.2.val)
    (inv := fun p => p.2.val ≤ h.length ∧ p.1.val = hintWeight ((h.val.map (·.val)).take p.2.val))
  · rintro ⟨c0, j0⟩ ⟨hj0, hc0⟩
    simp only [checks.hint_weight_loop.body]
    simp only at hj0 hc0
    split
    · have hjlt : j0.val < h.length := by scalar_tac
      have hcle : c0.val ≤ j0.val := by
        rw [hc0]; unfold hintWeight
        exact (List.length_filter_le _ _).trans (by simp)
      have htake : (h.val.map (·.val)).take (j0.val + 1) =
          (h.val.map (·.val)).take j0.val ++ [(h.val[j0.val]'hjlt).val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hjlt)]; simp
      step
      by_cases hnz : i1 ≠ 0#u32
      · have hnzv : i1.val ≠ 0 := fun h0 => hnz (UScalar.eq_of_val_eq h0)
        simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, ite_true]
        step; step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [j1_post, htake, hintWeight, List.filter_append, List.length_append, c1_post, hc0, hintWeight]
        have : (h.val[j0.val]'hjlt).val = i1.val := by simp [i1_post]
        rw [this]; simp [hnzv]
      · have hzeq : i1 = 0#u32 := Classical.not_not.mp hnz
        have hzv : i1.val = 0 := by rw [hzeq]; rfl
        simp only [bne_iff_ne, ne_eq, hzeq, not_true_eq_false, ite_false, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [j1_post, htake, hintWeight, List.filter_append, List.length_append, hc0, hintWeight]
        have : (h.val[j0.val]'hjlt).val = i1.val := by simp [i1_post]
        rw [this, hzv]; simp
    · simp only [WP.spec_ok]
      have hjeq : j0.val = h.length := by scalar_tac
      rw [hc0, List.take_of_length_le (by simp [hjeq])]
  · exact ⟨hj, hc⟩

/-- Extracted `checks.hint_weight` refines `Spec.hintWeight`. -/
@[step]
theorem checks_hint_weight_spec (h : Slice U32) (hh : h.length ≤ U32.max) :
    checks.hint_weight h ⦃ r => r.val = hintWeight (h.val.map (·.val)) ⦄ := by
  unfold checks.hint_weight
  exact checks_hint_weight_loop_spec h hh 0#u32 0#usize (by simp) (by simp [hintWeight])

/-- Extracted `checks.combine_ok` refines Alg. 9 line 10 `Spec.combineOk`. -/
@[step]
theorem checks_combine_ok_spec (z e : Slice I32) (h : Slice U32) (γ1 β γ2 : I32) (ω : U32)
    (hz : ∀ x ∈ z.val, -2147483648 < x.val)
    (he : ∀ x ∈ e.val, -2147483648 < x.val)
    (hh : h.length ≤ U32.max)
    (hγ1 : I32.min ≤ γ1.val - β.val ∧ γ1.val - β.val ≤ I32.max)
    (hγ2 : γ2.val + 1 ≤ I32.max) :
    checks.combine_ok z e h γ1 β γ2 ω ⦃ b =>
      b = combineOk (z.val.map (·.val)) (e.val.map (·.val)) (h.val.map (·.val))
        γ1.val β.val γ2.val ω.val ⦄ := by
  unfold checks.combine_ok
  step; step
  have hbz : infNormLt (z.val.map (·.val)) (γ1.val - β.val) = b := by rw [← i_post, ← b_post]
  cases hb : b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    unfold combineOk; rw [hbz, hb]; rfl
  · simp only [ite_true]
    step; step
    have hbe : infNormLt (e.val.map (·.val)) (γ2.val + 1) = b1 := by rw [← i1_post, ← b1_post]
    cases hb1 : b1
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      unfold combineOk; rw [hbz, hb, hbe, hb1]; rfl
    · simp only [ite_true]
      step
      unfold combineOk
      rw [hbz, hb, hbe, hb1, Bool.true_and, Bool.true_and, ← i2_post]
      rfl

/-- **Combine bound-violation impossibility**: if ANY coefficient of `z` has `|z_i| ≥ γ1 - β`,
or ANY coefficient of `e` has `|e_i| ≥ γ2 + 1`, or `hintWeight h > ω`, extracted
`checks.combine_ok` ALWAYS returns `false`. -/
theorem checks_combine_rejects_invalid_bounds (z e : Slice I32) (h : Slice U32)
    (γ1 β γ2 : I32) (ω : U32)
    (hz : ∀ x ∈ z.val, -2147483648 < x.val)
    (he : ∀ x ∈ e.val, -2147483648 < x.val)
    (hh : h.length ≤ U32.max)
    (hγ1 : I32.min ≤ γ1.val - β.val ∧ γ1.val - β.val ≤ I32.max)
    (hγ2 : γ2.val + 1 ≤ I32.max)
    (hbad : (∃ x ∈ z.val, γ1.val - β.val ≤ |x.val|) ∨
            (∃ x ∈ e.val, γ2.val + 1 ≤ |x.val|) ∨
            ω.val < hintWeight (h.val.map (·.val))) :
    checks.combine_ok z e h γ1 β γ2 ω ⦃ b => b = false ⦄ := by
  refine WP.spec_mono (checks_combine_ok_spec z e h γ1 β γ2 ω hz he hh hγ1 hγ2) fun b hb => ?_
  rw [hb]; unfold combineOk
  rcases hbad with ⟨x, hx, hge⟩ | ⟨x, hx, hge⟩ | hwt
  · have : infNormLt (z.val.map (·.val)) (γ1.val - β.val) = false := by
      unfold infNormLt; rw [List.all_eq_false]
      exact ⟨x.val, List.mem_map_of_mem hx, by simp [not_lt.mpr hge]⟩
    simp [this]
  · have : infNormLt (e.val.map (·.val)) (γ2.val + 1) = false := by
      unfold infNormLt; rw [List.all_eq_false]
      exact ⟨x.val, List.mem_map_of_mem hx, by simp [not_lt.mpr hge]⟩
    simp [this]
  · have : ¬ (hintWeight (h.val.map (·.val)) ≤ ω.val) := by omega
    simp [this]

/-- Extracted constant-time `checks.ct_eq_32` returns `true` iff `a = b`. -/
private theorem u8_or_eq_zero_iff (x y : U8) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  change (x.bv ||| y.bv).toNat = 0 ↔ x.bv.toNat = 0 ∧ y.bv.toNat = 0
  have h0 : ∀ v : BitVec 8, v.toNat = 0 ↔ v = 0#8 :=
    fun v => ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  rw [h0, h0, h0, BitVec.or_eq_zero_iff]

private theorem array32_len (a : Array U8 32#usize) : a.val.length = 32 := by
  simp [a.property]

theorem checks_ct_eq_32_loop_spec (a b : Array U8 32#usize) (diff : U8) (j : Usize)
    (hj : j.val ≤ 32)
    (hd : diff.val = 0 ↔ ∀ k, (hk : k < 32) → k < j.val →
      (a.val[k]'(by have := array32_len a; omega)) = (b.val[k]'(by have := array32_len b; omega))) :
    checks.ct_eq_32_loop a b diff j ⦃ r =>
      r.val = 0 ↔ ∀ k, (hk : k < 32) →
        (a.val[k]'(by have := array32_len a; omega)) = (b.val[k]'(by have := array32_len b; omega)) ⦄ := by
  unfold checks.ct_eq_32_loop
  apply loop.spec_decr_nat (measure := fun (p : U8 × Usize) => 32 - p.2.val)
    (inv := fun p => p.2.val ≤ 32 ∧
      (p.1.val = 0 ↔ ∀ k, (hk : k < 32) → k < p.2.val →
        (a.val[k]'(by have := array32_len a; omega)) = (b.val[k]'(by have := array32_len b; omega))))
  · rintro ⟨d0, j0⟩ ⟨hj0, hd0⟩
    simp only [checks.ct_eq_32_loop.body]
    simp only at hj0 hd0
    split
    · have hjlt : j0.val < 32 := by scalar_tac
      have haLen : a.val.length = 32 := array32_len a
      have hbLen : b.val.length = 32 := array32_len b
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hxor_zero : i2.val = 0 ↔ i = i1 := by
        rw [i2_post]
        constructor
        · intro hz
          apply UScalar.eq_of_val_eq
          have hbv0 : i.bv ^^^ i1.bv = 0#8 := BitVec.eq_of_toNat_eq hz
          exact congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp hbv0)
        · intro heq; rw [heq]; change (i1.bv ^^^ i1.bv).toNat = 0; simp
      have hor_zero : diff1.val = 0 ↔ d0.val = 0 ∧ i2.val = 0 := by
        rw [diff1_post]; exact u8_or_eq_zero_iff d0 i2
      rw [hor_zero, hd0, hxor_zero, i_post, i1_post, j1_post]
      constructor
      · rintro ⟨hprev, hcur⟩ k hk32 hkj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with hlt | rfl
        · exact hprev k hk32 hlt
        · exact hcur
      · intro hall
        exact ⟨fun k hk32 hlt => hall k hk32 (by omega), hall j0.val hjlt (by omega)⟩
    · simp only [WP.spec_ok]
      have hjeq : j0.val = 32 := by scalar_tac
      rw [hd0, hjeq]
      exact ⟨fun h k hk => h k hk hk, fun h k hk _ => h k hk⟩
  · exact ⟨hj, hd⟩

@[step]
theorem checks_ct_eq_32_spec (a b : Array U8 32#usize) :
    checks.ct_eq_32 a b ⦃ eq => eq = decide (a.val = b.val) ⦄ := by
  unfold checks.ct_eq_32
  have h0 : (0#usize : Usize).val ≤ 32 := by decide
  have hd0 : (0#u8 : U8).val = 0 ↔ ∀ k, (hk : k < 32) → k < (0#usize : Usize).val →
      (a.val[k]'(by have := array32_len a; omega)) = (b.val[k]'(by have := array32_len b; omega)) := by
    constructor
    · intro _ k _ hk; exfalso; have : k < 0 := hk; omega
    · intro _; rfl
  step with checks_ct_eq_32_loop_spec a b 0#u8 0#usize h0 hd0
  have hiff : diff = 0#u8 ↔ a.val = b.val := by
    have hz : diff = 0#u8 ↔ diff.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    rw [hz, diff_post]
    constructor
    · intro hall
      apply List.ext_getElem (by rw [array32_len a, array32_len b])
      intro k hk _
      exact hall k (by rw [← array32_len a]; exact hk)
    · intro hab k hk
      have ha : a.val.length = 32 := array32_len a
      have hb : b.val.length = 32 := array32_len b
      simp [hab]
  exact decide_eq_decide.mpr hiff

/-! ## 2. Branchless Q64 Fixed-Point `exp(-x)` (`core/src/fixed.rs`) -/

theorem LN2_val : fixed.LN2_Q64.val = LN2 := by simp [fixed.LN2_Q64]
theorem LOG2E_val : fixed.LOG2E_Q32.val = LOG2E := by simp [fixed.LOG2E_Q32]
theorem XCAP_val : fixed.X_CAP.val = XCAP := by simp [fixed.X_CAP]
theorem PI96_val : fixed.PI_Q96.val = PI96 := by simp [fixed.PI_Q96]

@[step]
theorem fixed_mask128_spec (b : Bool) :
    fixed.mask128 b ⦃ m => m.val = if b then 2 ^ 128 - 1 else 0 ⦄ := by
  unfold fixed.mask128
  have : fixed.ALL_ONES.val = 2 ^ 128 - 1 := by simp [fixed.ALL_ONES]
  cases b <;> step* <;> simp_all

@[step]
theorem fixed_min128_spec (a b : U128) :
    fixed.min128 a b ⦃ c => c.val = min a.val b.val ⦄ := by
  unfold fixed.min128
  step*
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  simp only [UScalar.val_or, i_post, i2_post, UScalar.val_and, i1_post, u128_not_val, m_post]
  by_cases h : a < b
  · have h' : a.val < b.val := h
    simp [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]; omega
  · have h' : ¬ a.val < b.val := h
    simp [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]; omega

private theorem log2e_ln2 : LOG2E * LN2 + 9199501045675996474 = 2 ^ 96 := by norm_num

private theorem reduce_k0_bounds (x : ℕ) (hx : x < 2 ^ 71) :
    (x / 2 ^ 32 * LOG2E / 2 ^ 64) * LN2 ≤ x ∧ x < (x / 2 ^ 32 * LOG2E / 2 ^ 64 + 3) * LN2 := by
  set a := x / 2 ^ 32 with ha_def
  set k0 := a * LOG2E / 2 ^ 64 with hk0
  have hxa : x = 2 ^ 32 * a + x % 2 ^ 32 := (Nat.div_add_mod x _).symm
  have hxm : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hxm0 : 0 ≤ x % 2 ^ 32 := Nat.zero_le _
  have ha : a < 2 ^ 39 := by rw [ha_def]; exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by simpa using hx)
  have hP := log2e_ln2
  have h0 : k0 * 2 ^ 64 ≤ a * LOG2E := Nat.div_mul_le_self _ _
  have h1 : a * LOG2E < (k0 + 1) * 2 ^ 64 := by
    have := Nat.div_add_mod (a * LOG2E) (2 ^ 64)
    have := Nat.mod_lt (a * LOG2E) (show 2 ^ 64 > 0 by norm_num)
    rw [hk0]; linarith
  constructor
  · have e1 : k0 * 2 ^ 64 * LN2 ≤ a * LOG2E * LN2 := Nat.mul_le_mul_right _ h0
    have e2 : k0 * LN2 * 2 ^ 64 ≤ a * 2 ^ 32 * 2 ^ 64 := by nlinarith
    have e3 : k0 * LN2 ≤ a * 2 ^ 32 := Nat.le_of_mul_le_mul_right e2 (by norm_num)
    linarith
  · have e1 : a * LOG2E * LN2 < (k0 + 1) * 2 ^ 64 * LN2 := Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
    have e2 : a * 9199501045675996474 ≤ 2 ^ 39 * 9199501045675996474 := Nat.mul_le_mul_right _ ha.le
    have e3 : a * 2 ^ 32 * 2 ^ 64 < (k0 + 2) * LN2 * 2 ^ 64 := by nlinarith
    have e4 : a * 2 ^ 32 < (k0 + 2) * LN2 := Nat.lt_of_mul_lt_mul_right e3
    have hL : (2 : ℕ) ^ 32 < LN2 := by norm_num
    linarith

private theorem ge_LN2_iff (r : U128) : r ≥ fixed.LN2_Q64 ↔ LN2 ≤ r.val := by
  rw [ge_iff_le, UScalar.le_equiv, LN2_val]

private theorem corr_val (r m a : U128)
    (hm : m.val = if decide (r ≥ fixed.LN2_Q64) = true then 2 ^ 128 - 1 else 0)
    (ha : a.val = (fixed.LN2_Q64 &&& m).val) :
    a.val = (if LN2 ≤ r.val then LN2 else 0) ∧ a.val ≤ r.val := by
  rw [ha, UScalar.val_and, hm, LN2_val]
  have hl : LN2 < 2 ^ 128 := by norm_num
  by_cases h : LN2 ≤ r.val
  · have h' : r ≥ fixed.LN2_Q64 := (ge_LN2_iff r).2 h
    simp only [h', decide_true, ite_true, h]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl]; exact ⟨rfl, h⟩
  · have h' : ¬ r ≥ fixed.LN2_Q64 := fun h' => h ((ge_LN2_iff r).1 h')
    simp [h', h]

@[step]
theorem fixed_reduce_spec (x : U128) (hx : x.val < fixed.X_CAP.val) :
    fixed.reduce x ⦃ p => p.1.val = (Spec.reduce x.val).1 ∧ p.2.val = (Spec.reduce x.val).2 ⦄ := by
  unfold fixed.reduce
  have hL := LN2_val
  have hE := LOG2E_val
  have hx' : x.val < XCAP := by rw [← XCAP_val]; exact hx
  have hb := reduce_k0_bounds x.val (by simpa using hx')
  have hdiv : x.val >>> 32 = x.val / 2 ^ 32 := Nat.shiftRight_eq_div_pow _ _
  have hX : XCAP = 2361183241434822606848 := rfl
  have ha : x.val / 2 ^ 32 < 2 ^ 39 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [hX] at hx'; omega)
  have hk : x.val / 2 ^ 32 * LOG2E / 2 ^ 64 < 256 := by
    apply (Nat.div_lt_iff_lt_mul (by norm_num)).2
    have : x.val / 2 ^ 32 * LOG2E ≤ 2 ^ 39 * LOG2E := Nat.mul_le_mul_right _ ha.le
    have hE' : LOG2E = 6196328018 := rfl
    rw [hE'] at this ⊢; omega
  step; step; step
  have hk0 : k0.val = x.val / 2 ^ 32 * LOG2E / 2 ^ 64 := by
    rw [k0_post, i_post, hi_post, hdiv, hE, Nat.shiftRight_eq_div_pow]
  obtain ⟨hb1, hb2⟩ := hb
  rw [← hk0] at hb1 hb2 hk
  clear hdiv ha hk0 i_post hi_post hi_post1 k0_post
  have hL' : LN2 = 12786308645202655659 := rfl
  rw [hL'] at hb1 hb2 hL
  rw [hX] at hx'
  have hbase : k0.val * fixed.LN2_Q64.val ≤ U128.max := by rw [hL]; scalar_tac
  step
  have hb0 : base.val = k0.val * 12786308645202655659 := by rw [base_post, hL]
  have hbx : base.val ≤ x.val := by rw [hb0]; exact hb1
  step; step; step
  obtain ⟨hi2, hi2r⟩ := corr_val r0 i1 i2 i1_post i2_post
  step; step; step
  obtain ⟨hi4, hi4r⟩ := corr_val r1 i3 i4 i3_post i4_post
  step; step; step
  obtain ⟨hi6, hi6r⟩ := corr_val r2 i5 i6 i5_post i6_post
  step
  clear i1_post i2_post i2_post1 i3_post i4_post i4_post1 i5_post i6_post i6_post1 hbase base_post
  have e0 : (decide (r0 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r0.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  have e1 : (decide (r1 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r1.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  have e2 : (decide (r2 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r2.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  simp only [e0, e1, e2]
  step*
  have h7 : i7.val = k0.val := by
    rw [i7_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  simp only [Spec.reduce]
  rw [hL'] at hi2 hi4 hi6 i8_post i10_post i12_post ⊢
  have tn : ∀ (p : Prop) [Decidable p], (decide p).toNat = if p then 1 else 0 := by
    intro p _; by_cases hp : p <;> simp [hp]
  simp only [tn] at i8_post i10_post i12_post
  split_ifs at hi2 hi4 hi6 i8_post i10_post i12_post <;> omega

private theorem INV_FACT_length : fixed.INV_FACT.length = 25 := by unfold fixed.INV_FACT; rfl

private theorem INV_FACT_val (i : ℕ) (hi : i < 25) (h : i < fixed.INV_FACT.val.length) :
    (fixed.INV_FACT.val[i]'h).val = invFact i := by
  unfold fixed.INV_FACT
  interval_cases i <;> simp [invFact, Nat.factorial] <;> rfl

private theorem invFact_le (i : ℕ) : invFact i ≤ 2 ^ 64 := Nat.div_le_self _ _

@[step]
theorem fixed_exp_neg_small_loop_spec (r p : U128) (i : Usize) (hr : r.val < 2 ^ 64)
    (hp : p.val ≤ 2 ^ 64) (hi : i.val ≤ 24) :
    fixed.exp_neg_small_loop r p i ⦃ y => y.val = hornerAux r.val i.val p.val ⦄ := by
  unfold fixed.exp_neg_small_loop
  apply loop.spec_decr_nat (measure := fun (s : U128 × Usize) => s.2.val)
    (inv := fun (s : U128 × Usize) => s.2.val ≤ 24 ∧ s.1.val ≤ 2 ^ 64 ∧
      hornerAux r.val s.2.val s.1.val = hornerAux r.val i.val p.val)
  · rintro ⟨q0, k⟩ ⟨hi1, hp1, hinv⟩
    simp only at hi1 hp1 hinv
    simp only [fixed.exp_neg_small_loop.body]
    split
    · have hrp : r.val * q0.val < 2 ^ 128 := by
        calc r.val * q0.val ≤ r.val * 2 ^ 64 := Nat.mul_le_mul_left _ hp1
          _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hr (by norm_num)
          _ = 2 ^ 128 := by norm_num
      have hlen := INV_FACT_length
      step*
      have hc : i3.val = invFact i1.val := by
        rw [i3_post]; exact INV_FACT_val i1.val (by scalar_tac) _
      have hp1' : p1.val = hornerStep r.val i1.val q0.val := by
        rw [p1_post, i4_post, rp_post, i2_post, hc, Nat.shiftRight_eq_div_pow, hornerStep]
      have hs : k.val = i1.val + 1 := by scalar_tac
      rw [hs, hornerAux] at hinv
      have := invFact_le i1.val
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hp1']; unfold hornerStep; omega
      · rw [hp1']; exact hinv
    · simp only [WP.spec_ok]
      have h0 : k.val = 0 := by scalar_tac
      rw [h0] at hinv
      change q0.val = hornerAux r.val i.val p.val at hinv
      exact hinv
  · exact ⟨hi, hp, rfl⟩

@[step]
theorem fixed_exp_neg_small_spec (r : U128) (hr : r.val < 2 ^ 64) :
    fixed.exp_neg_small r ⦃ y => y.val = expNegSmall r.val ⦄ := by
  unfold fixed.exp_neg_small
  have hlen := INV_FACT_length
  step
  have hp : p.val = invFact 24 := by rw [p_post]; exact INV_FACT_val 24 (by norm_num) _
  have := invFact_le 24
  step*
  rw [y_post, hp]; rfl

@[step]
theorem fixed_exp_neg_q64_spec (x : U128) :
    fixed.exp_neg_q64 x ⦃ y => y.val = expNegQ64 x.val ⦄ := by
  unfold fixed.exp_neg_q64
  have hX := XCAP_val
  step*
  · rw [k_post1]; simp only [Spec.reduce]
    have := Nat.mod_lt xc.val (show LN2 > 0 by norm_num)
    have : LN2 < 2 ^ 64 := by norm_num
    omega
  · have h1 : i1.val = k.val := by
      rw [i1_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    have hsh : sh.val = i2.val := by
      rw [sh_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
    have hxc : xc.val = min x.val (XCAP - 1) := by rw [xc_post, i_post, hX]
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), i3_post, v_post, Nat.shiftRight_eq_div_pow, hsh, i2_post, h1,
      k_post, e_post, k_post1, hxc]
    rfl

/-! ## 3. Discrete Gaussian Sampler (`core/src/gauss.rs`) -/

@[step]
theorem gauss_coef_q96_spec (σ : U64) (hσ : 1 ≤ σ.val) :
    gauss.coef_q96 σ ⦃ c => c.val = coefQ96 σ.val ⦄ := by
  unfold gauss.coef_q96
  have hs : σ.val * σ.val < 2 ^ 128 := by
    calc σ.val * σ.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by scalar_tac) (by scalar_tac)
      _ = 2 ^ 128 := by norm_num
  step
  have hsv : s.val = σ.val := by
    rw [s_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  step
  have hi0 : i.val ≠ 0 := by rw [i_post, hsv]; exact Nat.mul_ne_zero (by omega) (by omega)
  step*
  rw [c_post, PI96_val, i_post, hsv]; rfl

private theorem bitsFor_eq_iff (σ b : ℕ) :
    bitsFor σ = b ↔ (b = 40 ∨ σ * 5585 ≤ 2 ^ b * 1000) ∧
      ∀ b' < b, ¬ (b' = 40 ∨ σ * 5585 ≤ 2 ^ b' * 1000) := by
  unfold bitsFor; rw [Nat.find_eq_iff]

@[step]
theorem gauss_bits_for_loop_spec (σ : ℕ) (need : U128) (b : U32) (hneed : need.val = σ * 5585)
    (hb : b.val ≤ 40) (hlt : ∀ b' < b.val, ¬ (b' = 40 ∨ σ * 5585 ≤ 2 ^ b' * 1000)) :
    gauss.bits_for_loop need b ⦃ y => y.val = bitsFor σ ⦄ := by
  unfold gauss.bits_for_loop
  apply loop.spec_decr_nat (measure := fun (c : U32) => 40 - c.val)
    (inv := fun (c : U32) => c.val ≤ 40 ∧ ∀ b' < c.val, ¬ (b' = 40 ∨ σ * 5585 ≤ 2 ^ b' * 1000))
  · rintro c ⟨hc, hlc⟩
    simp only [gauss.bits_for_loop.body]
    have hpow : (2 : ℕ) ^ c.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hc
    step
    have hiv : i.val = 2 ^ c.val := by
      rw [i_post, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step
    by_cases h1 : i1 < need
    · have h1' : 2 ^ c.val * 1000 < σ * 5585 := by
        have : i1.val < need.val := h1
        rw [i1_post, hiv, hneed] at this; exact this
      simp only [h1, ite_true]
      by_cases h2 : c < 40#u32
      · have h2' : c.val < 40 := h2
        simp only [h2, ite_true]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro b' hb'
        rw [b1_post] at hb'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with h | h
        · exact hlc b' h
        · subst h; omega
      · have h2' : c.val = 40 := by have : ¬ c.val < 40 := h2; omega
        simp only [h2, ite_false, WP.spec_ok]
        exact ((bitsFor_eq_iff _ _).2 ⟨Or.inl h2', hlc⟩).symm
    · have h1' : σ * 5585 ≤ 2 ^ c.val * 1000 := by
        have : ¬ i1.val < need.val := h1
        rw [i1_post, hiv, hneed] at this; omega
      simp only [h1, ite_false, WP.spec_ok]
      exact ((bitsFor_eq_iff _ _).2 ⟨Or.inr h1', hlc⟩).symm
  · exact ⟨hb, hlt⟩

@[step]
theorem gauss_bits_for_spec (σ : U64) :
    gauss.bits_for σ ⦃ b => b.val = bitsFor σ.val ⦄ := by
  unfold gauss.bits_for
  step
  have hsv : i.val = σ.val := by
    rw [i_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  step
  apply gauss_bits_for_loop_spec σ.val need 0#u32 (by rw [need_post, hsv]) (by simp)
  intro b' hb'; simp at hb'

private theorem xor_neg_sign (mi i6 i7 : I64) (h7 : i7.bv = mi.bv ^^^ i6.bv) (s : ℤ)
    (hs : s = 0 ∨ s = 1) (h6 : i6.val = -s) :
    i7.val = if s = 1 then -mi.val - 1 else mi.val := by
  have e7 : i7.val = i7.bv.toInt := rfl
  have em : mi.val = mi.bv.toInt := rfl
  have e6 : i6.val = i6.bv.toInt := rfl
  rcases hs with rfl | rfl
  · have : i6.bv = 0#64 := by apply BitVec.eq_of_toInt_eq; rw [← e6, h6]; simp
    rw [e7, h7, this, BitVec.xor_zero, em]; rfl
  · have : i6.bv = BitVec.allOnes 64 := by apply BitVec.eq_of_toInt_eq; rw [← e6, h6]; simp
    rw [e7, h7, this, BitVec.xor_allOnes, em, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond mi.bv,
      BitVec.toNat_not]
    have := mi.bv.isLt
    simp only [ite_true]
    split <;> split <;> omega

/-- Extracted `gauss.trial` refines `Spec.trial` and ALWAYS outputs `|x| < 2^bits` (bounding honest per-party shares). -/
@[step]
theorem gauss_trial_spec (coef : U128) (bits : U32) (cand u : U64) (hbits : bits.val ≤ 40)
    (hcoef : 2 ^ (2 * bits.val) * coef.val ≤ 2 ^ 128) :
    gauss.trial coef bits cand u ⦃ r =>
      r.1 = (Spec.trial coef.val bits.val cand.val u.val).1 ∧
      r.2.val = (Spec.trial coef.val bits.val cand.val u.val).2 ∧
      |r.2.val| < (2 : ℤ) ^ bits.val ⦄ := by
  unfold gauss.trial
  have hpow : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow40 : 2 ^ bits.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hbits
  have hpos : 0 < 2 ^ bits.val := Nat.pow_pos (by norm_num)
  step
  have hi : i.val = 2 ^ bits.val := by
    rw [i_post, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
  clear i_post i_post1
  step; step
  have hm : m.val = cand.val % 2 ^ bits.val := by
    rw [m_post, UScalar.val_and, i1_post, hi, Nat.and_two_pow_sub_one_eq_mod]
  clear m_post m_post1
  have hmlt : m.val < 2 ^ bits.val := by rw [hm]; exact Nat.mod_lt _ hpos
  step
  have hi2 : i2.val = cand.val / 2 ^ bits.val := by rw [i2_post, Nat.shiftRight_eq_div_pow]
  clear i2_post i2_post1
  step
  have hsg : sign.val = cand.val / 2 ^ bits.val % 2 := by
    rw [sign_post, UScalar.val_and, hi2]; exact Nat.and_one_is_mod _
  clear sign_post sign_post1
  have hsg2 : sign.val < 2 := by rw [hsg]; exact Nat.mod_lt _ (by norm_num)
  step
  have h3 : i3.val = m.val := by
    rw [i3_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  step
  have h4 : i4.val = m.val := by
    rw [i4_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  clear i3_post i4_post
  have hmm' : m.val * m.val ≤ 2 ^ 80 := by
    calc m.val * m.val ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ 80 := by norm_num
  step
  have hm2 : m2.val = m.val * m.val := by rw [m2_post, h3, h4]
  step
  · rw [hm2]
    have : 2 ^ (2 * bits.val) * coef.val ≤ U128.max + 1 := by scalar_tac
    rcases Nat.eq_zero_or_pos coef.val with hc | hc
    · rw [hc]; simp
    · have : m.val * m.val < 2 ^ (2 * bits.val) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hmlt hmlt
      have := Nat.mul_lt_mul_of_pos_right this hc
      omega
  step
  have ha : a.val = m.val * m.val * coef.val / 2 ^ 32 := by
    rw [a_post, Nat.shiftRight_eq_div_pow, i5_post, hm2]
  clear a_post a_post1
  step
  have hmi_le : (m.val : ℤ) ≤ I64.max := by
    have : (2:ℤ) ^ 40 ≤ I64.max := by simp [I64.max, I64.numBits]
    have : (m.val : ℤ) < 2 ^ 40 := by exact_mod_cast (lt_of_lt_of_le hmlt hpow40)
    omega
  step with UScalar.hcast_inBounds_spec
  step with UScalar.hcast_inBounds_spec
  step; step
  have hs01 : (si.val = 0 ∨ si.val = 1) := by
    rw [si_post]; have : (sign.val : ℤ) < 2 := by exact_mod_cast hsg2
    omega
  have h7 := xor_neg_sign mi i6 i7 i7_post1 si.val hs01 (by rw [i6_post]; ring)
  have hmi0 : (0:ℤ) ≤ mi.val := by rw [mi_post]; positivity
  step
  · have hmx : (0:ℤ) ≤ I64.max := by simp [I64.max, I64.numBits]
    rcases hs01 with h | h <;> rw [h7, h] <;> simp <;> omega
  simp only [Spec.trial, trialMag, trialSign, trialX, ← hm, ← hsg, ← ha, ← e_post]
  have hxv : x.val = if sign.val = 1 then -(m.val : ℤ) else (m.val : ℤ) := by
    rw [x_post, h7]
    have hsi : si.val = (sign.val : ℤ) := si_post
    have hmv : mi.val = (m.val : ℤ) := mi_post
    rcases hs01 with h | h
    · have hs0 : sign.val = 0 := by omega
      simp [h, hs0, hmv]
    · have hs1 : sign.val = 1 := by omega
      simp [h, hs1, hmv]
  refine ⟨?_, hxv, ?_⟩
  · have e1 : (m = 0#u64) ↔ m.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    have e2 : (sign = 1#u64) ↔ sign.val = 1 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    have e3 : (u < e) ↔ u.val < e.val := Iff.rfl
    simp only [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2, decide_eq_decide.mpr e3]
    cases decide (u.val < e.val) <;> cases decide (m.val = 0) <;> cases decide (sign.val = 1) <;> rfl
  · rw [hxv]
    have hmltZ : (m.val : ℤ) < (2 : ℤ) ^ bits.val := by exact_mod_cast hmlt
    have hm0Z : (0 : ℤ) ≤ (m.val : ℤ) := Nat.cast_nonneg _
    split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

/-! ## 4. Fallible Rejection Test (`core/src/reject.rs`) -/

private theorem stat_term_le (a b B : ℤ) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |(2 * a - b) * b| ≤ 3 * B * B := by
  rw [abs_mul]
  have h1 : |2 * a - b| ≤ 3 * B := by
    calc |2 * a - b| ≤ |2 * a| + |b| := abs_sub _ _
      _ = 2 * |a| + |b| := by rw [abs_mul]; norm_num
      _ ≤ 3 * B := by linarith
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ha
  calc |2 * a - b| * |b| ≤ (3 * B) * B := mul_le_mul h1 hb (abs_nonneg _) (by linarith)
    _ = 3 * B * B := by ring

private def statPrefix (z v : List ℤ) (j : ℕ) : ℤ :=
  (((z.zip v).take j).map (fun p => (2 * p.1 - p.2) * p.2)).sum

private theorem statPrefix_succ (z v : List ℤ) (j : ℕ) (hz : j < z.length) (hv : j < v.length) :
    statPrefix z v (j + 1) = statPrefix z v j + (2 * z[j] - v[j]) * v[j] := by
  simp only [statPrefix]
  rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp [List.getElem_zip]

/-- Extracted `reject.stat` returns `none` on mismatched slice lengths. -/
theorem reject_stat_mismatch_none (z v : Slice I32) (hne : z.length ≠ v.length) :
    reject.stat z v ⦃ opt => opt = none ⦄ := by
  unfold reject.stat
  have hne' : Slice.len z ≠ Slice.len v := by
    intro heq; apply hne
    have := congrArg UScalar.val heq
    simpa [Slice.len_val] using this
  simp [bne_iff_ne, hne']

@[step]
theorem reject_stat_loop_spec (z v : Slice I32) (heq : z.length = v.length) (B : ℕ) (hB : B ≤ 2 ^ 31)
    (hz : ∀ x ∈ z.val, |x.val| ≤ B) (hv : ∀ x ∈ v.val, |x.val| ≤ B)
    (hnB : z.length * (3 * B * B) < 2 ^ 63)
    (acc : I64) (j : Usize) (hj : j.val ≤ z.length)
    (hacc : acc.val = statPrefix (z.val.map (·.val)) (v.val.map (·.val)) j.val)
    (hab : |acc.val| ≤ j.val * (3 * B * B)) :
    reject.stat_loop z v acc j ⦃ r => r.val = Spec.stat (z.val.map (·.val)) (v.val.map (·.val)) ⦄ := by
  unfold reject.stat_loop
  apply loop.spec_decr_nat (measure := fun (p : I64 × Usize) => z.length - p.2.val)
    (inv := fun p => p.2.val ≤ z.length ∧
      p.1.val = statPrefix (z.val.map (·.val)) (v.val.map (·.val)) p.2.val ∧
      |p.1.val| ≤ p.2.val * (3 * B * B))
  · rintro ⟨acc0, j0⟩ ⟨hj0, hinv, hb1⟩
    simp only [reject.stat_loop.body]
    simp only at hj0 hinv hb1
    split
    · have hjz : j0.val < z.val.length := by scalar_tac
      have hjv : j0.val < v.val.length := by simpa [heq] using hjz
      have hmin : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
      have hmax : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
      have hzj := hz _ (List.getElem_mem hjz)
      have hvj := hv _ (List.getElem_mem hjv)
      have hT := stat_term_le _ _ _ hzj hvj
      have hnB' : (z.length : ℤ) * (3 * B * B) < 2 ^ 63 := by exact_mod_cast hnB
      have hB0 : (0 : ℤ) ≤ 3 * B * B := by positivity
      have hj0n : ((j0.val : ℕ) : ℤ) + 1 ≤ z.length := by exact_mod_cast hjz
      have hstep : ((j0.val : ℕ) : ℤ) * (3 * B * B) + 3 * B * B ≤ z.length * (3 * B * B) := by nlinarith
      have hzj' := abs_le.1 hzj
      have hvj' := abs_le.1 hvj
      have hb1' := abs_le.1 hb1
      step
      step with IScalar.cast_inBounds_spec
      all_goals try (rw [i1_post]; omega)
      step
      step with IScalar.cast_inBounds_spec
      all_goals try (rw [i2_post]; omega)
      have ezj : zj.val = (z.val[j0.val]).val := by rw [zj_post, i1_post]
      have evj : vj.val = (v.val[j0.val]).val := by rw [vj_post, i2_post]
      step; all_goals try omega
      step; all_goals try omega
      have hprod : |i4.val * vj.val| ≤ 3 * B * B := by rw [i4_post, i3_post, ezj, evj]; exact hT
      have hprod' := abs_le.1 hprod
      step; all_goals try nlinarith
      have hi5 : i5.val = i4.val * vj.val := i5_post
      step; all_goals try nlinarith
      step
      have hj1v : j1.val = j0.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [acc1_post, hinv, hi5, i4_post, i3_post, ezj, evj, hj1v,
          statPrefix_succ _ _ _ (by simpa using hjz) (by simpa using hjv)]
        simp
      · rw [acc1_post, hj1v]
        push_cast
        calc |acc0.val + i5.val| ≤ |acc0.val| + |i5.val| := abs_add_le _ _
          _ ≤ (j0.val : ℤ) * (3 * B * B) + 3 * B * B := by rw [hi5]; linarith
          _ = ((j0.val : ℤ) + 1) * (3 * B * B) := by ring
    · simp only [WP.spec_ok]
      have hjeq : j0.val = z.length := by scalar_tac
      rw [hinv, statPrefix, Spec.stat, List.take_of_length_le (by simp [hjeq, heq])]
  · exact ⟨hj, hacc, hab⟩

/-- Extracted `reject.stat` returns `some r` with `r = 2⟨z, v⟩ - ‖v‖²` when lengths match. -/
@[step]
theorem reject_stat_some_spec (z v : Slice I32) (heq : z.length = v.length) (B : ℕ) (hB : B ≤ 2 ^ 31)
    (hz : ∀ x ∈ z.val, |x.val| ≤ B) (hv : ∀ x ∈ v.val, |x.val| ≤ B)
    (hnB : z.length * (3 * B * B) < 2 ^ 63) :
    reject.stat z v ⦃ opt => ∃ r, opt = some r ∧ r.val = Spec.stat (z.val.map (·.val)) (v.val.map (·.val)) ⦄ := by
  unfold reject.stat
  have hlenEq : Slice.len z = Slice.len v := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using heq
  simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step with reject_stat_loop_spec z v heq B hB hz hv hnB 0#i64 0#usize (by simp) (by simp [statPrefix]) (by simp)
  exact ⟨acc, rfl, acc_post⟩

@[step]
theorem reject_exponent_q64_spec (coef0 : U128) (x0 : I64) (coef1 : U128) (x1 : I64) (lnM : U128)
    (hc0 : coef0.val < 2 ^ 80) (hc1 : coef1.val < 2 ^ 80) (hx0 : |x0.val| < 2 ^ 45)
    (hx1 : |x1.val| < 2 ^ 45) (hl : lnM.val < 2 ^ 126) :
    reject.exponent_q64 coef0 x0 coef1 x1 lnM ⦃ a =>
      a.val = Spec.exponent coef0.val x0.val coef1.val x1.val lnM.val ⦄ := by
  unfold reject.exponent_q64
  have hmin : I128.min = -2 ^ 127 := by simp [I128.min, I128.numBits]
  have hmax : I128.max = 2 ^ 127 - 1 := by simp [I128.max, I128.numBits]
  have hx0' := abs_lt.1 hx0
  have hx1' := abs_lt.1 hx1
  have hc0' : (coef0.val : ℤ) < 2 ^ 80 := by exact_mod_cast hc0
  have hc1' : (coef1.val : ℤ) < 2 ^ 80 := by exact_mod_cast hc1
  have hl' : (lnM.val : ℤ) < 2 ^ 126 := by exact_mod_cast hl
  have p0 : |(coef0.val : ℤ) * x0.val| ≤ 2 ^ 125 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (coef0.val : ℤ) * |x0.val| ≤ 2 ^ 80 * 2 ^ 45 :=
          mul_le_mul hc0'.le hx0.le (abs_nonneg _) (by positivity)
      _ = 2 ^ 125 := by norm_num
  have p1 : |(coef1.val : ℤ) * x1.val| ≤ 2 ^ 125 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (coef1.val : ℤ) * |x1.val| ≤ 2 ^ 80 * 2 ^ 45 :=
          mul_le_mul hc1'.le hx1.le (abs_nonneg _) (by positivity)
      _ = 2 ^ 125 := by norm_num
  have p0' := abs_le.1 p0
  have p1' := abs_le.1 p1
  step with UScalar.hcast_inBounds_spec; all_goals try (rw [hmax]; omega)
  step with IScalar.cast_inBounds_spec; all_goals try (rw [hmin, hmax]; constructor <;> omega)
  step; all_goals try (rw [i_post, i1_post]; omega)
  step with UScalar.hcast_inBounds_spec; all_goals try (rw [hmax]; omega)
  step with IScalar.cast_inBounds_spec; all_goals try (rw [hmin, hmax]; constructor <;> omega)
  step; all_goals try (rw [i2_post, i3_post]; omega)
  step; all_goals try (rw [t0_post, t1_post, i_post, i1_post, i2_post, i3_post]; omega)
  step
  have h5 : i5.val = (coef0.val * x0.val + coef1.val * x1.val) / 2 ^ 32 := by
    rw [i5_post, Int.shiftRight_eq_div_pow, i4_post, t0_post, t1_post, i_post, i1_post, i2_post, i3_post]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h5b : |i5.val| ≤ 2 ^ 126 := by
    rw [h5]
    have : |(coef0.val * x0.val + coef1.val * x1.val : ℤ)| ≤ 2 ^ 126 := by
      rw [abs_le]; constructor <;> omega
    rw [abs_le] at this ⊢
    constructor
    · have := Int.ediv_le_ediv (show (0:ℤ) < 2 ^ 32 by norm_num) this.1; omega
    · have := Int.ediv_le_ediv (show (0:ℤ) < 2 ^ 32 by norm_num) this.2; omega
  have h5b' := abs_le.1 h5b
  step with UScalar.hcast_inBounds_spec; all_goals try (rw [hmax]; omega)
  step; all_goals try (rw [i6_post]; omega)
  rw [a_post, h5, i6_post]; rfl

@[step]
theorem reject_accept_spec (a : I128) (u : U64) :
    reject.accept a u ⦃ b => b = Spec.accept a.val u.val ⦄ := by
  unfold reject.accept
  have hmin : I128.min = -2 ^ 127 := by simp [I128.min, I128.numBits]
  have hmax : I128.max = 2 ^ 127 - 1 := by simp [I128.max, I128.numBits]
  have hle : (a ≤ 0#i128) ↔ a.val ≤ 0 := IScalar.le_equiv a 0#i128
  have ha := a.hBounds
  step
  have hi : i.val = if a.val ≤ 0 then 1 else 0 := by
    rw [i_post]; by_cases h : a.val ≤ 0 <;> simp [h, hle]
  step
  all_goals try (have h0 : (0#i128).val = 0 := (by simp); rw [hi, h0]; split <;> omega)
  step; step
  have hap0 : i2.val = if a.val ≤ 0 then 0 else a.val := by
    have ea : a.val = a.bv.toInt := rfl
    have em : m.val = m.bv.toInt := rfl
    by_cases h : a.val ≤ 0
    · have hm1 : m.bv = BitVec.allOnes 128 := by
        apply BitVec.eq_of_toInt_eq; rw [← em, m_post, hi]; simp [h]
      have : i1.bv = 0#128 := by rw [i1_post, show (~~~m).bv = ~~~m.bv from rfl, hm1]; simp
      rw [i2_post]; show (a.bv &&& i1.bv).toInt = _; rw [this]; simp [h]
    · have hm1 : m.bv = 0#128 := by
        apply BitVec.eq_of_toInt_eq; rw [← em, m_post, hi]; simp [h]
      have : i1.bv = BitVec.allOnes 128 := by rw [i1_post, show (~~~m).bv = ~~~m.bv from rfl, hm1]; simp
      rw [i2_post]; show (a.bv &&& i1.bv).toInt = _; rw [this, BitVec.and_allOnes, ← ea]; simp [h]
  step
  have hap : ap.val = a.val.toNat := by
    rw [ap_post, IScalar.hcast_val_eq, hap0]
    by_cases h : a.val ≤ 0
    · simp [h]
    · have hb : (2 : ℤ) ^ (IScalarTy.I128.numBits - 1) = 2 ^ 127 := by simp [IScalarTy.numBits]
      simp only [h, ite_false]
      rw [Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits]; omega)]
  step
  simp only [Spec.accept, ← hap, ← e_post]
  rw [decide_eq_decide.mpr hle]
  rfl

/-! ## 5. Replicated Short Secret Sharing (`core/src/rss.rs`) -/

private def bitSum (x i : ℕ) : ℕ := ∑ k ∈ Finset.range i, x / 2 ^ k % 2

private theorem bitSum_le (x i : ℕ) : bitSum x i ≤ i := by
  induction i with
  | zero => simp [bitSum]
  | succ i ih =>
    simp only [bitSum, Finset.sum_range_succ] at *
    have := Nat.mod_lt (x / 2 ^ i) (show 2 > 0 by norm_num)
    omega

@[step]
theorem rss_popcount_loop_spec (x c i : U32) (hi : i.val ≤ 32) (hc : c.val = bitSum x.val i.val) :
    rss.popcount_loop x c i ⦃ r => r.val = Spec.popcount x.val ⦄ := by
  unfold rss.popcount_loop
  apply loop.spec_decr_nat (measure := fun (p : U32 × U32) => 32 - p.2.val)
    (inv := fun (p : U32 × U32) => p.2.val ≤ 32 ∧ p.1.val = bitSum x.val p.2.val)
  · rintro ⟨cc, ii⟩ ⟨hi1, hc1⟩
    simp only at hi1 hc1
    simp only [rss.popcount_loop.body]
    split
    · have hle := bitSum_le x.val ii.val
      have hb : (x.val >>> ii.val) &&& 1 = x.val / 2 ^ ii.val % 2 := by
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      have hb2 := Nat.mod_lt (x.val / 2 ^ ii.val) (show 2 > 0 by norm_num)
      step; step; step; step
      rw [UScalar.val_and, i1_post] at i2_post
      have h1 : (1#u32 : U32).val = 1 := rfl
      rw [h1, hb] at i2_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, bitSum, Finset.sum_range_succ, c1_post, hc1, i2_post]; rfl
    · simp only [WP.spec_ok]
      have : ii.val = 32 := by scalar_tac
      simp [hc1, this, bitSum, Spec.popcount]
  · exact ⟨hi, hc⟩

@[step]
theorem rss_popcount_spec (x : U32) :
    rss.popcount x ⦃ c => c.val = Spec.popcount x.val ⦄ := by
  unfold rss.popcount
  exact rss_popcount_loop_spec x 0#u32 0#u32 (by decide) (by simp [bitSum])

private theorem testBit_iff (x i : ℕ) : x.testBit i = true ↔ (x >>> i) &&& 1 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]; simp

@[step]
theorem rss_owner_loop_spec (both best i : U32) (hi : i.val ≤ 32)
    (hb : best.val = ownerUpTo both.val i.val) :
    rss.owner_loop both best i ⦃ r => r.val = ownerUpTo both.val 32 ⦄ := by
  unfold rss.owner_loop
  apply loop.spec_decr_nat (measure := fun (p : U32 × U32) => 32 - p.2.val)
    (inv := fun (p : U32 × U32) => p.2.val ≤ 32 ∧ p.1.val = ownerUpTo both.val p.2.val)
  · rintro ⟨bb, ii⟩ ⟨hi1, hb1⟩
    simp only at hi1 hb1
    simp only [rss.owner_loop.body]
    split
    · step; step
      rw [UScalar.val_and, i1_post] at i2_post
      have h1 : (1#u32 : U32).val = 1 := rfl
      rw [h1] at i2_post
      by_cases h : i2 = 1#u32
      · have hv : i2.val = 1 := by rw [h]; rfl
        have ht : both.val.testBit ii.val = true := by rw [testBit_iff, ← i2_post, hv]
        simp only [h, ite_true, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i3_post, ownerUpTo]; simp [ht]
      · have hv : i2.val ≠ 1 := fun hv => h (UScalar.eq_of_val_eq hv)
        have ht : ¬ both.val.testBit ii.val = true := by rw [testBit_iff, ← i2_post]; exact hv
        simp only [h, ite_false, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i3_post, ownerUpTo, hb1]; simp [ht]
    · simp only [WP.spec_ok]
      have : ii.val = 32 := by scalar_tac
      simp [hb1, this]
  · exact ⟨hi, hb⟩

@[step]
theorem rss_owner_spec (mask act : U32) :
    rss.owner mask act ⦃ o => o.val = Spec.owner mask.val act.val ⦄ := by
  unfold rss.owner
  step
  step with rss_owner_loop_spec both 32#u32 0#u32 (by decide) rfl
  rw [o_post, both_post, UScalar.val_and]; rfl

private abbrev subsetsUpTo (m size : ℕ) : List ℕ :=
  (List.range m).filter (fun k => Spec.popcount k = size)

private theorem subsetsUpTo_succ (m size : ℕ) :
    subsetsUpTo (m + 1) size =
      subsetsUpTo m size ++ (if Spec.popcount m = size then [m] else []) := by
  simp only [subsetsUpTo, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

@[step]
theorem rss_subsets_spec (n size : U32) (hn : n.val < 32) :
    rss.subsets n size ⦃ out => out.val.map (·.val) = Spec.subsets n.val size.val ⦄ := by
  unfold rss.subsets
  have hloop : ∀ (out : alloc.vec.Vec U32) (m top : U32), m.val ≤ top.val →
      out.val.map (·.val) = subsetsUpTo m.val size.val →
      rss.subsets_loop size out m top ⦃ r => r.val.map (·.val) = subsetsUpTo top.val size.val ⦄ := by
    intro out m top hm hout
    unfold rss.subsets_loop
    apply loop.spec_decr_nat (measure := fun (p : alloc.vec.Vec U32 × U32) => top.val - p.2.val)
      (inv := fun (p : alloc.vec.Vec U32 × U32) => p.2.val ≤ top.val ∧
        p.1.val.map (·.val) = subsetsUpTo p.2.val size.val)
    · rintro ⟨oo, mm⟩ ⟨hm1, ho1⟩
      simp only at hm1 ho1
      simp only [rss.subsets_loop.body]
      split
      · have hlen : oo.val.length ≤ mm.val := by
          have h := congrArg List.length ho1
          simp only [List.length_map] at h
          rw [h]; exact (List.length_filter_le _ _).trans (by simp)
        step
        by_cases h : i = size
        · have hv : Spec.popcount mm.val = size.val := by rw [← i_post, h]
          simp only [h, ite_true]
          step; step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [m1_post, subsetsUpTo_succ, out1_post, List.map_append, ho1]; simp [hv]
        · have hv : ¬ Spec.popcount mm.val = size.val := by rw [← i_post]; intro hv; apply h; scalar_tac
          simp only [h, ite_false, bind_ok]
          step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [m1_post, subsetsUpTo_succ, ho1]; simp [hv]
      · simp only [WP.spec_ok]
        have : mm.val = top.val := by scalar_tac
        simp [ho1, this]
    · exact ⟨hm, hout⟩
  step
  step with hloop (alloc.vec.Vec.new U32) 0#u32 top (by simp) (by simp [subsetsUpTo])
  have hp : 2 ^ n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hn
  have ht : top.val = 2 ^ n.val := by
    rw [top_post, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt hp
  rw [out_post, ht]; rfl

@[step]
theorem rss_share_subsets_spec (n t : U32) (htn : t.val ≤ n.val) (hn : n.val < 32) :
    rss.share_subsets n t ⦃ out => out.val.map (·.val) = shareSubsets n.val t.val ⦄ := by
  unfold rss.share_subsets; step*; rw [out_post, i1_post, i_post]; rfl

private abbrev recoverUpTo (all : List U32) (act i : ℕ) (j : ℕ) : List U32 :=
  (all.take j).filter (fun I => Spec.owner I.val act = i)

@[step]
theorem rss_recover_spec (n t act i : U32) (htn : t.val ≤ n.val) (hn : n.val < 32) :
    rss.recover n t act i ⦃ out => out.val.map (·.val) = Spec.recover n.val t.val act.val i.val ⦄ := by
  unfold rss.recover
  have hloop : ∀ (all out : alloc.vec.Vec U32) (j : Usize), j.val ≤ all.length →
      out.val = recoverUpTo all.val act.val i.val j.val →
      rss.recover_loop act i all out j ⦃ r =>
        r.val = all.val.filter (fun I => Spec.owner I.val act.val = i.val) ⦄ := by
    intro all out j hj hout
    unfold rss.recover_loop
    apply loop.spec_decr_nat (measure := fun (p : alloc.vec.Vec U32 × Usize) => all.length - p.2.val)
      (inv := fun (p : alloc.vec.Vec U32 × Usize) => p.2.val ≤ all.length ∧
        p.1.val = recoverUpTo all.val act.val i.val p.2.val)
    · rintro ⟨oo, jj⟩ ⟨hj1, ho1⟩
      simp only at hj1 ho1
      simp only [rss.recover_loop.body]
      split
      · have hlen : oo.val.length ≤ jj.val := by
          rw [ho1]; exact (List.length_filter_le _ _).trans (by simp)
        have htake : all.val.take (jj.val + 1) = all.val.take jj.val ++ [all.val[jj.val]'(by scalar_tac)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by scalar_tac)]; rfl
        step; step
        by_cases h : i3 = i
        · have hv : Spec.owner i2.val act.val = i.val := by rw [← i3_post, h]
          simp only [h, ite_true]
          step; step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [j1_post, recoverUpTo, htake, List.filter_append, out1_post, ho1, ← i2_post]; simp [hv]
        · have hv : ¬ Spec.owner i2.val act.val = i.val := by rw [← i3_post]; intro hv; apply h; scalar_tac
          simp only [h, ite_false, bind_ok]
          step
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [j1_post, recoverUpTo, htake, List.filter_append, ho1, ← i2_post]; simp [hv]
      · simp only [WP.spec_ok]
        rw [ho1, recoverUpTo, List.take_of_length_le (by scalar_tac)]
    · exact ⟨hj, hout⟩
  step
  step with hloop all (alloc.vec.Vec.new U32) 0#usize (by simp) (by simp [recoverUpTo])
  rw [out_post, Spec.recover, ← all_post, List.filter_map]; rfl

@[step]
theorem rss_valid_act_spec (n t act : U32) :
    rss.valid_act n t act ⦃ b => b = validAct n.val t.val act.val ⦄ := by
  unfold rss.valid_act
  step*
  all_goals (simp only [UScalar.le_equiv, UScalar.eq_equiv, Nat.shiftRight_eq_div_pow] at *)
  all_goals (have h16 : (16#u32 : U32).val = 16 := rfl)
  all_goals (have h1 : (1#u32 : U32).val = 1 := rfl)
  all_goals (have h0 : (0#u32 : U32).val = 0 := rfl)
  all_goals (simp only [h16, h1, h0, validAct] at *)
  all_goals (simp_all)

private theorem popcount_eq_maskSet_card (x : ℕ) :
    Spec.popcount x = (Spec.maskSet x).card := by
  unfold Spec.popcount Spec.maskSet
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt := Nat.mod_lt (x / 2 ^ i) (show 2 > 0 by norm_num)
  by_cases h1 : x / 2 ^ i % 2 = 1
  · simp [h1]
  · have h0 : x / 2 ^ i % 2 = 0 := by omega
    simp [h0]

private theorem sum_two_pow_lt (S : Finset ℕ) (n : ℕ) (hS : ∀ i ∈ S, i < n) :
    ∑ i ∈ S, 2 ^ i < 2 ^ n := by
  have hsub : S ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hS i hi)
  have hle : ∑ i ∈ S, 2 ^ i ≤ ∑ i ∈ Finset.range n, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hgeom n
  omega

private theorem testBit_add_two_pow (s a k : ℕ) (ha : s.testBit a = false) :
    (s + 2 ^ a).testBit k = (decide (k = a) || s.testBit k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ha
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hda : s / 2 ^ a % 2 = 0 := by
    have hlt := Nat.mod_lt (s / 2 ^ a) (by norm_num : 2 > 0)
    simp only [decide_eq_false_iff_not] at ha; omega
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · have hpow : 2 ^ a = 2 ^ (a - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have h1 : a - k = (a - k - 1) + 1 := by omega
      rw [h1, pow_succ]; omega
    have hdiv : (s + 2 ^ a) / 2 ^ k = s / 2 ^ k + 2 ^ (a - k) := by
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
    have hne : ¬ (k = a) := by omega
    simp only [hne, decide_false, Bool.false_or, hdiv]
    rw [Nat.add_mod, heven, add_zero, Nat.mod_mod]
  · have hdiv : (s + 2 ^ k) / 2 ^ k = s / 2 ^ k + 1 :=
      Nat.add_div_right s (by positivity)
    simp only [decide_true, Bool.true_or, hdiv]
    simp; omega
  · have hne : ¬ (k = a) := by omega
    simp only [hne, decide_false, Bool.false_or]
    have hpow : 2 ^ k = 2 ^ a * 2 ^ (k - a) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
    have hka : 2 ∣ 2 ^ (k - a) := by
      have h1 : k - a = (k - a - 1) + 1 := by omega
      rw [h1, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨q2, hq2⟩ := hka
    have hdiv_eq : (s + 2 ^ a) / 2 ^ k = s / 2 ^ k := by
      set r := s % 2 ^ k
      have hr_lt : r < 2 ^ k := Nat.mod_lt s (by positivity)
      have hs_eq : s = r + 2 ^ k * (s / 2 ^ k) := by
        have := Nat.div_add_mod s (2 ^ k); omega
      have hr_div_even : r / 2 ^ a % 2 = 0 := by
        have h1 : s / 2 ^ a = r / 2 ^ a + 2 ^ (k - a) * (s / 2 ^ k) := by
          have hs2 : s = r + (2 ^ (k - a) * (s / 2 ^ k)) * 2 ^ a := by
            calc s = r + 2 ^ k * (s / 2 ^ k) := hs_eq
              _ = r + (2 ^ a * 2 ^ (k - a)) * (s / 2 ^ k) := by rw [hpow]
              _ = r + (2 ^ (k - a) * (s / 2 ^ k)) * 2 ^ a := by ring
          conv_lhs => rw [hs2]
          rw [Nat.add_mul_div_right _ _ (by positivity)]
        rw [h1, hq2, mul_assoc, Nat.add_mul_mod_self_left] at hda
        exact hda
      have hr_add_lt : r + 2 ^ a < 2 ^ k := by
        have hr_decomp := Nat.div_add_mod r (2 ^ a)
        have hrmod := Nat.mod_lt r (show 0 < 2 ^ a by positivity)
        have hquot_lt : r / 2 ^ a < 2 ^ (k - a) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact hr_lt
        have hmul : 2 ^ a * (r / 2 ^ a + 2) ≤ 2 ^ a * 2 ^ (k - a) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [← hpow] at hmul
        linarith
      conv_lhs => rw [hs_eq, show r + 2 ^ k * (s / 2 ^ k) + 2 ^ a = (r + 2 ^ a) + (s / 2 ^ k) * 2 ^ k by ring]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr_add_lt, zero_add]
    rw [hdiv_eq]

private theorem testBit_sum_two_pow (S : Finset ℕ) :
    ∀ k : ℕ, (∑ i ∈ S, 2 ^ i).testBit k = decide (k ∈ S) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro k; simp
  · intro a s ha ih k
    rw [Finset.sum_insert ha, add_comm]
    have hfa : (∑ i ∈ s, 2 ^ i).testBit a = false := by
      rw [ih a]; simp [ha]
    rw [testBit_add_two_pow _ a k hfa, ih k]
    by_cases hka : k = a
    · subst hka; simp
    · simp [hka]

/-- **`< T` Coalition Key-Recovery Impossibility (RSS Privacy)**:
Directly on the extracted Rust function `rss.share_subsets n t`, for any valid threshold
configuration `1 ≤ T ≤ N ≤ 16` and ANY corrupt coalition bitmask `c` with `popcount(c) < T`,
the generated share-subset list contains a share subset `I` completely disjoint from `c`
(`I &&& c = 0#u32` and `I.val &&& c.val = 0`). Because the secret key is the additive sum over
all generated share subsets, `< T` corrupt parties miss at least one additive share and cannot
recover the secret key. -/
theorem rss_coalition_lt_t_key_recovery_impossible (n t c : U32)
    (ht1 : 1 ≤ t.val) (htn : t.val ≤ n.val) (hn : n.val ≤ 16)
    (hcoal : Spec.popcount c.val < t.val) :
    rss.share_subsets n t ⦃ out =>
      ∃ I ∈ out.val,
        (I &&& c) = 0#u32 ∧
        I.val &&& c.val = 0 ∧
        Spec.popcount I.val = n.val - t.val + 1 ⦄ := by
  refine WP.spec_mono (rss_share_subsets_spec n t htn (by omega)) fun out hout => ?_
  set H : Finset ℕ := (Finset.range n.val).filter (fun i => c.val.testBit i = false)
  set B : Finset ℕ := (Finset.range n.val).filter (fun i => c.val.testBit i = true)
  have hBsub : B ⊆ Spec.maskSet c.val := by
    intro i hi
    simp only [B, Finset.mem_filter, Finset.mem_range] at hi
    simp only [Spec.maskSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi.2⟩
  have hBcard : B.card ≤ Spec.popcount c.val := by
    rw [popcount_eq_maskSet_card]
    exact Finset.card_le_card hBsub
  have hpart : H.card + B.card = n.val := by
    have hdisj : Disjoint H B := by
      rw [Finset.disjoint_left]
      intro i hiH hiB
      simp only [H, B, Finset.mem_filter] at hiH hiB
      rw [hiH.2] at hiB; cases hiB.2
    have hunion : H ∪ B = Finset.range n.val := by
      ext i
      simp only [H, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases hbit : c.val.testBit i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hHge : n.val - t.val + 1 ≤ H.card := by omega
  obtain ⟨S, hSH, hScard⟩ := Finset.exists_subset_card_eq hHge
  set m : ℕ := ∑ i ∈ S, 2 ^ i
  have hSlt : ∀ i ∈ S, i < n.val := fun i hi => (Finset.mem_range.mp (Finset.mem_filter.mp (hSH hi)).1)
  have hmlt : m < 2 ^ n.val := sum_two_pow_lt S n.val hSlt
  have hmask : Spec.maskSet m = S := by
    ext k
    simp only [Spec.maskSet, Finset.mem_filter, Finset.mem_range, m, testBit_sum_two_pow S k]
    constructor
    · rintro ⟨_, hk⟩; exact of_decide_eq_true hk
    · intro hk; exact ⟨by have := hSlt k hk; omega, decide_eq_true hk⟩
  have hmpop : Spec.popcount m = n.val - t.val + 1 := by
    rw [popcount_eq_maskSet_card, hmask, hScard]
  have hmem_spec : m ∈ Spec.shareSubsets n.val t.val := by
    simp only [Spec.shareSubsets, Spec.subsets, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hmlt, hmpop⟩
  rw [← hout, List.mem_map] at hmem_spec
  obtain ⟨I, hIout, hIval⟩ := hmem_spec
  have hand0 : I.val &&& c.val = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, hIval, testBit_sum_two_pow S k, Nat.zero_testBit]
    by_cases hk : k ∈ S
    · have hc0 : c.val.testBit k = false := (Finset.mem_filter.mp (hSH hk)).2
      simp [hk, hc0]
    · simp [hk]
  have handu : (I &&& c) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, hand0]; rfl
  exact ⟨I, hIout, handu, hand0, by rw [hIval]; exact hmpop⟩

/-- **`< T` Coalition Key-Recovery Impossibility (End-to-End Extracted `rss.popcount` + `rss.share_subsets`)**:
Combines both extracted Rust functions `rss.popcount` and `rss.share_subsets`: if extracted
`rss.popcount c` reports strictly fewer than `t` corrupt parties, extracted `rss.share_subsets n t`
yields a share subset `I` completely disjoint from `c`. -/
theorem rss_coalition_lt_t_missing_share_extracted (n t c : U32)
    (ht1 : 1 ≤ t.val) (htn : t.val ≤ n.val) (hn : n.val ≤ 16) :
    rss.popcount c ⦃ pc =>
      pc.val < t.val →
        rss.share_subsets n t ⦃ out =>
          ∃ I ∈ out.val, (I &&& c) = 0#u32 ∧ I.val &&& c.val = 0 ⦄ ⦄ := by
  refine WP.spec_mono (rss_popcount_spec c) fun pc hpc hlt => ?_
  have hcoal : Spec.popcount c.val < t.val := by rw [← hpc]; exact hlt
  exact WP.spec_mono (rss_coalition_lt_t_key_recovery_impossible n t c ht1 htn hn hcoal)
    fun out ⟨I, hmem, hu, hnat, _⟩ => ⟨I, hmem, hu, hnat⟩

/-! ## 6. Canonical 23-bit Wire Codec (`core/src/wire.rs`) -/

@[step]
theorem wire_packed_len_spec (count : Usize) (h : count.val / 8 * 23 ≤ Usize.max) :
    wire.packed_len count ⦃ r => r.val = packedLen count.val ⦄ := by
  unfold wire.packed_len; step*; simp [packedLen, *]

/-- Canonical rejection of non-multiple-of-8 count or wrong byte length in extracted `wire.unpack23`. -/
theorem wire_unpack23_rejects_bad_len (b : Slice U8) (count : Usize)
    (hfit : count.val / 8 * 23 ≤ Usize.max)
    (hbad : count.val % 8 ≠ 0 ∨ b.length ≠ packedLen count.val) :
    wire.unpack23 b count ⦃ r => r = none ⦄ := by
  unfold wire.unpack23
  step
  by_cases hne : i ≠ 0#usize
  · simp [bne_iff_ne, hne]
  · have hzeq : i = 0#usize := Classical.not_not.mp hne
    have hmod0 : count.val % 8 = 0 := by rw [← i_post, hzeq]; rfl
    have hlen : b.length ≠ packedLen count.val := hbad.resolve_left (not_not.mpr hmod0)
    simp only [bne_iff_ne, ne_eq, hzeq, not_true_eq_false, ite_false]
    step
    have hne2 : Slice.len b ≠ i2 := by
      intro heq; apply hlen
      have := congrArg UScalar.val heq
      simpa [Slice.len_val, i2_post] using this
    simp [bne_iff_ne, hne2]

private theorem nat_lor_mul_two_pow (a b k : ℕ) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hik : i < k
  · have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hik)]
    have heven : 2 ^ (k - i) % 2 = 0 := by
      have h1 : k - i = (k - i - 1) + 1 := by omega
      rw [h1, pow_succ]; omega
    have hdiv1 : (b * 2 ^ k) / 2 ^ i = b * 2 ^ (k - i) := by
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hdiv2 : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have hbm : (b * 2 ^ (k - i)) % 2 = 0 := by rw [Nat.mul_mod, heven]; simp
    rw [hdiv1, hdiv2, hbm, Nat.add_mod, hbm, add_zero, Nat.mod_mod]
    simp
  · have hki : k ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hki]
    have hlt_i : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hki)
    have ha0 : a / 2 ^ i = 0 := Nat.div_eq_of_lt hlt_i
    have hdiv1 : (b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
    have hdiv2 : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]
    rw [ha0, hdiv1, hdiv2]
    simp

private theorem byteNum_append (xs ys : List ℕ) :
    byteNum (xs ++ ys) = byteNum xs + 2 ^ (8 * xs.length) * byteNum ys := by
  induction xs with
  | nil => simp [byteNum]
  | cons x xs ih =>
    simp only [List.cons_append, byteNum, List.length_cons, ih]
    rw [show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega, pow_add]
    ring

private theorem byteNum_lt (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ 8) :
    byteNum xs < 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => simp [byteNum]
  | cons x xs ih =>
    simp only [byteNum, List.length_cons]
    have hx : x < 2 ^ 8 := h x (List.mem_cons_self ..)
    have hxs : byteNum xs < 2 ^ (8 * xs.length) := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega, pow_add]
    have : 2 ^ 8 * (byteNum xs + 1) ≤ 2 ^ 8 * 2 ^ (8 * xs.length) := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem byteNum_getElem (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ 8) (k : ℕ) (hk : k < xs.length) :
    byteNum xs / 2 ^ (8 * k) % 2 ^ 8 = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, Nat.div_one, byteNum, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h x (List.mem_cons_self ..))]
    | succ k' =>
      simp only [byteNum, List.getElem_cons_succ]
      rw [show 8 * (k' + 1) = 8 + 8 * k' by omega, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt (h x (List.mem_cons_self ..)), zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) k' (by simpa using hk)

private theorem packNum_append (xs ys : List ℕ) :
    packNum (xs ++ ys) = packNum xs + 2 ^ (23 * xs.length) * packNum ys := by
  induction xs with
  | nil => simp [packNum]
  | cons x xs ih =>
    simp only [List.cons_append, packNum, List.length_cons, ih]
    rw [show 23 * (xs.length + 1) = 23 + 23 * xs.length by omega, pow_add]
    ring

private theorem packNum_lt (xs : List ℕ) :
    packNum xs < 2 ^ (23 * xs.length) := by
  induction xs with
  | nil => simp [packNum]
  | cons x xs ih =>
    simp only [packNum, List.length_cons]
    have hx : x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    rw [show 23 * (xs.length + 1) = 23 + 23 * xs.length by omega, pow_add]
    have : 2 ^ 23 * (packNum xs + 1) ≤ 2 ^ 23 * 2 ^ (23 * xs.length) := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem packNum_getElem (xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    packNum xs / 2 ^ (23 * j) % 2 ^ 23 = xs[j] % 2 ^ 23 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, Nat.div_one, packNum, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    | succ j' =>
      simp only [packNum, List.getElem_cons_succ]
      rw [show 23 * (j' + 1) = 23 + 23 * j' by omega, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt (Nat.mod_lt x (by norm_num)), zero_add]
      exact ih j' (by simpa using hj)

private theorem byteNum_bytes_of_nat (N m : ℕ) :
    byteNum ((List.range m).map (fun k => N / 2 ^ (8 * k) % 2 ^ 8)) = N % 2 ^ (8 * m) := by
  induction m with
  | zero => simp [byteNum, Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, byteNum_append, ih]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, byteNum, mul_zero, add_zero]
    rw [show 8 * (m + 1) = 8 * m + 8 by omega, pow_add]
    have h1 := Nat.mod_add_div (N % (2 ^ (8 * m) * 2 ^ 8)) (2 ^ (8 * m))
    have h2 : N % (2 ^ (8 * m) * 2 ^ 8) % 2 ^ (8 * m) = N % 2 ^ (8 * m) :=
      Nat.mod_mul_right_mod N (2 ^ (8 * m)) (2 ^ 8)
    have h3 : N % (2 ^ (8 * m) * 2 ^ 8) / 2 ^ (8 * m) = N / 2 ^ (8 * m) % 2 ^ 8 := by
      rw [Nat.mod_mul_right_div_self]
    rw [h2, h3] at h1
    exact h1

private theorem byteNum_pack23 (v : List ℕ) (hmod : v.length % 8 = 0) :
    byteNum (Spec.pack23 v) = packNum v := by
  unfold Spec.pack23
  rw [byteNum_bytes_of_nat]
  have hbits : 8 * (23 * v.length / 8) = 23 * v.length := by omega
  rw [hbits]
  exact Nat.mod_eq_of_lt (packNum_lt v)

private theorem fields_pack23 (v : List ℕ) (hmod : v.length % 8 = 0) (h23 : ∀ x ∈ v, x < 2 ^ 23) :
    Spec.fields v.length (Spec.pack23 v) = v := by
  apply List.ext_getElem (by simp [Spec.fields])
  intro j hj _
  simp only [Spec.fields, List.length_map, List.length_range] at hj
  simp only [Spec.fields, List.getElem_map, List.getElem_range, byteNum_pack23 v hmod]
  rw [packNum_getElem v j hj]
  exact Nat.mod_eq_of_lt (h23 _ (List.getElem_mem hj))

private theorem packNum_fields (count : ℕ) (b : List ℕ) (hmod : count % 8 = 0)
    (hlen : b.length = packedLen count) (hb : ∀ x ∈ b, x < 2 ^ 8) :
    packNum (Spec.fields count b) = byteNum b := by
  have hbits : 23 * count = 8 * b.length := by unfold packedLen at hlen; omega
  have hrec : ∀ m : ℕ, m ≤ count →
      packNum ((List.range m).map (fun j => byteNum b / 2 ^ (23 * j) % 2 ^ 23)) =
        byteNum b % 2 ^ (23 * m) := by
    intro m _
    induction m with
    | zero => simp [packNum, Nat.mod_one]
    | succ m ih =>
      rw [List.range_succ, List.map_append, packNum_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, packNum, mul_zero,
        add_zero, Nat.mod_mod]
      rw [show 23 * (m + 1) = 23 * m + 23 by omega, pow_add]
      have h1 := Nat.mod_add_div (byteNum b % (2 ^ (23 * m) * 2 ^ 23)) (2 ^ (23 * m))
      have h2 : byteNum b % (2 ^ (23 * m) * 2 ^ 23) % 2 ^ (23 * m) = byteNum b % 2 ^ (23 * m) :=
        Nat.mod_mul_right_mod (byteNum b) (2 ^ (23 * m)) (2 ^ 23)
      have h3 : byteNum b % (2 ^ (23 * m) * 2 ^ 23) / 2 ^ (23 * m) = byteNum b / 2 ^ (23 * m) % 2 ^ 23 := by
        rw [Nat.mod_mul_right_div_self]
      rw [h2, h3] at h1
      exact h1
  unfold Spec.fields
  rw [hrec count le_rfl, hbits]
  exact Nat.mod_eq_of_lt (byteNum_lt b hb)

private theorem pack23_fields (count : ℕ) (b : List ℕ) (hmod : count % 8 = 0)
    (hlen : b.length = packedLen count) (hb : ∀ x ∈ b, x < 2 ^ 8) :
    Spec.pack23 (Spec.fields count b) = b := by
  have hlen_p : (Spec.pack23 (Spec.fields count b)).length = b.length := by
    simp only [Spec.pack23, Spec.fields, List.length_map, List.length_range]
    unfold packedLen at hlen; omega
  apply List.ext_getElem hlen_p
  intro k hk _
  simp only [Spec.pack23, List.getElem_map, List.getElem_range]
  rw [packNum_fields count b hmod hlen hb]
  exact byteNum_getElem b hb k (by omega)

/-- Inner byte-draining loop refinement for extracted `wire.pack23`. -/
@[step]
theorem wire_pack23_inner_spec (out : alloc.vec.Vec U8) (acc : U64) (nb : U32)
    (hnb : nb.val ≤ 30) (hacc : acc.val < 2 ^ nb.val)
    (hcap : out.length + nb.val / 8 ≤ Usize.max) :
    wire.pack23_loop0_loop0 out acc nb ⦃ res =>
      res.2.2.val < 8 ∧
      res.2.1.val < 2 ^ res.2.2.val ∧
      8 * res.1.length + res.2.2.val = 8 * out.length + nb.val ∧
      byteNum (res.1.val.map (·.val)) + 2 ^ (8 * res.1.length) * res.2.1.val =
        byteNum (out.val.map (·.val)) + 2 ^ (8 * out.length) * acc.val ⦄ := by
  unfold wire.pack23_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U8 × U64 × U32) => p.2.2.val)
    (inv := fun (p : alloc.vec.Vec U8 × U64 × U32) =>
      p.2.2.val ≤ 30 ∧
      p.2.1.val < 2 ^ p.2.2.val ∧
      p.1.length + p.2.2.val / 8 ≤ Usize.max ∧
      8 * p.1.length + p.2.2.val = 8 * out.length + nb.val ∧
      byteNum (p.1.val.map (·.val)) + 2 ^ (8 * p.1.length) * p.2.1.val =
        byteNum (out.val.map (·.val)) + 2 ^ (8 * out.length) * acc.val)
  · rintro ⟨oo, aa, nn⟩ ⟨hnn, haa, hcp, hbits, hval⟩
    simp only at hnn haa hcp hbits hval
    simp only [wire.pack23_loop0_loop0.body]
    by_cases hge : nn ≥ 8#u32
    · have hge' : 8 ≤ nn.val := hge
      simp only [hge, ite_true]
      have hpush_ok : oo.length + 1 ≤ Usize.max := by omega
      step; step; step; step; step
      have hi_val : i.val = aa.val % 256 := by
        rw [i_post, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod aa.val 8
      have hi1_val : i1.val = aa.val % 256 := by
        rw [i1_post, UScalar.cast_val_eq, hi_val]
        simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num))
      have hacc1 : acc1.val = aa.val / 256 := by
        rw [acc1_post, Nat.shiftRight_eq_div_pow]
      have hnb1 : nb1.val = nn.val - 8 := by scalar_tac
      have hlen1 : out1.length = oo.length + 1 := by simp [out1_post]
      have hmap1 : out1.val.map (·.val) = oo.val.map (·.val) ++ [aa.val % 256] := by
        simp [out1_post, hi1_val]
      refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
      · omega
      · rw [hacc1, hnb1]
        apply (Nat.div_lt_iff_lt_mul (by norm_num)).2
        calc aa.val < 2 ^ nn.val := haa
          _ = 2 ^ (nn.val - 8) * 256 := by
              rw [show 256 = 2 ^ 8 by norm_num, ← pow_add, Nat.sub_add_cancel hge']
      · omega
      · omega
      · rw [hmap1, byteNum_append, hlen1, hacc1]
        simp only [List.length_map, byteNum, mul_zero, add_zero]
        have hpow : 2 ^ (8 * (oo.length + 1)) = 2 ^ (8 * oo.length) * 256 := by
          rw [show 8 * (oo.length + 1) = 8 * oo.length + 8 by omega, pow_add]; norm_num
        rw [hpow, ← hval]
        have hdivmod : aa.val % 256 + 256 * (aa.val / 256) = aa.val := by omega
        change byteNum (oo.val.map (·.val)) + 2 ^ (8 * oo.length) * (aa.val % 256) +
            2 ^ (8 * oo.length) * 256 * (aa.val / 256) =
            byteNum (oo.val.map (·.val)) + 2 ^ (8 * oo.length) * aa.val
        have : 2 ^ (8 * oo.length) * (aa.val % 256) + 2 ^ (8 * oo.length) * 256 * (aa.val / 256) =
            2 ^ (8 * oo.length) * aa.val := by
          calc 2 ^ (8 * oo.length) * (aa.val % 256) + 2 ^ (8 * oo.length) * 256 * (aa.val / 256)
              = 2 ^ (8 * oo.length) * (aa.val % 256 + 256 * (aa.val / 256)) := by ring
            _ = 2 ^ (8 * oo.length) * aa.val := by rw [hdivmod]
        omega
    · have hlt' : nn.val < 8 := by have : ¬ 8 ≤ nn.val := hge; omega
      simp only [hge, ite_false, WP.spec_ok]
      exact ⟨hlt', haa, hbits, hval⟩
  · exact ⟨hnb, hacc, hcap, rfl, rfl⟩

/-- Outer loop refinement for extracted `wire.pack23`. -/
@[step]
theorem wire_pack23_loop_spec (v : Slice U32) (hfit : 23 * v.length / 8 ≤ Usize.max)
    (out : alloc.vec.Vec U8) (acc : U64) (nb : U32) (j : Usize)
    (hj : j.val ≤ v.length) (hnb : nb.val < 8) (hacc : acc.val < 2 ^ nb.val)
    (hbits : 8 * out.length + nb.val = 23 * j.val)
    (hval : byteNum (out.val.map (·.val)) + 2 ^ (8 * out.length) * acc.val =
      packNum ((v.val.map (·.val)).take j.val)) :
    wire.pack23_loop0 v out acc nb j ⦃ res =>
      res.val.map (·.val) = Spec.pack23 (v.val.map (·.val)) ∧
      res.length = 23 * v.length / 8 ⦄ := by
  unfold wire.pack23_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U8 × U64 × U32 × Usize) => v.length - p.2.2.2.val)
    (inv := fun (p : alloc.vec.Vec U8 × U64 × U32 × Usize) =>
      p.2.2.2.val ≤ v.length ∧
      p.2.2.1.val < 8 ∧
      p.2.1.val < 2 ^ p.2.2.1.val ∧
      8 * p.1.length + p.2.2.1.val = 23 * p.2.2.2.val ∧
      byteNum (p.1.val.map (·.val)) + 2 ^ (8 * p.1.length) * p.2.1.val =
        packNum ((v.val.map (·.val)).take p.2.2.2.val))
  · rintro ⟨oo, aa, nn, jj⟩ ⟨hjj, hnn, haa, hbt, hvl⟩
    simp only at hjj hnn haa hbt hvl
    simp only [wire.pack23_loop0.body]
    split
    · have hjlt : jj.val < v.length := by scalar_tac
      step
      step
      have hi2 : i2.val = i1.val % 2 ^ 23 := by
        rw [i2_post, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod i1.val 23
      have hi2_lt : i2.val < 2 ^ 23 := by rw [hi2]; exact Nat.mod_lt _ (by norm_num)
      step
      have hi3 : i3.val = i1.val % 2 ^ 23 := by
        rw [i3_post, UScalar.cast_val_eq, hi2]
        simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by omega)
      step
      have hpow_nn : 2 ^ nn.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hi4 : i4.val = (i1.val % 2 ^ 23) * 2 ^ nn.val := by
        rw [i4_post, Nat.shiftLeft_eq, hi3]
        have hlt64 : (i1.val % 2 ^ 23) * 2 ^ nn.val < 2 ^ 64 := by
          have : i1.val % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
          have : (i1.val % 2 ^ 23) * 2 ^ nn.val ≤ (2 ^ 23 - 1) * 2 ^ 7 := Nat.mul_le_mul (by omega) hpow_nn
          omega
        exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt64)
      step
      have hacc1 : acc1.val = aa.val + (i1.val % 2 ^ 23) * 2 ^ nn.val := by
        rw [acc1_post, UScalar.val_or, hi4]
        exact nat_lor_mul_two_pow aa.val (i1.val % 2 ^ 23) nn.val haa
      step
      have hnb1_le : nb1.val ≤ 30 := by omega
      have hacc1_lt : acc1.val < 2 ^ nb1.val := by
        rw [hacc1, nb1_post, pow_add]
        have hm : i1.val % 2 ^ 23 + 1 ≤ 2 ^ 23 := by
          have := Nat.mod_lt i1.val (show 0 < 2 ^ 23 by norm_num); omega
        have : (i1.val % 2 ^ 23 + 1) * 2 ^ nn.val ≤ 2 ^ 23 * 2 ^ nn.val :=
          Nat.mul_le_mul_right _ hm
        calc aa.val + i1.val % 2 ^ 23 * 2 ^ nn.val
            < 2 ^ nn.val + i1.val % 2 ^ 23 * 2 ^ nn.val := Nat.add_lt_add_right haa _
          _ = (i1.val % 2 ^ 23 + 1) * 2 ^ nn.val := by ring
          _ ≤ 2 ^ 23 * 2 ^ nn.val := this
          _ = 2 ^ nn.val * 2 ^ 23 := by ring
      have hcap1 : oo.length + nb1.val / 8 ≤ Usize.max := by
        have h1 : 8 * oo.length + nb1.val = 23 * (jj.val + 1) := by omega
        have h2 : 23 * (jj.val + 1) ≤ 23 * v.length := Nat.mul_le_mul_left 23 hjlt
        omega
      step with wire_pack23_inner_spec oo acc1 nb1 hnb1_le hacc1_lt hcap1
      step
      have htake : (v.val.map (·.val)).take (jj.val + 1) =
          (v.val.map (·.val)).take jj.val ++ [i1.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hjlt)]
        simp [i1_post]
      refine ⟨by scalar_tac, out1_post, out1_post1, by omega, ?_, by scalar_tac⟩
      rw [out1_post3, hacc1, j1_post, htake, packNum_append]
      simp only [List.length_take, List.length_map, Nat.min_eq_left (le_of_lt hjlt),
        packNum, mul_zero, add_zero]
      rw [← hvl, ← hbt, pow_add]
      ring
    · simp only [WP.spec_ok]
      have hjeq : jj.val = v.length := by scalar_tac
      have hlen_oo : oo.length = 23 * v.length / 8 := by omega
      have htake_all : (v.val.map (·.val)).take jj.val = v.val.map (·.val) := by
        rw [List.take_of_length_le (by simp [hjeq])]
      rw [htake_all] at hvl
      have hbytes_lt : ∀ x ∈ oo.val.map (·.val), x < 2 ^ 8 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; scalar_tac
      have hoo_lt : byteNum (oo.val.map (·.val)) < 2 ^ (8 * oo.length) := by
        simpa using byteNum_lt (oo.val.map (·.val)) hbytes_lt
      refine ⟨?_, hlen_oo⟩
      apply List.ext_getElem
      · simp [Spec.pack23, hlen_oo]
      · intro k hk _
        simp only [List.getElem_map, Spec.pack23, List.getElem_range]
        have hk_oo : k < (oo.val.map (·.val)).length := by simpa using hk
        have hget := byteNum_getElem (oo.val.map (·.val)) hbytes_lt k hk_oo
        simp only [List.getElem_map] at hget
        rw [← hget, ← hvl]
        have hk_lt : k < oo.length := by simpa using hk
        have h8k : 8 * (k + 1) ≤ 8 * oo.length := by omega
        have hpow : 2 ^ (8 * oo.length) = 2 ^ (8 * k) * (2 ^ 8 * 2 ^ (8 * oo.length - 8 * k - 8)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hmul : 2 ^ (8 * oo.length) * aa.val =
            2 ^ (8 * k) * (2 ^ 8 * (2 ^ (8 * oo.length - 8 * k - 8) * aa.val)) := by
          rw [hpow]; ring
        rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.add_mul_mod_self_left]
  · exact ⟨hj, hnb, hacc, hbits, hval⟩

/-- Full loop refinement of extracted `wire.pack23` against `Spec.pack23`. -/
@[step]
theorem wire_pack23_spec (v : Slice U32) (hfit : 23 * v.length / 8 ≤ Usize.max) :
    wire.pack23 v ⦃ out =>
      out.val.map (·.val) = Spec.pack23 (v.val.map (·.val)) ∧
      out.length = 23 * v.length / 8 ⦄ := by
  unfold wire.pack23
  exact wire_pack23_loop_spec v hfit (alloc.vec.Vec.new U8) 0#u64 0#u32 0#usize
    (Nat.zero_le _) (by decide) (by decide) (by simp) (by simp [byteNum, packNum])

/-- Inner byte-refill loop refinement for extracted `wire.unpack23`. -/
@[step]
theorem wire_unpack23_inner_spec (b : Slice U8) (count : Usize)
    (hmod : count.val % 8 = 0) (hlen : b.length = packedLen count.val)
    (out : alloc.vec.Vec U32) (hout_lt : out.length < count.val)
    (acc : U64) (nb : U32) (i : Usize)
    (hnb : nb.val < 31) (hacc : acc.val < 2 ^ nb.val)
    (hi : i.val ≤ b.length) (hbits : 8 * i.val = 23 * out.length + nb.val)
    (hval : packNum (out.val.map (·.val)) + 2 ^ (23 * out.length) * acc.val =
      byteNum ((b.val.map (·.val)).take i.val)) :
    wire.unpack23_loop0_loop0 b acc nb i ⦃ res =>
      23 ≤ res.2.1.val ∧
      res.2.1.val < 31 ∧
      res.1.val < 2 ^ res.2.1.val ∧
      res.2.2.val ≤ b.length ∧
      8 * res.2.2.val = 23 * out.length + res.2.1.val ∧
      packNum (out.val.map (·.val)) + 2 ^ (23 * out.length) * res.1.val =
        byteNum ((b.val.map (·.val)).take res.2.2.val) ⦄ := by
  unfold wire.unpack23_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : U64 × U32 × Usize) => 23 - p.2.1.val)
    (inv := fun (p : U64 × U32 × Usize) =>
      p.2.1.val < 31 ∧
      p.1.val < 2 ^ p.2.1.val ∧
      p.2.2.val ≤ b.length ∧
      8 * p.2.2.val = 23 * out.length + p.2.1.val ∧
      packNum (out.val.map (·.val)) + 2 ^ (23 * out.length) * p.1.val =
        byteNum ((b.val.map (·.val)).take p.2.2.val))
  · rintro ⟨aa, nn, ii⟩ ⟨hnn, haa, hii, hbt, hvl⟩
    simp only at hnn haa hii hbt hvl
    simp only [wire.unpack23_loop0_loop0.body]
    by_cases hlt : nn < 23#u32
    · have hlt' : nn.val < 23 := hlt
      simp only [hlt, ite_true]
      have h8b : 8 * b.length = 23 * count.val := by unfold packedLen at hlen; omega
      have hilt : ii.val < b.length := by omega
      step; step
      have hi2 : i2.val = i1.val := by
        rw [i2_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        have : i1.val < 2 ^ 8 := by scalar_tac
        exact Nat.mod_eq_of_lt (by omega)
      step
      have hi3 : i3.val = i1.val * 2 ^ nn.val := by
        rw [i3_post, Nat.shiftLeft_eq, hi2]
        have hi1_lt : i1.val < 2 ^ 8 := by scalar_tac
        have hpow_nn : 2 ^ nn.val ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlt64 : i1.val * 2 ^ nn.val < 2 ^ 64 := by
          have : i1.val * 2 ^ nn.val ≤ (2 ^ 8 - 1) * 2 ^ 22 := Nat.mul_le_mul (by omega) hpow_nn
          omega
        exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt64)
      step
      have hacc1 : acc1.val = aa.val + i1.val * 2 ^ nn.val := by
        rw [acc1_post, UScalar.val_or, hi3]
        exact nat_lor_mul_two_pow aa.val i1.val nn.val haa
      step; step
      have htake : (b.val.map (·.val)).take (ii.val + 1) =
          (b.val.map (·.val)).take ii.val ++ [i1.val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hilt)]
        simp [i1_post]
      refine ⟨by omega, ?_, by omega, by omega, ?_, by omega⟩
      · rw [hacc1, nb1_post, pow_add]
        have hi1_le : i1.val + 1 ≤ 2 ^ 8 := by
          have : i1.val < 2 ^ 8 := by scalar_tac
          omega
        have : (i1.val + 1) * 2 ^ nn.val ≤ 2 ^ 8 * 2 ^ nn.val := Nat.mul_le_mul_right _ hi1_le
        calc aa.val + i1.val * 2 ^ nn.val
            < 2 ^ nn.val + i1.val * 2 ^ nn.val := Nat.add_lt_add_right haa _
          _ = (i1.val + 1) * 2 ^ nn.val := by ring
          _ ≤ 2 ^ 8 * 2 ^ nn.val := this
          _ = 2 ^ nn.val * 2 ^ 8 := by ring
      · rw [i4_post, htake, byteNum_append, hacc1]
        simp only [List.length_take, List.length_map, Nat.min_eq_left (le_of_lt hilt),
          byteNum, mul_zero, add_zero]
        rw [← hvl, hbt, pow_add]
        ring
    · have hge' : 23 ≤ nn.val := by have : ¬ nn.val < 23 := hlt; omega
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨hge', hnn, haa, hii, hbt, hvl⟩
  · exact ⟨hnb, hacc, hi, hbits, hval⟩

/-- Outer loop refinement for extracted `wire.unpack23`. -/
@[step]
theorem wire_unpack23_loop_spec (b : Slice U8) (count : Usize)
    (hmod : count.val % 8 = 0) (hlen : b.length = packedLen count.val)
    (out : alloc.vec.Vec U32) (acc : U64) (nb : U32) (i : Usize)
    (hout_le : out.length ≤ count.val)
    (hnb : nb.val < 8) (hacc : acc.val < 2 ^ nb.val)
    (hi : i.val ≤ b.length) (hbits : 8 * i.val = 23 * out.length + nb.val)
    (hpref : out.val.map (·.val) = (Spec.fields count.val (b.val.map (·.val))).take out.length)
    (hcan : ∀ x ∈ out.val, x.val < checks.Q.val)
    (hval : packNum (out.val.map (·.val)) + 2 ^ (23 * out.length) * acc.val =
      byteNum ((b.val.map (·.val)).take i.val)) :
    wire.unpack23_loop0 b count out acc nb i ⦃ res =>
      res.map (fun v => v.val.map (·.val)) = Spec.unpack23 (b.val.map (·.val)) count.val ∧
      ∀ v, res = some v → v.length = count.val ∧ ∀ x ∈ v.val, x.val < checks.Q.val ⦄ := by
  unfold wire.unpack23_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U32 × U64 × U32 × Usize) => count.val - p.1.length)
    (inv := fun (p : alloc.vec.Vec U32 × U64 × U32 × Usize) =>
      p.1.length ≤ count.val ∧
      p.2.2.1.val < 8 ∧
      p.2.1.val < 2 ^ p.2.2.1.val ∧
      p.2.2.2.val ≤ b.length ∧
      8 * p.2.2.2.val = 23 * p.1.length + p.2.2.1.val ∧
      p.1.val.map (·.val) = (Spec.fields count.val (b.val.map (·.val))).take p.1.length ∧
      (∀ x ∈ p.1.val, x.val < checks.Q.val) ∧
      packNum (p.1.val.map (·.val)) + 2 ^ (23 * p.1.length) * p.2.1.val =
        byteNum ((b.val.map (·.val)).take p.2.2.2.val))
  · rintro ⟨oo, aa, nn, ii⟩ ⟨hole, hnn, haa, hii, hbt, hpr, hcn, hvl⟩
    simp only at hole hnn haa hii hbt hpr hcn hvl
    simp only [wire.unpack23_loop0.body]
    split
    · have holt : oo.length < count.val := by scalar_tac
      step with wire_unpack23_inner_spec b count hmod hlen oo holt aa nn ii (by omega) haa hii hbt hvl
      step; step
      have hi3 : i3.val = acc1.val % 2 ^ 23 := by
        rw [i3_post, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod acc1.val 23
      have hx : x.val = acc1.val % 2 ^ 23 := by
        rw [x_post, UScalar.cast_val_eq, hi3]; simp only [UScalarTy.numBits]
        have : acc1.val % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
        exact Nat.mod_eq_of_lt (by omega)
      -- Connect x.val to the next coefficient in Spec.fields count.val (b.val.map val)
      have hx_field : x.val = byteNum (b.val.map (·.val)) / 2 ^ (23 * oo.length) % 2 ^ 23 := by
        have hsplit : b.val.map (·.val) =
            (b.val.map (·.val)).take i2.val ++ (b.val.map (·.val)).drop i2.val :=
          (List.take_append_drop _ _).symm
        have hb_eq : byteNum (b.val.map (·.val)) =
            byteNum ((b.val.map (·.val)).take i2.val) +
            2 ^ (8 * i2.val) * byteNum ((b.val.map (·.val)).drop i2.val) := by
          conv_lhs => rw [hsplit]
          rw [byteNum_append]
          simp [List.length_take, Nat.min_eq_left acc1_post3]
        have hpow_hi : 2 ^ (8 * i2.val) =
            2 ^ (23 * oo.length) * (2 ^ 23 * 2 ^ (nb1.val - 23)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hpk_lt : packNum (oo.val.map (·.val)) < 2 ^ (23 * oo.length) := by
          simpa using packNum_lt (oo.val.map (·.val))
        have hmul : 2 ^ (23 * oo.length) * acc1.val +
              2 ^ (8 * i2.val) * byteNum ((b.val.map (·.val)).drop i2.val) =
            2 ^ (23 * oo.length) * (acc1.val + 2 ^ 23 * (2 ^ (nb1.val - 23) * byteNum ((b.val.map (·.val)).drop i2.val))) := by
          rw [hpow_hi]; ring
        rw [hb_eq, ← acc1_post5, add_assoc, hmul,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)),
          Nat.div_eq_of_lt hpk_lt, zero_add, Nat.add_mul_mod_self_left, hx]
      by_cases hge : x ≥ checks.Q
      · have hge' : ¬ x.val < q := by
          have : checks.Q.val ≤ x.val := hge
          rw [Q_val] at this; unfold Spec.q; omega
        simp only [hge, ite_true, WP.spec_ok]
        refine ⟨?_, fun _ hc => by cases hc⟩
        unfold Spec.unpack23
        have hok_len : ¬ (count.val % 8 ≠ 0 ∨ (b.val.map (·.val)).length ≠ packedLen count.val) := by
          simp [hmod, hlen]
        have hall_false : (Spec.fields count.val (b.val.map (·.val))).all (fun y => decide (y < q)) = false := by
          rw [List.all_eq_false]
          refine ⟨x.val, ?_, by simp [hge']⟩
          rw [Spec.fields, List.mem_map]
          exact ⟨oo.length, List.mem_range.mpr holt, hx_field.symm⟩
        simp only [hok_len, ite_false, hall_false, Bool.false_eq_true, Option.map_none]
      · have hxltQ : x.val < checks.Q.val := by have : ¬ checks.Q.val ≤ x.val := hge; omega
        simp only [hge, ite_false]
        have hpush_ok : oo.length + 1 ≤ Usize.max := by scalar_tac
        step; step; step
        have hacc2 : acc2.val = acc1.val / 2 ^ 23 := by
          rw [acc2_post, Nat.shiftRight_eq_div_pow]
        have hnb2 : nb2.val = nb1.val - 23 := by scalar_tac
        have hlen1 : out1.length = oo.length + 1 := by simp [out1_post]
        have hmap1 : out1.val.map (·.val) = oo.val.map (·.val) ++ [x.val] := by
          simp [out1_post]
        have htake_f : (Spec.fields count.val (b.val.map (·.val))).take (oo.length + 1) =
            (Spec.fields count.val (b.val.map (·.val))).take oo.length ++ [x.val] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [Spec.fields, holt])]
          simp [Spec.fields, hx_field]
        refine ⟨by omega, by omega, ?_, acc1_post3, by omega, ?_, ?_, ?_, by omega⟩
        · rw [hacc2, hnb2]
          apply (Nat.div_lt_iff_lt_mul (by norm_num)).2
          calc acc1.val < 2 ^ nb1.val := acc1_post2
            _ = 2 ^ (nb1.val - 23) * 2 ^ 23 := by rw [← pow_add, Nat.sub_add_cancel acc1_post]
        · rw [hlen1, hmap1, hpr, htake_f]
        · intro y hy
          rw [out1_post, List.mem_append] at hy
          rcases hy with hy | hy
          · exact hcn y hy
          · simp only [List.mem_singleton] at hy; subst hy; exact hxltQ
        · rw [hmap1, packNum_append, hlen1, hacc2]
          simp only [List.length_map, packNum, mul_zero, add_zero]
          have hx23 : x.val % 2 ^ 23 = x.val := by
            have : x.val < 2 ^ 23 := by rw [Q_val] at hxltQ; omega
            exact Nat.mod_eq_of_lt this
          rw [hx23, show 23 * (oo.length + 1) = 23 * oo.length + 23 by omega, pow_add, ← acc1_post5]
          have hdm : x.val + 2 ^ 23 * (acc1.val / 2 ^ 23) = acc1.val := by
            rw [hx]; exact Nat.mod_add_div acc1.val (2 ^ 23)
          calc packNum (oo.val.map (·.val)) + 2 ^ (23 * oo.length) * x.val +
                2 ^ (23 * oo.length) * 2 ^ 23 * (acc1.val / 2 ^ 23)
              = packNum (oo.val.map (·.val)) + 2 ^ (23 * oo.length) * (x.val + 2 ^ 23 * (acc1.val / 2 ^ 23)) := by ring
            _ = packNum (oo.val.map (·.val)) + 2 ^ (23 * oo.length) * acc1.val := by rw [hdm]
    · simp only [WP.spec_ok]
      have hoeq : oo.length = count.val := by scalar_tac
      have hpr_all : oo.val.map (·.val) = Spec.fields count.val (b.val.map (·.val)) := by
        rw [hpr, hoeq, List.take_of_length_le (by simp [Spec.fields])]
      have hok_len : ¬ (count.val % 8 ≠ 0 ∨ (b.val.map (·.val)).length ≠ packedLen count.val) := by
        simp [hmod, hlen]
      have hall_true : (Spec.fields count.val (b.val.map (·.val))).all (fun y => decide (y < q)) = true := by
        rw [← hpr_all, List.all_eq_true]
        intro y hy
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        have hlt := hcn u hu
        rw [Q_val] at hlt
        simp [Spec.q, hlt]
      refine ⟨?_, fun v hv => by cases hv; exact ⟨hoeq, hcn⟩⟩
      unfold Spec.unpack23
      simp only [hok_len, ite_false, hall_true, ite_true, Option.map_some, hpr_all]
  · exact ⟨hout_le, hnb, hacc, hi, hbits, hpref, hcan, hval⟩

/-- Full loop refinement of extracted `wire.unpack23` against `Spec.unpack23`. -/
@[step]
theorem wire_unpack23_spec (b : Slice U8) (count : Usize)
    (hfit : count.val / 8 * 23 ≤ Usize.max) :
    wire.unpack23 b count ⦃ res =>
      res.map (fun v => v.val.map (·.val)) = Spec.unpack23 (b.val.map (·.val)) count.val ⦄ := by
  by_cases hbad : count.val % 8 ≠ 0 ∨ b.length ≠ packedLen count.val
  · refine WP.spec_mono (wire_unpack23_rejects_bad_len b count hfit hbad) fun res hres => ?_
    rw [hres]; unfold Spec.unpack23
    have hbad' : count.val % 8 ≠ 0 ∨ (b.val.map (·.val)).length ≠ packedLen count.val := by
      simpa using hbad
    simp only [hbad', ite_true, Option.map_none]
  · push Not at hbad
    obtain ⟨hmod, hlen⟩ := hbad
    unfold wire.unpack23
    step
    have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by rw [i_post, hmod]; rfl)
    simp only [bne_iff_ne, ne_eq, hi0, not_true_eq_false, ite_false]
    step
    have hlen_eq : Slice.len b = i2 := UScalar.eq_of_val_eq (by rw [Slice.len_val, i2_post, hlen])
    simp only [bne_iff_ne, ne_eq, hlen_eq, not_true_eq_false, ite_false]
    refine WP.spec_mono (wire_unpack23_loop_spec b count hmod hlen (alloc.vec.Vec.new U32) 0#u64 0#u32 0#usize
      (Nat.zero_le _) (by decide) (by decide) (Nat.zero_le _) (by simp) (by simp)
      (by intro x hx; cases hx) (by simp [packNum, byteNum])) fun res hres => hres.1

/-- **Wire canonicality**: EVERY vector accepted by extracted `wire.unpack23` has exact length
`count` and EVERY decoded coefficient is strictly canonical (`< checks.Q`). -/
theorem wire_unpack23_canonical (b : Slice U8) (count : Usize)
    (hfit : count.val / 8 * 23 ≤ Usize.max) :
    wire.unpack23 b count ⦃ res =>
      ∀ v, res = some v → v.length = count.val ∧ ∀ x ∈ v.val, x.val < checks.Q.val ⦄ := by
  by_cases hbad : count.val % 8 ≠ 0 ∨ b.length ≠ packedLen count.val
  · exact WP.spec_mono (wire_unpack23_rejects_bad_len b count hfit hbad) fun res hres v hv => by
      rw [hres] at hv; cases hv
  · push Not at hbad
    obtain ⟨hmod, hlen⟩ := hbad
    unfold wire.unpack23
    step
    have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by rw [i_post, hmod]; rfl)
    simp only [bne_iff_ne, ne_eq, hi0, not_true_eq_false, ite_false]
    step
    have hlen_eq : Slice.len b = i2 := UScalar.eq_of_val_eq (by rw [Slice.len_val, i2_post, hlen])
    simp only [bne_iff_ne, ne_eq, hlen_eq, not_true_eq_false, ite_false]
    exact WP.spec_mono (wire_unpack23_loop_spec b count hmod hlen (alloc.vec.Vec.new U32) 0#u64 0#u32 0#usize
      (Nat.zero_le _) (by decide) (by decide) (Nat.zero_le _) (by simp) (by simp)
      (by intro x hx; cases hx) (by simp [packNum, byteNum])) fun res hres => hres.2

/-- **Wire codec roundtrip**: packing any canonical coefficient slice (`v.length % 8 = 0` and every
entry `< checks.Q`) with extracted `wire.pack23` and decoding with extracted `wire.unpack23`
ALWAYS succeeds and recovers the EXACT input coefficient array. -/
theorem wire_unpack23_pack23_roundtrip (v : Slice U32)
    (hmod : v.length % 8 = 0)
    (hfit : packedLen v.length ≤ Usize.max)
    (hcan : ∀ x ∈ v.val, x.val < checks.Q.val) :
    wire.pack23 v ⦃ packed =>
      wire.unpack23 packed.slice (Slice.len v) ⦃ res =>
        ∃ out, res = some out ∧ out.val = v.val ⦄ ⦄ := by
  have hfit' : 23 * v.length / 8 ≤ Usize.max := by
    unfold packedLen at hfit; omega
  refine WP.spec_mono (wire_pack23_spec v hfit') fun packed ⟨hpack, hplen⟩ => ?_
  have hfit_len : (Slice.len v).val / 8 * 23 ≤ Usize.max := by
    simpa [Slice.len_val, packedLen] using hfit
  refine WP.spec_mono (wire_unpack23_spec packed.slice (Slice.len v) hfit_len) fun res hres => ?_
  have h23 : ∀ x ∈ v.val.map (·.val), x < 2 ^ 23 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have := hcan u hu; rw [Q_val] at this; omega
  have hq_all : ∀ x ∈ v.val.map (·.val), x < q := by
    intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have := hcan u hu; rw [Q_val] at this; exact this
  have hfields : Spec.fields v.length (packed.slice.val.map (·.val)) = v.val.map (·.val) := by
    have hpeq : packed.slice.val.map (·.val) = Spec.pack23 (v.val.map (·.val)) := hpack
    rw [hpeq]
    simpa using fields_pack23 (v.val.map (·.val)) (by simpa using hmod) h23
  have hspec_some : Spec.unpack23 (packed.slice.val.map (·.val)) (Slice.len v).val =
      some (v.val.map (·.val)) := by
    unfold Spec.unpack23
    have hlen_ok : ¬ ((Slice.len v).val % 8 ≠ 0 ∨ (packed.slice.val.map (·.val)).length ≠ packedLen (Slice.len v).val) := by
      rw [Slice.len_val, List.length_map, packedLen]
      have hplen' : packed.slice.val.length = v.length / 8 * 23 := by
        change packed.length = v.length / 8 * 23; omega
      simp [hmod, hplen']
    have hall : (Spec.fields (Slice.len v).val (packed.slice.val.map (·.val))).all (fun x => decide (x < q)) = true := by
      rw [Slice.len_val, hfields, List.all_eq_true]
      intro x hx; simp [hq_all x hx]
    simp only [hlen_ok, ite_false, hall, ite_true]
    rw [Slice.len_val, hfields]
  rw [hspec_some] at hres
  cases res with
  | none => cases hres
  | some out =>
    simp only [Option.map_some, Option.some.injEq] at hres
    refine ⟨out, rfl, ?_⟩
    have hlen_out : out.val.length = v.val.length := by
      have := congrArg List.length hres; simpa using this
    apply List.ext_getElem hlen_out
    intro k hk _
    have hk1 : k < (out.val.map (·.val)).length := by simpa using hk
    have hk2 : k < (v.val.map (·.val)).length := by simpa [hlen_out] using hk
    have hget : (out.val.map (·.val))[k]'hk1 = (v.val.map (·.val))[k]'hk2 := by
      have h := congrArg (fun l => l[k]?) hres
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at h
      exact Option.some.inj h
    simp only [List.getElem_map] at hget
    exact UScalar.eq_of_val_eq hget

/-- **Wire canonical encoding uniqueness (anti-malleability)**: for ANY byte slice accepted by
extracted `wire.unpack23 b count`, re-packing the decoded vector via extracted `wire.pack23`
recovers the EXACT input byte slice `b`. No two distinct wire encodings decode to the same vector. -/
theorem wire_pack23_unpack23_roundtrip (b : Slice U8) (count : Usize)
    (hfit : count.val / 8 * 23 ≤ Usize.max) :
    wire.unpack23 b count ⦃ res =>
      ∀ out, res = some out →
        wire.pack23 out.slice ⦃ packed => packed.val = b.val ⦄ ⦄ := by
  by_cases hbad : count.val % 8 ≠ 0 ∨ b.length ≠ packedLen count.val
  · exact WP.spec_mono (wire_unpack23_rejects_bad_len b count hfit hbad) fun res hres out hout => by
      rw [hres] at hout; cases hout
  · push Not at hbad
    obtain ⟨hmod, hlen⟩ := hbad
    refine WP.spec_mono (wire_unpack23_spec b count hfit) fun res hres out hout => ?_
    rw [hout] at hres
    simp only [Option.map_some] at hres
    unfold Spec.unpack23 at hres
    have hok_len : ¬ (count.val % 8 ≠ 0 ∨ (b.val.map (·.val)).length ≠ packedLen count.val) := by
      simp [hmod, hlen]
    simp only [hok_len, ite_false] at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      have hout_len : out.slice.length = count.val := by
        have := congrArg List.length hres
        simp [Spec.fields] at this
        exact this
      have hfit' : 23 * out.slice.length / 8 ≤ Usize.max := by
        rw [hout_len]; omega
      refine WP.spec_mono (wire_pack23_spec out.slice hfit') fun packed ⟨hpack, _⟩ => ?_
      have hb_lt : ∀ x ∈ b.val.map (·.val), x < 2 ^ 8 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; scalar_tac
      have hmap_eq : packed.val.map (·.val) = b.val.map (·.val) := by
        rw [hpack]
        change Spec.pack23 (out.val.map (·.val)) = b.val.map (·.val)
        rw [hres]
        exact pack23_fields count.val (b.val.map (·.val)) hmod (by simpa using hlen) hb_lt
      have hlen_p : packed.val.length = b.val.length := by
        have := congrArg List.length hmap_eq; simpa using this
      apply List.ext_getElem hlen_p
      intro k hk _
      have hk1 : k < (packed.val.map (·.val)).length := by simpa using hk
      have hk2 : k < (b.val.map (·.val)).length := by simpa [hlen_p] using hk
      have hget : (packed.val.map (·.val))[k]'hk1 = (b.val.map (·.val))[k]'hk2 := by
        have h := congrArg (fun l => l[k]?) hmap_eq
        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at h
        exact Option.some.inj h
      simp only [List.getElem_map] at hget
      exact UScalar.eq_of_val_eq hget
    · cases hres

/-! ## 7. DKG State Machine (`core/src/dkg_fsm.rs`) -/

def dkgPhaseRank : dkg_fsm.DkgPhase → ℕ
  | .Init => 0
  | .RhoCommitted => 1
  | .RhoRevealed => 2
  | .SubsetSeedsCommitted => 3
  | .SubsetSeedsRevealed => 4
  | .TRevealed => 5
  | .Completed => 6

/-- Extracted `dkg_fsm.dkg_subset_size_ok` holds iff `2 ≤ N ≤ 16 ∧ 1 ≤ T < N`,
guaranteeing every share subset `I` has size `|I| = N - T + 1 ≥ 2`. -/
@[step]
theorem dkg_subset_size_ok_iff (n t : U32) :
    dkg_fsm.dkg_subset_size_ok n t ⦃ b =>
      b = true ↔ (2 ≤ n.val ∧ n.val ≤ 16 ∧ 1 ≤ t.val ∧ t.val < n.val ∧ 2 ≤ n.val - t.val + 1) ⦄ := by
  unfold dkg_fsm.dkg_subset_size_ok
  split_ifs <;> simp_all [UScalar.le_equiv, UScalar.lt_equiv] <;> omega

/-- **DKG unverified key-injection impossibility**: Extracted `dkg_fsm.dkg_new` ALWAYS rejects singleton (`N < 2`) and
N-of-N (`T = N`) DKG without a trusted dealer or ZKPoK! -/
theorem dkg_rejects_singleton_and_n_of_n (level n t : U32)
    (hbad : n.val < 2 ∨ t.val = n.val) :
    dkg_fsm.dkg_new level n t ⦃ r => r = none ⦄ := by
  unfold dkg_fsm.dkg_new
  have hsub : dkg_fsm.dkg_subset_size_ok n t ⦃ b => b = false ⦄ :=
    WP.spec_mono (dkg_subset_size_ok_iff n t) fun b hb => by
      cases hbv : b
      · rfl
      · exfalso; have := hb.mp hbv; omega
  unfold dkg_fsm.dkg_level_ok
  split_ifs
  · simp only [bind_ok, ite_true]
    step with hsub
    simp [b1_post]
  · simp only [bind_ok, ite_true]
    step with hsub
    simp [b1_post]
  · simp only [bind_ok, ite_true]
    step with hsub
    simp [b1_post]
  · simp

/-- **DKG echo-agreement impossibility**: Extracted `dkg_fsm.dkg_advance_echo_verify` CANNOT complete without
BOTH `pk_ok = true` AND `t0_ok = true` (enforcing `t0` echo agreement!). -/
theorem dkg_echo_requires_pk_and_t0 (st : dkg_fsm.DkgState) (pk_ok t0_ok : Bool) :
    dkg_fsm.dkg_advance_echo_verify st pk_ok t0_ok ⦃ res =>
      (∃ st', res = some st' ∧ st'.phase = .Completed ∧
        st'.level = st.level ∧ st'.n = st.n ∧ st'.t = st.t ∧
        dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1) ↔
      (st.phase = .TRevealed ∧ pk_ok = true ∧ t0_ok = true) ⦄ := by
  unfold dkg_fsm.dkg_advance_echo_verify
  cases hph : st.phase <;> cases pk_ok <;> cases t0_ok <;> simp [dkgPhaseRank]

/-- Every extracted DKG round transition strictly increments `dkgPhaseRank`
and preserves `(level, n, t)`. -/
theorem dkg_strict_phase_progression (st : dkg_fsm.DkgState) (count : U32) (flag1 flag2 : Bool) :
    (dkg_fsm.dkg_advance_rho_cmt st count ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) ∧
    (dkg_fsm.dkg_advance_rho_reveal st flag1 ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) ∧
    (dkg_fsm.dkg_advance_subset_seed_cmt st flag1 ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) ∧
    (dkg_fsm.dkg_advance_subset_seed_reveal st flag1 ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) ∧
    (dkg_fsm.dkg_advance_t_reveal st flag1 ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) ∧
    (dkg_fsm.dkg_advance_echo_verify st flag1 flag2 ⦃ res => ∀ st', res = some st' →
      dkgPhaseRank st'.phase = dkgPhaseRank st.phase + 1 ∧ st'.n = st.n ∧ st'.t = st.t ⦄) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dkg_fsm.dkg_advance_rho_cmt
    cases hph : st.phase <;> simp [dkgPhaseRank]
    split_ifs <;> simp [dkgPhaseRank]
  · unfold dkg_fsm.dkg_advance_rho_reveal
    cases hph : st.phase <;> cases flag1 <;> simp [dkgPhaseRank]
  · unfold dkg_fsm.dkg_advance_subset_seed_cmt
    cases hph : st.phase <;> cases flag1 <;> simp [dkgPhaseRank]
  · unfold dkg_fsm.dkg_advance_subset_seed_reveal
    cases hph : st.phase <;> cases flag1 <;> simp [dkgPhaseRank]
  · unfold dkg_fsm.dkg_advance_t_reveal
    cases hph : st.phase <;> cases flag1 <;> simp [dkgPhaseRank]
  · unfold dkg_fsm.dkg_advance_echo_verify
    cases hph : st.phase <;> cases flag1 <;> cases flag2 <;> simp [dkgPhaseRank]

/-! ## 8. O(1) Monotonic Epoch Guard FSM (`core/src/epoch_fsm.rs`) -/

def EpochInv (st : epoch_fsm.EpochState) : Prop :=
  st.spent_epoch.val ≤ st.epoch.val ∧
  st.epoch.val ≤ st.max_epochs.val ∧
  st.max_epochs.val ≤ epoch_fsm.MAX_Q_SIGN.val ∧
  (st.active = true → st.spent_epoch.val < st.epoch.val)

theorem MAX_Q_SIGN_val : epoch_fsm.MAX_Q_SIGN.val = Spec.MAX_Q_SIGN := by
  simp [epoch_fsm.MAX_Q_SIGN, Spec.MAX_Q_SIGN]

/-- Extracted `epoch_fsm.epoch_state_valid` (invoked on every disk deserialization in `src/epoch.rs`)
holds iff `1 ≤ st.max_epochs ∧ EpochInv st`. -/
@[step]
theorem epoch_state_valid_iff_inv (st : epoch_fsm.EpochState) :
    epoch_fsm.epoch_state_valid st ⦃ b =>
      b = true ↔ (1 ≤ st.max_epochs.val ∧ EpochInv st) ⦄ := by
  unfold epoch_fsm.epoch_state_valid EpochInv
  by_cases h1 : st.max_epochs < 1#u64
  · have : st.max_epochs.val < 1 := h1; simp [h1]; omega
  · have : 1 ≤ st.max_epochs.val := by have : ¬ st.max_epochs.val < 1 := h1; omega
    simp only [h1, ite_false]
    by_cases h2 : st.max_epochs > epoch_fsm.MAX_Q_SIGN
    · have : epoch_fsm.MAX_Q_SIGN.val < st.max_epochs.val := h2; simp [h2]; omega
    · have : st.max_epochs.val ≤ epoch_fsm.MAX_Q_SIGN.val := by
        have : ¬ epoch_fsm.MAX_Q_SIGN.val < st.max_epochs.val := h2; omega
      simp only [h2, ite_false]
      by_cases h3 : st.spent_epoch > st.epoch
      · have : st.epoch.val < st.spent_epoch.val := h3; simp [h3]; omega
      · have : st.spent_epoch.val ≤ st.epoch.val := by
          have : ¬ st.epoch.val < st.spent_epoch.val := h3; omega
        simp only [h3, ite_false]
        by_cases h4 : st.epoch > st.max_epochs
        · have : st.max_epochs.val < st.epoch.val := h4; simp [h4]; omega
        · have : st.epoch.val ≤ st.max_epochs.val := by
            have : ¬ st.max_epochs.val < st.epoch.val := h4; omega
          simp only [h4, ite_false]
          cases ha : st.active
          · simp [this, ‹1 ≤ st.max_epochs.val›, ‹st.max_epochs.val ≤ epoch_fsm.MAX_Q_SIGN.val›,
              ‹st.spent_epoch.val ≤ st.epoch.val›]
          · simp only [ite_true]
            by_cases h5 : st.spent_epoch ≥ st.epoch
            · have : st.epoch.val ≤ st.spent_epoch.val := h5; simp [h5]; omega
            · have : st.spent_epoch.val < st.epoch.val := by
                have : ¬ st.epoch.val ≤ st.spent_epoch.val := h5; omega
              simp [h5, this, ‹1 ≤ st.max_epochs.val›, ‹st.max_epochs.val ≤ epoch_fsm.MAX_Q_SIGN.val›,
                ‹st.spent_epoch.val ≤ st.epoch.val›, ‹st.epoch.val ≤ st.max_epochs.val›]

/-- Extracted `epoch_fsm.epoch_new` establishes `EpochInv` iff `1 ≤ max_epochs ≤ epoch_fsm.MAX_Q_SIGN`. -/
theorem epoch_new_establishes_inv (max_epochs : U64) :
    epoch_fsm.epoch_new max_epochs ⦃ res =>
      (∀ st, res = some st → EpochInv st ∧ st.epoch.val = 0 ∧ st.halted = false) ∧
      (res = none ↔ max_epochs.val < 1 ∨ epoch_fsm.MAX_Q_SIGN.val < max_epochs.val) ⦄ := by
  unfold epoch_fsm.epoch_new
  by_cases h1 : max_epochs < 1#u64
  · have h1' : max_epochs.val < 1 := h1
    simp [h1, h1']
  · have h1' : ¬ max_epochs.val < 1 := h1
    simp only [h1, ite_false]
    by_cases h2 : max_epochs > epoch_fsm.MAX_Q_SIGN
    · have h2' : epoch_fsm.MAX_Q_SIGN.val < max_epochs.val := h2
      simp [h2, h2']
    · have h2' : max_epochs.val ≤ epoch_fsm.MAX_Q_SIGN.val := by
        have : ¬ epoch_fsm.MAX_Q_SIGN.val < max_epochs.val := h2; omega
      simp only [h2, ite_false, WP.spec_ok]
      refine ⟨?_, ?_⟩
      · intro st h; cases h; refine ⟨⟨by simp, by simp, h2', by simp⟩, rfl, rfl⟩
      · constructor <;> intro hc
        · cases hc
        · omega

/-- Extracted `epoch_fsm.begin_attempt` strictly increases `epoch`,
enforces the `Q_Sign` lifetime cap, enforces the active fence, and preserves `EpochInv`. -/
theorem epoch_begin_strictly_monotonic_and_capped (st : epoch_fsm.EpochState) (hinv : EpochInv st) :
    epoch_fsm.begin_attempt st ⦃ res =>
      (∀ st', res = some st' →
        st'.epoch.val = st.epoch.val + 1 ∧
        st.epoch.val < st'.epoch.val ∧
        st'.active = true ∧
        st'.halted = false ∧
        EpochInv st') ∧
      (res = none ↔ st.halted = true ∨ st.active = true ∨ st.max_epochs.val ≤ st.epoch.val) ⦄ := by
  unfold epoch_fsm.begin_attempt
  obtain ⟨hsp, hle, hcap, hact⟩ := hinv
  cases hh : st.halted
  · simp only [Bool.false_eq_true, ite_false]
    cases ha : st.active
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hge : st.epoch ≥ st.max_epochs
      · have hge' : st.max_epochs.val ≤ st.epoch.val := hge
        simp [hge, hge']
      · have hlt : st.epoch.val < st.max_epochs.val := by
          have : ¬ st.max_epochs.val ≤ st.epoch.val := hge; omega
        simp only [hge, ite_false]
        have hsum : st.epoch.val + 1 ≤ U64.max := by
          have hM := MAX_Q_SIGN_val
          have : Spec.MAX_Q_SIGN = 1073741824 := rfl
          have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
          omega
        step
        refine ⟨?_, ?_⟩
        · intro st' heq; cases heq
          simp only [EpochInv]
          refine ⟨i_post, by omega, trivial, trivial, ⟨by omega, by omega, hcap, fun _ => by omega⟩⟩
        · constructor <;> intro hc
          · cases hc
          · rcases hc with h | h | h <;> simp_all <;> omega
    · simp
  · simp

/-- Extracted `epoch_fsm.consume_attempt` enforces single-use epoch consumption
(anti-rollback) and any replay of the same epoch ALWAYS fails (`none`). -/
theorem epoch_consume_anti_rollback (st : epoch_fsm.EpochState) (e : U64) (hinv : EpochInv st) :
    epoch_fsm.consume_attempt st e ⦃ res =>
      ∀ st', res = some st' →
        st'.spent_epoch = e ∧
        st'.epoch = st.epoch ∧
        st'.active = false ∧
        EpochInv st' ∧
        (epoch_fsm.consume_attempt st' e ⦃ r2 => r2 = none ⦄) ⦄ := by
  unfold epoch_fsm.consume_attempt
  obtain ⟨hsp, hle, hcap, hact⟩ := hinv
  cases hh : st.halted
  · cases ha : st.active
    · simp
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases he0 : e = 0#u64
      · simp [he0]
      · simp only [he0, ite_false]
        by_cases hne : st.epoch ≠ e
        · simp [bne_iff_ne, hne]
        · have heq : st.epoch = e := Classical.not_not.mp hne
          simp only [bne_iff_ne, ne_eq, heq, not_true_eq_false, ite_false]
          by_cases hge : st.spent_epoch ≥ e
          · simp [hge]
          · simp only [hge, ite_false, WP.spec_ok]
            intro st' hst; cases hst
            simp only [EpochInv]
            refine ⟨trivial, trivial, trivial, ⟨le_rfl, by rw [← heq]; exact hle, hcap, by simp⟩, ?_⟩
            simp [hh]
  · simp

/-- Extracted `epoch_fsm.halt_state` is irreversible: after halting,
NEITHER `begin_attempt` NOR `consume_attempt` can EVER succeed. -/
theorem epoch_halt_irreversible (st : epoch_fsm.EpochState) (e : U64) :
    epoch_fsm.halt_state st ⦃ st' =>
      st'.halted = true ∧
      (epoch_fsm.begin_attempt st' ⦃ r => r = none ⦄) ∧
      (epoch_fsm.consume_attempt st' e ⦃ r => r = none ⦄) ⦄ := by
  unfold epoch_fsm.halt_state
  simp only [WP.spec_ok]
  refine ⟨trivial, ?_, ?_⟩
  · unfold epoch_fsm.begin_attempt; simp
  · unfold epoch_fsm.consume_attempt; simp

/-- One valid state transition of the extracted `epoch_fsm` state machine. -/
inductive EpochStep : epoch_fsm.EpochState → epoch_fsm.EpochState → Prop where
  | begin {s s' : epoch_fsm.EpochState} :
      epoch_fsm.begin_attempt s ⦃ r => r = some s' ⦄ → EpochStep s s'
  | consume {s s' : epoch_fsm.EpochState} (e : U64) :
      epoch_fsm.consume_attempt s e ⦃ r => r = some s' ⦄ → EpochStep s s'
  | halt {s s' : epoch_fsm.EpochState} :
      epoch_fsm.halt_state s ⦃ r => r = s' ⦄ → EpochStep s s'

/-- Multi-step reachability along valid extracted `epoch_fsm` transitions. -/
abbrev EpochReach : epoch_fsm.EpochState → epoch_fsm.EpochState → Prop :=
  Relation.ReflTransGen EpochStep

private theorem epoch_consume_some_props (s s' : epoch_fsm.EpochState) (e : U64)
    (h : epoch_fsm.consume_attempt s e ⦃ r => r = some s' ⦄) :
    s.spent_epoch.val < e.val ∧ s'.spent_epoch = e := by
  unfold epoch_fsm.consume_attempt at h
  cases hh : s.halted <;> simp only [hh] at h
  · cases ha : s.active <;> simp only [ha, Bool.false_eq_true, ite_false, ite_true] at h
    · simp only [WP.spec_ok] at h; cases h
    · by_cases he0 : e = 0#u64
      · simp [he0] at h
      · simp only [he0, ite_false] at h
        by_cases hne : s.epoch ≠ e
        · simp [bne_iff_ne, hne] at h
        · have heq : s.epoch = e := Classical.not_not.mp hne
          simp only [bne_iff_ne, ne_eq, heq, not_true_eq_false, ite_false] at h
          by_cases hge : s.spent_epoch ≥ e
          · simp [hge] at h
          · simp only [hge, ite_false, WP.spec_ok, Option.some.injEq] at h
            subst h
            have hlt : s.spent_epoch.val < e.val := by
              have : ¬ e.val ≤ s.spent_epoch.val := hge; omega
            exact ⟨hlt, rfl⟩
  · simp at h

private theorem epoch_begin_preserves_spent (s s' : epoch_fsm.EpochState)
    (hb : epoch_fsm.begin_attempt s ⦃ r => r = some s' ⦄) :
    s'.spent_epoch = s.spent_epoch := by
  have hspec : epoch_fsm.begin_attempt s ⦃ r => ∀ t, r = some t → t.spent_epoch = s.spent_epoch ⦄ := by
    unfold epoch_fsm.begin_attempt
    cases hh : s.halted
    · simp only [Bool.false_eq_true, ite_false]
      cases ha : s.active
      · simp only [Bool.false_eq_true, ite_false]
        by_cases hge : s.epoch ≥ s.max_epochs
        · simp [hge]
        · have hlt : s.epoch.val < s.max_epochs.val := by
            have : ¬ s.max_epochs.val ≤ s.epoch.val := hge; omega
          have hsum : s.epoch.val + 1 ≤ U64.max := by
            have hmb := s.max_epochs.hBounds
            simp [U64.max, U64.numBits] at hmb ⊢
            omega
          simp only [hge, ite_false]
          step
          intro t ht; cases ht; rfl
      · simp
    · simp
  obtain ⟨_, h1, h2⟩ := WP.spec_exists (WP.spec_and hb hspec)
  exact h2 s' h1

private theorem epoch_step_spent_mono {s₁ s₂ : epoch_fsm.EpochState} (h : EpochStep s₁ s₂) :
    s₁.spent_epoch.val ≤ s₂.spent_epoch.val := by
  cases h with
  | begin hb =>
    rw [epoch_begin_preserves_spent _ _ hb]
  | consume e hc =>
    obtain ⟨hlt, hsp⟩ := epoch_consume_some_props _ _ e hc
    rw [hsp]; exact le_of_lt hlt
  | halt hh =>
    unfold epoch_fsm.halt_state at hh
    simp only [WP.spec_ok] at hh
    subst hh; exact le_rfl

/-- Across any sequence of valid extracted `epoch_fsm` transitions, `spent_epoch` never decreases. -/
theorem epoch_reach_spent_mono {s₁ s₂ : epoch_fsm.EpochState} (h : EpochReach s₁ s₂) :
    s₁.spent_epoch.val ≤ s₂.spent_epoch.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (epoch_step_spent_mono hstep)

/-- **Nonce-Reuse / State-Rollback Key-Recovery Impossibility (Replay & Earlier-Epoch Rejection)**:
Once extracted `epoch_fsm.consume_attempt st₁ e₁` succeeds with `some st₁'`, in ANY subsequent
reachable state `st₂` (`EpochReach st₁' st₂`), attempting to consume `e₁` OR ANY earlier epoch
`e₂ ≤ e₁` ALWAYS fails (`none`). -/
theorem epoch_consume_rejects_replay_and_earlier
    (st₁ st₁' st₂ : epoch_fsm.EpochState) (e₁ e₂ : U64)
    (hc1 : epoch_fsm.consume_attempt st₁ e₁ ⦃ r => r = some st₁' ⦄)
    (hreach : EpochReach st₁' st₂)
    (hle : e₂.val ≤ e₁.val) :
    epoch_fsm.consume_attempt st₂ e₂ ⦃ r => r = none ⦄ := by
  have hsp1 : st₁'.spent_epoch = e₁ := (epoch_consume_some_props st₁ st₁' e₁ hc1).2
  have hmono : e₁.val ≤ st₂.spent_epoch.val := by
    rw [← hsp1]; exact epoch_reach_spent_mono hreach
  have hge : st₂.spent_epoch ≥ e₂ := show e₂.val ≤ st₂.spent_epoch.val by omega
  unfold epoch_fsm.consume_attempt
  split_ifs <;> simp [hge]

/-- **Nonce-Reuse Key-Recovery Impossibility (No Two Consumes Accept the Same Epoch)**:
Directly on extracted `epoch_fsm.consume_attempt`, two successful `consume_attempt` transitions
along ANY valid execution trace can NEVER accept the same `epoch_id` (in fact `e₁.val < e₂.val`,
hence `e₁ ≠ e₂`). -/
theorem epoch_no_two_consumes_same_epoch
    (st₁ st₁' st₂ st₂' : epoch_fsm.EpochState) (e₁ e₂ : U64)
    (hc1 : epoch_fsm.consume_attempt st₁ e₁ ⦃ r => r = some st₁' ⦄)
    (hreach : EpochReach st₁' st₂)
    (hc2 : epoch_fsm.consume_attempt st₂ e₂ ⦃ r => r = some st₂' ⦄) :
    e₁.val < e₂.val ∧ e₁ ≠ e₂ := by
  have hsp1 : st₁'.spent_epoch = e₁ := (epoch_consume_some_props st₁ st₁' e₁ hc1).2
  have hmono : e₁.val ≤ st₂.spent_epoch.val := by
    rw [← hsp1]; exact epoch_reach_spent_mono hreach
  have hlt2 : st₂.spent_epoch.val < e₂.val := (epoch_consume_some_props st₂ st₂' e₂ hc2).1
  have hlt : e₁.val < e₂.val := lt_of_le_of_lt hmono hlt2
  exact ⟨hlt, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

/-! ## 9. Parameters, Fixed-Point `ln(M)`, & Separate-`(k, l, n)` Weak AD-Binding -/

/-- Extracted `params.valid_sigma` holds iff `2 ≤ sigma < params.MAX_SIGMA`. -/
@[step]
theorem params_valid_sigma_iff (σ : U64) :
    params.valid_sigma σ ⦃ b => b = true ↔ (2 ≤ σ.val ∧ σ.val < params.MAX_SIGMA.val) ⦄ := by
  unfold params.valid_sigma
  split_ifs <;> simp_all [UScalar.le_equiv, UScalar.lt_equiv] <;> omega

/-- Extracted `params.ad_verify_norm_sq_ok` checks the exact `k`-part bound using `sigma1`
for ALL `sq : U128` (overflow-safe across the entire `u128` range). -/
@[step]
theorem params_ad_verify_norm_sq_ok_spec (sq : U128) (sigma1 : U64) (t k : U32)
    (hs1 : sigma1.val < params.MAX_SIGMA.val) (ht : t.val ≤ 16) (hk : k.val ≤ 16) :
    params.ad_verify_norm_sq_ok sq sigma1 t k ⦃ b =>
      b = decide (sq.val * 10000 ≤ 2809 * sigma1.val * sigma1.val * t.val * k.val * 256) ⦄ := by
  unfold params.ad_verify_norm_sq_ok
  have hM : params.MAX_SIGMA.val = 1048576 := by simp [params.MAX_SIGMA]
  have hs1' : sigma1.val < 1048576 := by omega
  by_cases hbig : sq > 1000000000000000000000000000000#u128
  · have hbig' : 1000000000000000000000000000000 < sq.val := hbig
    simp only [hbig, ite_true, WP.spec_ok]
    have hrhs_le : 2809 * sigma1.val * sigma1.val * t.val * k.val * 256 ≤
        2809 * 1048576 * 1048576 * 16 * 16 * 256 := by
      have h1 : sigma1.val * sigma1.val ≤ 1048576 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : t.val * k.val ≤ 16 * 16 := Nat.mul_le_mul ht hk
      nlinarith
    have hnot : ¬ (sq.val * 10000 ≤ 2809 * sigma1.val * sigma1.val * t.val * k.val * 256) := by omega
    simp [hnot]
  · have hsq : sq.val ≤ 1000000000000000000000000000000 := by
      have : ¬ 1000000000000000000000000000000 < sq.val := hbig; omega
    simp only [hbig, ite_false]
    have hmax128 : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    step
    have hsp : sp.val = sigma1.val := by
      rw [sp_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    have hsp_lt : sp.val < 1048576 := by omega
    step; all_goals try (rw [hmax128]; nlinarith)
    have hi_le : i.val ≤ 2809 * 1048576 := by rw [i_post]; nlinarith
    step; all_goals try (rw [hmax128]; nlinarith)
    have hi1_le : i1.val ≤ 2809 * 1048576 * 1048576 := by rw [i1_post]; nlinarith
    step
    have hi2 : i2.val = t.val := by
      rw [i2_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    have hi2_le : i2.val ≤ 16 := by omega
    step; all_goals try (rw [hmax128]; nlinarith)
    have hi3_le : i3.val ≤ 2809 * 1048576 * 1048576 * 16 := by rw [i3_post]; nlinarith
    step
    have hi4 : i4.val = k.val := by
      rw [i4_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
    have hi4_le : i4.val ≤ 16 := by omega
    step; all_goals try (rw [hmax128]; nlinarith)
    have hi5_le : i5.val ≤ 2809 * 1048576 * 1048576 * 16 * 16 := by rw [i5_post]; nlinarith
    step; all_goals try (rw [hmax128]; nlinarith)
    step; all_goals try (rw [hmax128]; omega)
    simp only [UScalar.le_equiv, i6_post, rhs_post, i5_post, i3_post, i1_post, i_post, hsp, hi2, hi4]

/-- Extracted `params.LN_M_65_2_2` equals exact `LN2_Q64` (`M = 2.00`). -/
theorem params_ln_m_65_2_2_eq_ln2 : params.LN_M_65_2_2 = fixed.LN2_Q64 := by
  simp [params.LN_M_65_2_2, fixed.LN2_Q64]

private theorem exp_approx_of_half (x M : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hlo : M - 1e-5 < (∑ i ∈ Finset.range 9, (x / 2) ^ i / (i.factorial : ℝ) -
      (x / 2) ^ 9 * ((9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9))) ^ 2)
    (hlo_pos : 0 ≤ ∑ i ∈ Finset.range 9, (x / 2) ^ i / (i.factorial : ℝ) -
      (x / 2) ^ 9 * ((9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9)))
    (hhi : (∑ i ∈ Finset.range 9, (x / 2) ^ i / (i.factorial : ℝ) +
      (x / 2) ^ 9 * ((9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9))) ^ 2 < M + 1e-5) :
    |Real.exp x - M| < 1e-5 := by
  have habs : |x / 2| = x / 2 := abs_of_nonneg (by linarith)
  have hy_abs : |x / 2| ≤ 1 := by rw [habs]; linarith
  have hb := Real.exp_bound hy_abs (n := 9) (by norm_num)
  rw [habs] at hb
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.1 hb
  have h1 : ∑ i ∈ Finset.range 9, (x / 2) ^ i / (i.factorial : ℝ) -
      (x / 2) ^ 9 * ((9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9)) ≤ Real.exp (x / 2) := by
    push_cast at hb_lo; linarith
  have h2 : Real.exp (x / 2) ≤ ∑ i ∈ Finset.range 9, (x / 2) ^ i / (i.factorial : ℝ) +
      (x / 2) ^ 9 * ((9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9)) := by
    push_cast at hb_hi; linarith
  have hexp_sq : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_nn : 0 ≤ Real.exp (x / 2) := (Real.exp_pos _).le
  have hsq_lo := pow_le_pow_left₀ hlo_pos h1 2
  have hsq_hi := pow_le_pow_left₀ hexp_nn h2 2
  rw [hexp_sq, abs_lt]
  constructor <;> linarith

/-- Extracted integer constant `params.LN_M_65_2_2` (`M = 2.00`) matches `Real.log 2`
to within `10^-9` with zero floating-point `f64::ln()`. -/
theorem params_ln_m_65_2_2_approx_log2 :
    |(params.LN_M_65_2_2.val : ℝ) / (2 : ℝ) ^ 64 - Real.log 2| < (1 : ℝ) / 10 ^ 9 := by
  have hnat : params.LN_M_65_2_2.val = 12786308645202655659 := by simp [params.LN_M_65_2_2]
  have hval : (params.LN_M_65_2_2.val : ℝ) = 12786308645202655659 := by rw [hnat]; norm_num
  have hgt : (6931471803 : ℝ) / 10 ^ 10 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; exact this
  have hlt : Real.log 2 < (6931471808 : ℝ) / 10 ^ 10 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; exact this
  rw [hval, abs_lt]
  have hlo : (6931471805 : ℝ) / 10 ^ 10 < (12786308645202655659 : ℝ) / (2 : ℝ) ^ 64 := by norm_num
  have hhi : (12786308645202655659 : ℝ) / (2 : ℝ) ^ 64 < (6931471806 : ℝ) / 10 ^ 10 := by norm_num
  constructor
  · have h1 : -((1 : ℝ) / 10 ^ 9) < (6931471805 : ℝ) / 10 ^ 10 - (6931471808 : ℝ) / 10 ^ 10 := by norm_num
    have h2 : (6931471805 : ℝ) / 10 ^ 10 - (6931471808 : ℝ) / 10 ^ 10 < (6931471805 : ℝ) / 10 ^ 10 - Real.log 2 :=
      sub_lt_sub_left hlt _
    exact lt_trans (lt_trans h1 h2) (sub_lt_sub_right hlo (Real.log 2))
  · have h1 : (6931471806 : ℝ) / 10 ^ 10 - (6931471803 : ℝ) / 10 ^ 10 < (1 : ℝ) / 10 ^ 9 := by norm_num
    have h2 : (6931471806 : ℝ) / 10 ^ 10 - Real.log 2 < (6931471806 : ℝ) / 10 ^ 10 - (6931471803 : ℝ) / 10 ^ 10 :=
      sub_lt_sub_left hgt _
    exact lt_trans (sub_lt_sub_right hhi (Real.log 2)) (lt_trans h2 h1)

/-- All 3 extracted ML-DSA-44 Pebble-ADA integer `LN_M_ADA_44_*` constants satisfy
`|exp(LN_M / 2^64) - M| < 10^-5` (verified in Lean without `f64::ln()`). -/
theorem params_ln_m_ada_44_verified :
    |Real.exp ((params.LN_M_ADA_44_2_2.val : ℝ) / 2 ^ 64) - 2.34| < 1e-5 ∧
    |Real.exp ((params.LN_M_ADA_44_2_3.val : ℝ) / 2 ^ 64) - 3.32| < 1e-5 ∧
    |Real.exp ((params.LN_M_ADA_44_3_3.val : ℝ) / 2 ^ 64) - 2.83| < 1e-5 := by
  have hn1 : params.LN_M_ADA_44_2_2.val = 15682516618107521970 := by simp [params.LN_M_ADA_44_2_2]
  have hn2 : params.LN_M_ADA_44_2_3.val = 22135443248144579108 := by simp [params.LN_M_ADA_44_2_3]
  have hn3 : params.LN_M_ADA_44_3_3.val = 19189718265742629250 := by simp [params.LN_M_ADA_44_3_3]
  have h1 : (params.LN_M_ADA_44_2_2.val : ℝ) = 15682516618107521970 := by rw [hn1]; norm_num
  have h2 : (params.LN_M_ADA_44_2_3.val : ℝ) = 22135443248144579108 := by rw [hn2]; norm_num
  have h3 : (params.LN_M_ADA_44_3_3.val : ℝ) = 19189718265742629250 := by rw [hn3]; norm_num
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · apply exp_approx_of_half _ 2.34 <;> (try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]) <;> norm_num
  · apply exp_approx_of_half _ 3.32 <;> (try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]) <;> norm_num
  · apply exp_approx_of_half _ 2.83 <;> (try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]) <;> norm_num

/-- All 9 extracted plain Pebble Table-3 integer `params.LN_M_*` constants satisfy
`|exp(LN_M / 2^64) - M| < 10^-5` (verified in Lean without `f64::ln()`). -/
theorem params_ln_m_pebble_all_verified :
    |Real.exp ((params.LN_M_44_2_2.val : ℝ) / 2 ^ 64) - 1.86| < 1e-5 ∧
    |Real.exp ((params.LN_M_44_2_3.val : ℝ) / 2 ^ 64) - 2.43| < 1e-5 ∧
    |Real.exp ((params.LN_M_44_3_3.val : ℝ) / 2 ^ 64) - 1.95| < 1e-5 ∧
    |Real.exp ((params.LN_M_65_2_2.val : ℝ) / 2 ^ 64) - 2.00| < 1e-5 ∧
    |Real.exp ((params.LN_M_65_2_3.val : ℝ) / 2 ^ 64) - 2.68| < 1e-5 ∧
    |Real.exp ((params.LN_M_65_3_3.val : ℝ) / 2 ^ 64) - 2.64| < 1e-5 ∧
    |Real.exp ((params.LN_M_87_2_2.val : ℝ) / 2 ^ 64) - 1.57| < 1e-5 ∧
    |Real.exp ((params.LN_M_87_2_3.val : ℝ) / 2 ^ 64) - 1.88| < 1e-5 ∧
    |Real.exp ((params.LN_M_87_3_3.val : ℝ) / 2 ^ 64) - 1.86| < 1e-5 := by
  have h1 : (params.LN_M_44_2_2.val : ℝ) = 11447615647226658958 := by simp [params.LN_M_44_2_2]
  have h2 : (params.LN_M_44_2_3.val : ℝ) = 16378702789664960153 := by simp [params.LN_M_44_2_3]
  have h3 : (params.LN_M_44_3_3.val : ℝ) = 12319277520809140032 := by simp [params.LN_M_44_3_3]
  have h4 : (params.LN_M_65_2_2.val : ℝ) = 12786308645202655659 := by simp [params.LN_M_65_2_2]
  have h5 : (params.LN_M_65_2_3.val : ℝ) = 18185110112126167754 := by simp [params.LN_M_65_2_3]
  have h6 : (params.LN_M_65_3_3.val : ℝ) = 17907710236970659002 := by simp [params.LN_M_65_3_3]
  have h7 : (params.LN_M_87_2_2.val : ℝ) = 8320876508227942701 := by simp [params.LN_M_87_2_2]
  have h8 : (params.LN_M_87_2_3.val : ℝ) = 11644908908357639633 := by simp [params.LN_M_87_2_3]
  have h9 : (params.LN_M_87_3_3.val : ℝ) = 11447615647226658958 := by simp [params.LN_M_87_3_3]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (apply exp_approx_of_half _ _ <;> (try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]) <;> norm_num)

/-- **Weak AD-Binding guard (extracted Rust)**: Extracted `params.approved_pebble_ada` returns `none`
for ALL `level ≠ 44` (including ML-DSA-65 and ML-DSA-87), and EVERY accepted `CoreParams` has
`level = 44, k = l = 4, lambda_bytes = 32, sigma_ad = params.ADA_44_SIGMA_AD`, and passes extracted `params.params_valid`. -/
theorem params_approved_pebble_ada_only_44 (level t n : U32) :
    params.approved_pebble_ada level t n ⦃ res =>
      (level.val ≠ 44 → res = none) ∧
      (∀ p, res = some p →
        p.level.val = 44 ∧ p.k.val = 4 ∧ p.l.val = 4 ∧ p.lambda_bytes.val = 32 ∧
        p.sigma_ad = params.ADA_44_SIGMA_AD ∧
        ((p.t.val = 2 ∧ p.sigma0.val = 12000 ∧ p.sigma1.val = 12000) ∨
         (p.t.val = 3 ∧ p.sigma0.val = 9798 ∧ p.sigma1.val = 9798)) ∧
        (params.params_valid p ⦃ b => b = true ⦄)) ⦄ := by
  unfold params.approved_pebble_ada
  by_cases hl : level ≠ 44#u32
  · simp [bne_iff_ne, hl]
  · have hleq : level = 44#u32 := Classical.not_not.mp hl
    have hlv : level.val = 44 := by rw [hleq]; rfl
    simp only [bne_iff_ne, ne_eq, hleq, not_true_eq_false, ite_false]
    split_ifs <;> simp only [WP.spec_ok]
    all_goals refine ⟨fun hc => absurd rfl hc, fun p hp => ?_⟩
    all_goals try cases hp
    all_goals refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    all_goals try (left; exact ⟨rfl, rfl, rfl⟩)
    all_goals try (right; exact ⟨rfl, rfl, rfl⟩)
    all_goals (unfold params.params_valid; simp [params.MAX_SIGMA, params.ADA_44_SIGMA_AD]; step*)

/-- Every `CoreParams` returned by extracted `params.approved_pebble` passes
extracted `params.params_valid` and has `sigma_ad = 0`. -/
theorem params_approved_pebble_valid (level t n : U32) :
    params.approved_pebble level t n ⦃ res =>
      ∀ p, res = some p → (params.params_valid p ⦃ b => b = true ⦄) ∧ p.sigma_ad.val = 0 ⦄ := by
  unfold params.approved_pebble
  split_ifs <;> simp only [WP.spec_ok]
  all_goals intro p hp
  all_goals try cases hp
  all_goals refine ⟨?_, rfl⟩
  all_goals (unfold params.params_valid; simp [params.MAX_SIGMA]; step*)

/-- Extracted `params.with_sessions` preserves `params.params_valid` and all security parameters,
and rejects `k_sessions < 1 ∨ k_sessions > 1024`. -/
theorem params_with_sessions_preserves_valid (p : params.CoreParams) (k_sessions : U32)
    (hvalid : params.params_valid p ⦃ b => b = true ⦄) :
    params.with_sessions p k_sessions ⦃ res =>
      (res = none ↔ k_sessions.val < 1 ∨ 1024 < k_sessions.val) ∧
      (∀ q, res = some q →
        q = { p with k_sessions := k_sessions } ∧
        (params.params_valid q ⦃ b => b = true ⦄)) ⦄ := by
  unfold params.with_sessions
  by_cases h1 : k_sessions < 1#u32
  · have : k_sessions.val < 1 := h1; simp [h1, this]
  · have hk1 : 1 ≤ k_sessions.val := by have : ¬ k_sessions.val < 1 := h1; omega
    simp only [h1, ite_false]
    by_cases h2 : k_sessions > 1024#u32
    · have : 1024 < k_sessions.val := h2; simp [h2, this]
    · have hk2 : k_sessions.val ≤ 1024 := by have : ¬ 1024 < k_sessions.val := h2; omega
      simp only [h2, ite_false, WP.spec_ok]
      refine ⟨?_, ?_⟩
      · exact ⟨fun hc => (by cases hc), fun hc => (by omega)⟩
      · intro q hq; cases hq
        refine ⟨rfl, ?_⟩
        unfold params.params_valid at hvalid ⊢
        by_cases ht1 : p.t < 1#u32
        · simp [ht1] at hvalid
        · simp only [ht1, ite_false] at hvalid ⊢
          by_cases htn : p.t > p.n
          · simp [htn] at hvalid
          · simp only [htn, ite_false] at hvalid ⊢
            by_cases hn16 : p.n > 16#u32
            · simp [hn16] at hvalid
            · simp only [hn16, ite_false] at hvalid ⊢
              simp only [h1, h2, ite_false]
              by_cases hpk1 : p.k_sessions < 1#u32
              · simp [hpk1] at hvalid
              · simp only [hpk1, ite_false] at hvalid
                by_cases hpk2 : p.k_sessions > 1024#u32
                · simp [hpk2] at hvalid
                · simp only [hpk2, ite_false] at hvalid
                  exact hvalid

private theorem validAct_2_2_eq (a : ℕ) (h : validAct 2 2 a = true) : a = 3 := by
  have hlt : a < 4 := by
    unfold validAct at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  interval_cases a <;> (try rfl) <;> exfalso <;> revert h <;> decide

private theorem validAct_3_2_eq (a : ℕ) (h : validAct 3 2 a = true) : a = 3 ∨ a = 5 ∨ a = 6 := by
  have hlt : a < 8 := by
    unfold validAct at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  interval_cases a <;> (try exact Or.inl rfl) <;> (try exact Or.inr (Or.inl rfl)) <;>
    (try exact Or.inr (Or.inr rfl)) <;> exfalso <;> revert h <;> decide

private theorem validAct_3_3_eq (a : ℕ) (h : validAct 3 3 a = true) : a = 7 := by
  have hlt : a < 8 := by
    unfold validAct at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  interval_cases a <;> (try rfl) <;> exfalso <;> revert h <;> decide

private theorem recover_2_2_le (i : ℕ) : (Spec.recover 2 2 3 i).length ≤ 1 := by
  have hss : Spec.shareSubsets 2 2 = [1, 2] := by decide
  have o1 : Spec.owner 1 3 = 0 := by decide
  have o2 : Spec.owner 2 3 = 1 := by decide
  unfold Spec.recover; rw [hss]
  simp only [List.filter_cons, List.filter_nil, o1, o2]
  by_cases h0 : (0 : ℕ) = i <;> by_cases h1 : (1 : ℕ) = i <;> simp_all

private theorem recover_3_2_le (a i : ℕ) (ha : a = 3 ∨ a = 5 ∨ a = 6) :
    (Spec.recover 3 2 a i).length ≤ 2 := by
  have hss : Spec.shareSubsets 3 2 = [3, 5, 6] := by decide
  unfold Spec.recover; rw [hss]
  rcases ha with rfl | rfl | rfl
  · have o1 : Spec.owner 3 3 = 1 := by decide
    have o2 : Spec.owner 5 3 = 0 := by decide
    have o3 : Spec.owner 6 3 = 1 := by decide
    simp only [List.filter_cons, List.filter_nil, o1, o2, o3]
    by_cases h0 : (0 : ℕ) = i <;> by_cases h1 : (1 : ℕ) = i <;> simp_all
  · have o1 : Spec.owner 3 5 = 0 := by decide
    have o2 : Spec.owner 5 5 = 2 := by decide
    have o3 : Spec.owner 6 5 = 2 := by decide
    simp only [List.filter_cons, List.filter_nil, o1, o2, o3]
    by_cases h0 : (0 : ℕ) = i <;> by_cases h2 : (2 : ℕ) = i <;> simp_all
  · have o1 : Spec.owner 3 6 = 1 := by decide
    have o2 : Spec.owner 5 6 = 2 := by decide
    have o3 : Spec.owner 6 6 = 2 := by decide
    simp only [List.filter_cons, List.filter_nil, o1, o2, o3]
    by_cases h1 : (1 : ℕ) = i <;> by_cases h2 : (2 : ℕ) = i <;> simp_all

private theorem recover_3_3_le (i : ℕ) : (Spec.recover 3 3 7 i).length ≤ 1 := by
  have hss : Spec.shareSubsets 3 3 = [1, 2, 4] := by decide
  have o1 : Spec.owner 1 7 = 0 := by decide
  have o2 : Spec.owner 2 7 = 1 := by decide
  have o3 : Spec.owner 4 7 = 2 := by decide
  unfold Spec.recover; rw [hss]
  simp only [List.filter_cons, List.filter_nil, o1, o2, o3]
  by_cases h0 : (0 : ℕ) = i <;> by_cases h1 : (1 : ℕ) = i <;> by_cases h2 : (2 : ℕ) = i <;> simp_all

/-- Extracted `params.max_shares_per_party` strictly upper-bounds the number of RSS shares
assigned by extracted `rss.recover n t act i` for EVERY approved `(n, t) ∈ {(2,2), (3,2), (3,3)}`,
EVERY valid signing set `act` accepted by `rss.valid_act`, and EVERY party `i`. -/
theorem params_max_shares_per_party_bounds_recover (n t act i : U32)
    (hnt : (n = 2#u32 ∧ t = 2#u32) ∨ (n = 3#u32 ∧ t = 2#u32) ∨ (n = 3#u32 ∧ t = 3#u32)) :
    rss.valid_act n t act ⦃ okAct =>
      okAct = true →
        params.max_shares_per_party n t ⦃ cap =>
          rss.recover n t act i ⦃ out => out.length ≤ cap.val ⦄ ⦄ ⦄ := by
  refine WP.spec_mono (rss_valid_act_spec n t act) fun okAct hok htrue => ?_
  rw [htrue] at hok
  have hva : validAct n.val t.val act.val = true := hok.symm
  have h32 : (3#u32 : U32) ≠ 2#u32 := by decide
  rcases hnt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold params.max_shares_per_party
    simp only [ite_true, WP.spec_ok]
    refine WP.spec_mono (rss_recover_spec 2#u32 2#u32 act i (by decide) (by decide)) fun out hout => ?_
    have hlen : out.length = (Spec.recover 2 2 act.val i.val).length := by
      have := congrArg List.length hout; simpa using this
    rw [hlen, validAct_2_2_eq act.val hva]
    exact recover_2_2_le i.val
  · unfold params.max_shares_per_party
    simp only [h32, ite_false, ite_true, WP.spec_ok]
    refine WP.spec_mono (rss_recover_spec 3#u32 2#u32 act i (by decide) (by decide)) fun out hout => ?_
    have hlen : out.length = (Spec.recover 3 2 act.val i.val).length := by
      have := congrArg List.length hout; simpa using this
    rw [hlen]
    exact recover_3_2_le act.val i.val (validAct_3_2_eq act.val hva)
  · unfold params.max_shares_per_party
    simp only [h32, ite_false, ite_true, WP.spec_ok]
    refine WP.spec_mono (rss_recover_spec 3#u32 3#u32 act i (by decide) (by decide)) fun out hout => ?_
    have hlen : out.length = (Spec.recover 3 3 act.val i.val).length := by
      have := congrArg List.length hout; simpa using this
    rw [hlen, validAct_3_3_eq act.val hva]
    exact recover_3_3_le i.val

private theorem bitsFor_le_22_of_lt_max_sigma (σ : ℕ) (hσ : σ < 1048576) : bitsFor σ ≤ 23 := by
  unfold bitsFor
  exact Nat.find_min' ⟨40, Or.inl rfl⟩ (Or.inr (by omega))

private theorem per_party_z_bound_of_approved_core (p : params.CoreParams) (is_designated : Bool)
    (hs0 : p.sigma0.val < 1048576) (hsad_lt : p.sigma_ad.val < 1048576)
    (hnt : (p.n = 2#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 3#u32))
    (hbeta : p.beta.val ≤ 1024) :
    params.per_party_z_bound p is_designated ⦃ bound =>
      0 < bound.val ∧
      ∀ (y0 ady cs : ℤ),
        |y0| < (2 : ℤ) ^ bitsFor p.sigma0.val →
        |ady| < (if is_designated && 0 < p.sigma_ad.val then (2 : ℤ) ^ bitsFor p.sigma_ad.val else 1) →
        (¬ (is_designated && 0 < p.sigma_ad.val) → ady = 0) →
        |cs| ≤ (p.beta.val : ℤ) * (if p.n = 3#u32 ∧ p.t = 2#u32 then 2 else 1) →
        |y0 + ady + cs| < bound.val ⦄ := by
  unfold params.per_party_z_bound
  have hb0_le : bitsFor p.sigma0.val ≤ 23 := bitsFor_le_22_of_lt_max_sigma _ hs0
  have hbad_le : bitsFor p.sigma_ad.val ≤ 23 := bitsFor_le_22_of_lt_max_sigma _ hsad_lt
  have hpow23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  step with gauss_bits_for_spec p.sigma0
  have hb0_lt32 : b0.val < 32 := by omega
  step
  have hy_cap : y_cap.val = (2 : ℤ) ^ bitsFor p.sigma0.val := by
    have hle23 : 2 ^ b0.val ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt31 : (2 : ℕ) ^ b0.val < 2 ^ 31 := lt_of_le_of_lt hle23 (by norm_num)
    rw [y_cap_post, ← b0_post]
    have h1 : (1 : ℤ) <<< b0.val = (2 : ℤ) ^ b0.val := by rw [Int.shiftLeft_eq, one_mul]
    have hsz : I32.size = 2 ^ 32 := by simp [I32.size, I32.numBits]
    rw [h1, hsz]
    exact_mod_cast bmod_nat_small (2 ^ b0.val) 32 (by omega) hlt31
  have hy_cap_le : y_cap.val ≤ 8388608 := by
    rw [hy_cap]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hb0_le)
  have hy_cap_pos : 0 < y_cap.val := by rw [hy_cap]; positivity
  -- max_shares_per_party
  have hmax_spec : params.max_shares_per_party p.n p.t ⦃ m =>
      m.val = (if p.n = 3#u32 ∧ p.t = 2#u32 then 2 else 1) ⦄ := by
    rcases hnt with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [params.max_shares_per_party, h1, h2]
  step with hmax_spec
  step
  · have : i.val ≤ 2 := by rw [i_post]; split_ifs <;> omega
    scalar_tac
  step
  have hscap : s_cap.val = (p.beta.val : ℤ) * (if p.n = 3#u32 ∧ p.t = 2#u32 then 2 else 1) := by
    rw [s_cap_post, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits]
    have hi1_le : i1.val ≤ 2048 := by rw [i1_post, i_post]; split_ifs <;> omega
    rw [bmod_nat_small i1.val 32 (by omega) (by omega), i1_post, i_post]
    split_ifs <;> push_cast <;> rfl
  have hscap_le : 0 ≤ s_cap.val ∧ s_cap.val ≤ 2048 := by
    rw [hscap]; split_ifs <;> constructor <;> omega
  -- ad_cap
  have had_spec : (if is_designated then
      if p.sigma_ad > 0#u64 then do
        let i2 ← gauss.bits_for p.sigma_ad
        1#i32 <<< i2
      else ok 0#i32
    else ok 0#i32) ⦃ ad_cap =>
      ad_cap.val = (if is_designated && 0 < p.sigma_ad.val then (2 : ℤ) ^ bitsFor p.sigma_ad.val else 0) ∧
      0 ≤ ad_cap.val ∧ ad_cap.val ≤ 8388608 ⦄ := by
    cases is_designated
    · simp
    · by_cases hpos : p.sigma_ad > 0#u64
      · have hpos' : 0 < p.sigma_ad.val := hpos
        simp only [ite_true, hpos]
        step with gauss_bits_for_spec p.sigma_ad
        have hi2_lt32 : i2.val < 32 := by omega
        step
        have hle23 : 2 ^ i2.val ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlt31 : (2 : ℕ) ^ i2.val < 2 ^ 31 := lt_of_le_of_lt hle23 (by norm_num)
        have hv : ad_cap.val = (2 : ℤ) ^ bitsFor p.sigma_ad.val := by
          rw [ad_cap_post, ← i2_post]
          have h1 : (1 : ℤ) <<< i2.val = (2 : ℤ) ^ i2.val := by rw [Int.shiftLeft_eq, one_mul]
          have hsz : I32.size = 2 ^ 32 := by simp [I32.size, I32.numBits]
          rw [h1, hsz]
          exact_mod_cast bmod_nat_small (2 ^ i2.val) 32 (by omega) hlt31
        have hle : ad_cap.val ≤ 8388608 := by
          rw [hv]; exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hbad_le)
        have h0 : 0 ≤ ad_cap.val := by rw [hv]; positivity
        exact ⟨by simp [hpos', hv], h0, hle⟩
      · have hnp : ¬ (0 < p.sigma_ad.val) := hpos
        simp [hpos, hnp]
  step with had_spec
  have hmin32 : I32.min = -2 ^ 31 := by simp [I32.min, I32.numBits]
  have hmax32 : I32.max = 2 ^ 31 - 1 := by simp [I32.max, I32.numBits]
  step; all_goals try (rw [hmin32, hmax32]; omega)
  step; all_goals try (rw [hmin32, hmax32]; omega)
  step; all_goals try (rw [hmin32, hmax32]; omega)
  refine ⟨by omega, fun y0 ady cs hy0 hady had0 hcs => ?_⟩
  have htri : |y0 + ady + cs| ≤ |y0| + |ady| + |cs| := by
    calc |y0 + ady + cs| ≤ |y0 + ady| + |cs| := abs_add_le _ _
      _ ≤ |y0| + |ady| + |cs| := by linarith [abs_add_le y0 ady]
  have had_le : |ady| ≤ ad_cap.val := by
    rw [ad_cap_post]
    by_cases hcond : is_designated && 0 < p.sigma_ad.val
    · simp only [hcond, ite_true] at hady ⊢; linarith
    · have := had0 hcond; subst this; simp [hcond]
  have hsum_eq : bound.val = y_cap.val + ad_cap.val + s_cap.val + 1 := by
    rw [bound_post, i3_post, i2_post]
  rw [hsum_eq, hy_cap, hscap]
  linarith

/-- **Honest Round-3 Share Norm Safety (End-to-End Extracted Rust)**:
For EVERY `CoreParams` returned by extracted `params.approved_pebble` OR `params.approved_pebble_ada`,
extracted `params.per_party_z_bound p is_designated` succeeds without overflow, returns `bound > 0`,
and strictly upper-bounds any honest party's Round-3 share coefficient `|y0 + ad_y + c * s|`. -/
theorem params_per_party_z_bound_spec (level t n : U32) (is_designated : Bool) :
    (params.approved_pebble level t n ⦃ res =>
      ∀ p, res = some p →
        params.per_party_z_bound p is_designated ⦃ bound =>
          0 < bound.val ∧
          ∀ (y0 cs : ℤ),
            |y0| < (2 : ℤ) ^ bitsFor p.sigma0.val →
            |cs| ≤ (p.beta.val : ℤ) * (if p.n = 3#u32 ∧ p.t = 2#u32 then 2 else 1) →
            |y0 + cs| < bound.val ⦄ ⦄) ∧
    (params.approved_pebble_ada level t n ⦃ res =>
      ∀ p, res = some p →
        params.per_party_z_bound p is_designated ⦃ bound =>
          0 < bound.val ∧
          ∀ (y0 ady cs : ℤ),
            |y0| < (2 : ℤ) ^ bitsFor p.sigma0.val →
            |ady| < (if is_designated then (2 : ℤ) ^ bitsFor p.sigma_ad.val else 1) →
            (is_designated = false → ady = 0) →
            |cs| ≤ (p.beta.val : ℤ) * (if p.n = 3#u32 ∧ p.t = 2#u32 then 2 else 1) →
            |y0 + ady + cs| < bound.val ⦄ ⦄) := by
  have hpeb_nt : params.approved_pebble level t n ⦃ res =>
      ∀ p, res = some p →
        p.sigma0.val < 1048576 ∧ p.sigma_ad.val < 1048576 ∧
        ((p.n = 2#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 3#u32)) ∧
        p.beta.val ≤ 1024 ⦄ := by
    unfold params.approved_pebble
    split_ifs <;> simp only [WP.spec_ok]
    all_goals intro p hp
    all_goals try cases hp
    all_goals exact ⟨by decide, by decide, by decide, by decide⟩
  have hada_nt : params.approved_pebble_ada level t n ⦃ res =>
      ∀ p, res = some p →
        p.sigma0.val < 1048576 ∧ p.sigma_ad.val < 1048576 ∧
        ((p.n = 2#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 2#u32) ∨ (p.n = 3#u32 ∧ p.t = 3#u32)) ∧
        p.beta.val ≤ 1024 ⦄ := by
    unfold params.approved_pebble_ada
    split_ifs <;> simp only [WP.spec_ok]
    all_goals intro p hp
    all_goals try cases hp
    all_goals exact ⟨by decide, by simp [params.ADA_44_SIGMA_AD], by decide, by decide⟩
  constructor
  · refine WP.spec_mono (WP.spec_and (params_approved_pebble_valid level t n) hpeb_nt)
      fun res ⟨h1, h2⟩ p hp => ?_
    obtain ⟨_, hsad0⟩ := h1 p hp
    obtain ⟨hs0, hsad_lt, hnt, hbeta⟩ := h2 p hp
    refine WP.spec_mono (per_party_z_bound_of_approved_core p is_designated hs0 hsad_lt hnt hbeta)
      fun bound ⟨hpos, hbd⟩ => ⟨hpos, fun y0 cs hy0 hcs => ?_⟩
    have hcond : (is_designated && decide (0 < p.sigma_ad.val)) = false := by simp [hsad0]
    have := hbd y0 0 cs hy0 (by simp [hcond]) (fun _ => rfl) hcs
    simpa using this
  · refine WP.spec_mono (WP.spec_and (params_approved_pebble_ada_only_44 level t n) hada_nt)
      fun res ⟨h1, h2⟩ p hp => ?_
    obtain ⟨_, _, _, _, hsad, _, _⟩ := h1.2 p hp
    obtain ⟨hs0, hsad_lt, hnt, hbeta⟩ := h2 p hp
    have hsad_pos : 0 < p.sigma_ad.val := by rw [hsad]; simp [params.ADA_44_SIGMA_AD]
    refine WP.spec_mono (per_party_z_bound_of_approved_core p is_designated hs0 hsad_lt hnt hbeta)
      fun bound ⟨hpos, hbd⟩ => ⟨hpos, fun y0 ady cs hy0 hady had0 hcs => ?_⟩
    exact hbd y0 ady cs hy0 (by simpa [hsad_pos] using hady)
      (fun hc => had0 (by cases h : is_designated <;> simp [h, hsad_pos] at hc ⊢)) hcs

/-! ### Weak AD-Binding with Separate `(k, l, n)` Exponents (`R₁^(k·n) / σ_ad^(l·n)`) -/

private theorem sqrt_two_lt : Real.sqrt 2 < 1.41422 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem sqrt_two_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private theorem sqrt_three_lt : Real.sqrt 3 < 1.73206 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem sqrt_three_gt : (1.7320 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private theorem one_lt_sqrt_two_e : 1 < Real.sqrt (2 * Real.exp 1) := by
  rw [Real.lt_sqrt (by norm_num)]
  have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

/-- When `k = l` and `k * n = 8 * lam` with `128 ≤ lam` and `σ_ad ≥ 5.86 (1 + 1.06 σ_pre √T)`,
BOTH the full-exponent `adaBindingKL` AND half-exponent `adaBindingKLHalf` hold! -/
theorem ada_binding_kl_of_equal_dim (k n lam : ℕ) (hlam : 128 ≤ lam) (hkn : k * n = 8 * lam)
    (σpre T σad : ℝ) (hp : 0 ≤ σpre)
    (hrule : 5.86 * (1 + 2 * 0.53 * σpre * Real.sqrt T) ≤ σad) :
    adaBindingKL k k n lam σpre T σad ∧ adaBindingKLHalf k k n lam σpre T σad := by
  set u := 1 + 2 * 0.53 * σpre * Real.sqrt T with hu
  have hu1 : 1 ≤ u := by have := Real.sqrt_nonneg T; rw [hu]; nlinarith
  have hσ : 0 < σad := by linarith
  have hA : (0 : ℝ) ≤ 2 * π * Real.exp 1 := by positivity
  set s := Real.sqrt (2 * π * Real.exp 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * π * Real.exp 1 := Real.sq_sqrt hA
  have he : Real.exp 1 < 2.7183 := by have := Real.exp_one_lt_d9; linarith
  have hπ : π < 3.1416 := Real.pi_lt_d4
  set ρ := adaR1 σpre T / σad with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) hσ.le
  have hρle : ρ ≤ s / 5.86 := by
    rw [hρ, adaR1, div_le_div_iff₀ hσ (by norm_num)]
    nlinarith
  have hρ2 : ρ ^ 2 ≤ 0.4974 := by
    have h1 : ρ ^ 2 ≤ (s / 5.86) ^ 2 := pow_le_pow_left₀ hρ0 hρle 2
    have h2 : (s / 5.86) ^ 2 = 2 * π * Real.exp 1 / 34.3396 := by rw [div_pow, hs2]; norm_num
    have h3 : 2 * π * Real.exp 1 < 17.08 := by have := Real.exp_pos 1; nlinarith [Real.pi_pos]
    rw [h2] at h1
    have h4 : 2 * π * Real.exp 1 / 34.3396 ≤ 0.4974 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hratio_eq : adaRatioKL k k n σpre T σad = ρ ^ (8 * lam) := by
    unfold adaRatioKL; rw [hkn, ← div_pow, ← hρ]
  have hsqrt_ratio : Real.sqrt (adaRatioKL k k n σpre T σad) = ρ ^ (4 * lam) := by
    rw [hratio_eq, show 8 * lam = 4 * lam * 2 by ring, pow_mul]
    exact Real.sqrt_sq (pow_nonneg hρ0 _)
  have hhalf_pow : ρ ^ (4 * lam) ≤ (1 / 2 : ℝ) ^ (2 * lam) * 0.27 := by
    have hp1 : ρ ^ (4 * lam) ≤ (0.4974 : ℝ) ^ (2 * lam) := by
      rw [show 4 * lam = 2 * (2 * lam) by ring, pow_mul ρ]
      exact pow_le_pow_left₀ (by positivity) hρ2 _
    have hsplit : (0.4974 : ℝ) ^ (2 * lam) = (1 / 2) ^ (2 * lam) * 0.9948 ^ (2 * lam) := by
      rw [← mul_pow]; norm_num
    have hsmall : (0.9948 : ℝ) ^ (2 * lam) ≤ 0.9948 ^ 256 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h16 : (0.9948 : ℝ) ^ 16 ≤ 0.921 := by norm_num
    have h256 : (0.9948 : ℝ) ^ 256 ≤ 0.27 := by
      have : (0.9948 : ℝ) ^ 256 = ((0.9948 : ℝ) ^ 16) ^ 16 := by rw [← pow_mul]
      rw [this]
      calc ((0.9948 : ℝ) ^ 16) ^ 16 ≤ 0.921 ^ 16 := pow_le_pow_left₀ (by positivity) h16 16
        _ ≤ 0.27 := by norm_num
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ (2 * lam) := by positivity
    calc ρ ^ (4 * lam) ≤ (1 / 2) ^ (2 * lam) * 0.9948 ^ (2 * lam) := by rw [← hsplit]; exact hp1
      _ ≤ (1 / 2) ^ (2 * lam) * 0.27 := mul_le_mul_of_nonneg_left (hsmall.trans h256) hpos
  have hsq2e : Real.sqrt (2 * Real.exp 1) ≤ 2.34 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hhalf_bound : adaBindingKLHalf k k n lam σpre T σad := by
    unfold adaBindingKLHalf
    rw [hsqrt_ratio]
    have hρp : 0 ≤ ρ ^ (4 * lam) := by positivity
    calc Real.sqrt (2 * Real.exp 1) * ρ ^ (4 * lam)
        ≤ 2.34 * ((1 / 2) ^ (2 * lam) * 0.27) := mul_le_mul hsq2e hhalf_pow hρp (by norm_num)
      _ ≤ (1 / 2) ^ (2 * lam) := by
          have : (0 : ℝ) ≤ (1 / 2) ^ (2 * lam) := by positivity
          nlinarith
  have hfull_bound : adaBindingKL k k n lam σpre T σad := by
    unfold adaBindingKL
    rw [hratio_eq]
    have hρ4_le_1 : ρ ^ (4 * lam) ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ (2 * lam) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h8_le_4 : ρ ^ (8 * lam) ≤ ρ ^ (4 * lam) := by
      rw [show 8 * lam = 4 * lam + 4 * lam by ring, pow_add]
      nlinarith [pow_nonneg hρ0 (4 * lam)]
    have hhb := hhalf_bound
    unfold adaBindingKLHalf at hhb
    rw [hsqrt_ratio] at hhb
    have hsq0 : 0 ≤ Real.sqrt (2 * Real.exp 1) := Real.sqrt_nonneg _
    nlinarith
  exact ⟨hfull_bound, hhalf_bound⟩

/-- ML-DSA-44 (`T = 2`): Extracted `params.approved_pebble_ada 44 2 2` succeeds (non-vacuous)
and its extracted `(k, l, 4 * lambda_bytes, sigma1, t, sigma_ad)` satisfy separate-(k, l, n) Weak AD-Binding. -/
theorem ada_binding_kl_separate_44_T2 :
    params.approved_pebble_ada 44#u32 2#u32 2#u32 ⦃ res =>
      ∃ p, res = some p ∧
        adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ∧
        adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ⦄ := by
  unfold params.approved_pebble_ada
  simp only [WP.spec_ok, bne_iff_ne, ne_eq, not_true_eq_false, ite_false, ite_true]
  refine ⟨_, rfl, ?_⟩
  have had : (params.ADA_44_SIGMA_AD.val : ℝ) = 105424 := by simp [params.ADA_44_SIGMA_AD]
  simp only [had]
  apply ada_binding_kl_of_equal_dim 4 256 128 (by norm_num) (by norm_num) 12000 2 105424 (by norm_num)
  nlinarith [sqrt_two_lt]

/-- ML-DSA-44 (`T = 3`): Extracted `params.approved_pebble_ada 44 3 3` succeeds (non-vacuous)
and its extracted `(k, l, 4 * lambda_bytes, sigma1, t, sigma_ad)` satisfy separate-(k, l, n) Weak AD-Binding. -/
theorem ada_binding_kl_separate_44_T3 :
    params.approved_pebble_ada 44#u32 3#u32 3#u32 ⦃ res =>
      ∃ p, res = some p ∧
        adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ∧
        adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ⦄ := by
  have h32 : (3#u32 : U32) ≠ 2#u32 := by decide
  unfold params.approved_pebble_ada
  simp only [WP.spec_ok, bne_iff_ne, ne_eq, h32, not_true_eq_false, ite_false, ite_true]
  refine ⟨_, rfl, ?_⟩
  have had : (params.ADA_44_SIGMA_AD.val : ℝ) = 105424 := by simp [params.ADA_44_SIGMA_AD]
  simp only [had]
  apply ada_binding_kl_of_equal_dim 4 256 128 (by norm_num) (by norm_num) 9798 3 105424 (by norm_num)
  nlinarith [sqrt_three_lt]

private theorem ada_binding_kl_fails_of_base_gt_one (k l n lam : ℕ) (hn : 1 ≤ n)
    (σpre T σad : ℝ) (hσ : 0 < σad) (hbase : σad ^ l < adaR1 σpre T ^ k) :
    1 < adaRatioKL k l n σpre T σad ∧
    ¬ adaBindingKL k l n lam σpre T σad ∧
    ¬ adaBindingKLHalf k l n lam σpre T σad := by
  have hσl : 0 < σad ^ l := pow_pos hσ l
  have h1 : 1 < adaR1 σpre T ^ k / σad ^ l := (one_lt_div hσl).2 hbase
  have hratio : adaRatioKL k l n σpre T σad = (adaR1 σpre T ^ k / σad ^ l) ^ n := by
    unfold adaRatioKL; rw [div_pow, ← pow_mul, ← pow_mul]
  have hgt1 : 1 < adaRatioKL k l n σpre T σad := by
    rw [hratio]; exact one_lt_pow₀ h1 (by omega)
  have hhalf_le : ((1 : ℝ) / 2) ^ (2 * lam) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsq2e := one_lt_sqrt_two_e
  refine ⟨hgt1, ?_, ?_⟩
  · intro hc; unfold adaBindingKL at hc; nlinarith
  · intro hc; unfold adaBindingKLHalf at hc
    have hsq_gt1 : 1 < Real.sqrt (adaRatioKL k l n σpre T σad) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    nlinarith

private theorem adaR1_gt_of_lb (σpre T lb : ℝ) (hσ0 : 0 ≤ σpre) (hT : 0 ≤ T)
    (h : lb < 4.132 * (1 + 1.06 * σpre * Real.sqrt T)) :
    lb < adaR1 σpre T := by
  unfold adaR1
  have he : (2.71828 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hπ : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hπe : (4.132 : ℝ) ^ 2 < 2 * π * Real.exp 1 := by
    have := mul_lt_mul'' hπ he (by norm_num) (by norm_num)
    linarith
  have hs : 4.132 < Real.sqrt (2 * π * Real.exp 1) := by
    rw [Real.lt_sqrt (by norm_num)]; exact hπe
  have hu : 0 < 1 + 2 * 0.53 * σpre * Real.sqrt T := by
    have := Real.sqrt_nonneg T; nlinarith
  nlinarith

/-- ML-DSA-65 (`T = 2`): Extracted `params.approved_pebble_ada 65 2 2` rejects (`none`), and
for the extracted ML-DSA-65 `(k, l, 4 * lambda_bytes, t)` from `params.approved_pebble 65 2 2`,
`l < k` causes Weak AD-Binding to FAIL even at `σ_ad = 294564`! -/
theorem ada_binding_kl_fails_65_T2 :
    (params.approved_pebble_ada 65#u32 2#u32 2#u32 ⦃ r => r = none ⦄) ∧
    (params.approved_pebble 65#u32 2#u32 2#u32 ⦃ res =>
      ∃ p, res = some p ∧ p.l.val < p.k.val ∧
        ¬ adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 26000 (p.t.val : ℝ) 294564 ∧
        ¬ adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 26000 (p.t.val : ℝ) 294564 ⦄) := by
  constructor
  · unfold params.approved_pebble_ada; simp
  · have h65_44 : (65#u32 : U32) ≠ 44#u32 := by decide
    unfold params.approved_pebble
    simp only [WP.spec_ok, h65_44, ite_true, ite_false]
    refine ⟨_, rfl, by decide, ?_⟩
    have hR1 : (160000 : ℝ) < adaR1 26000 2 := by
      apply adaR1_gt_of_lb 26000 2 160000 (by norm_num) (by norm_num)
      nlinarith [sqrt_two_gt]
    have hpow : (294564 : ℝ) ^ 5 < adaR1 26000 2 ^ 6 := by
      have h1 : (294564 : ℝ) ^ 5 < (160000 : ℝ) ^ 6 := by norm_num
      have h2 : (160000 : ℝ) ^ 6 < adaR1 26000 2 ^ 6 :=
        pow_lt_pow_left₀ hR1 (by norm_num) (by norm_num)
      linarith
    have h := ada_binding_kl_fails_of_base_gt_one 6 5 256 192 (by norm_num) 26000 2 294564 (by norm_num) hpow
    exact ⟨h.2.1, h.2.2⟩

/-- ML-DSA-65 (`T = 3`): Extracted `params.approved_pebble_ada 65 3 3` rejects (`none`), and
for the extracted ML-DSA-65 `(k, l, 4 * lambda_bytes, t)` from `params.approved_pebble 65 3 3`,
`l < k` causes Weak AD-Binding to FAIL at `σ_ad = 294552`! -/
theorem ada_binding_kl_fails_65_T3 :
    (params.approved_pebble_ada 65#u32 3#u32 3#u32 ⦃ r => r = none ⦄) ∧
    (params.approved_pebble 65#u32 3#u32 3#u32 ⦃ res =>
      ∃ p, res = some p ∧ p.l.val < p.k.val ∧
        ¬ adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 21228 (p.t.val : ℝ) 294552 ∧
        ¬ adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 21228 (p.t.val : ℝ) 294552 ⦄) := by
  constructor
  · unfold params.approved_pebble_ada; simp
  · have h65_44 : (65#u32 : U32) ≠ 44#u32 := by decide
    have h32 : (3#u32 : U32) ≠ 2#u32 := by decide
    unfold params.approved_pebble
    simp only [WP.spec_ok, h65_44, h32, ite_true, ite_false]
    refine ⟨_, rfl, by decide, ?_⟩
    have hR1 : (160000 : ℝ) < adaR1 21228 3 := by
      apply adaR1_gt_of_lb 21228 3 160000 (by norm_num) (by norm_num)
      nlinarith [sqrt_three_gt]
    have hpow : (294552 : ℝ) ^ 5 < adaR1 21228 3 ^ 6 := by
      have h1 : (294552 : ℝ) ^ 5 < (160000 : ℝ) ^ 6 := by norm_num
      have h2 : (160000 : ℝ) ^ 6 < adaR1 21228 3 ^ 6 :=
        pow_lt_pow_left₀ hR1 (by norm_num) (by norm_num)
      linarith
    have h := ada_binding_kl_fails_of_base_gt_one 6 5 256 192 (by norm_num) 21228 3 294552 (by norm_num) hpow
    exact ⟨h.2.1, h.2.2⟩

/-- ML-DSA-87 (`T = 2`): Extracted `params.approved_pebble_ada 87 2 2` rejects (`none`), and
for the extracted ML-DSA-87 `(k, l, 4 * lambda_bytes, t)` from `params.approved_pebble 87 2 2`,
`l < k` causes Weak AD-Binding to FAIL at `σ_ad = 294564`! -/
theorem ada_binding_kl_fails_87_T2 :
    (params.approved_pebble_ada 87#u32 2#u32 2#u32 ⦃ r => r = none ⦄) ∧
    (params.approved_pebble 87#u32 2#u32 2#u32 ⦃ res =>
      ∃ p, res = some p ∧ p.l.val < p.k.val ∧
        ¬ adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 26000 (p.t.val : ℝ) 294564 ∧
        ¬ adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 26000 (p.t.val : ℝ) 294564 ⦄) := by
  constructor
  · unfold params.approved_pebble_ada; simp
  · have h87_44 : (87#u32 : U32) ≠ 44#u32 := by decide
    have h87_65 : (87#u32 : U32) ≠ 65#u32 := by decide
    unfold params.approved_pebble
    simp only [WP.spec_ok, h87_44, h87_65, ite_true, ite_false]
    refine ⟨_, rfl, by decide, ?_⟩
    have hR1 : (160000 : ℝ) < adaR1 26000 2 := by
      apply adaR1_gt_of_lb 26000 2 160000 (by norm_num) (by norm_num)
      nlinarith [sqrt_two_gt]
    have hpow : (294564 : ℝ) ^ 7 < adaR1 26000 2 ^ 8 := by
      have h1 : (294564 : ℝ) ^ 7 < (160000 : ℝ) ^ 8 := by norm_num
      have h2 : (160000 : ℝ) ^ 8 < adaR1 26000 2 ^ 8 :=
        pow_lt_pow_left₀ hR1 (by norm_num) (by norm_num)
      linarith
    have h := ada_binding_kl_fails_of_base_gt_one 8 7 256 256 (by norm_num) 26000 2 294564 (by norm_num) hpow
    exact ⟨h.2.1, h.2.2⟩

/-- ML-DSA-87 (`T = 3`): Extracted `params.approved_pebble_ada 87 3 3` rejects (`none`), and
for the extracted ML-DSA-87 `(k, l, 4 * lambda_bytes, t)` from `params.approved_pebble 87 3 3`,
`l < k` causes Weak AD-Binding to FAIL at `σ_ad = 294552`! -/
theorem ada_binding_kl_fails_87_T3 :
    (params.approved_pebble_ada 87#u32 3#u32 3#u32 ⦃ r => r = none ⦄) ∧
    (params.approved_pebble 87#u32 3#u32 3#u32 ⦃ res =>
      ∃ p, res = some p ∧ p.l.val < p.k.val ∧
        ¬ adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 21228 (p.t.val : ℝ) 294552 ∧
        ¬ adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) 21228 (p.t.val : ℝ) 294552 ⦄) := by
  constructor
  · unfold params.approved_pebble_ada; simp
  · have h87_44 : (87#u32 : U32) ≠ 44#u32 := by decide
    have h87_65 : (87#u32 : U32) ≠ 65#u32 := by decide
    have h32 : (3#u32 : U32) ≠ 2#u32 := by decide
    unfold params.approved_pebble
    simp only [WP.spec_ok, h87_44, h87_65, h32, ite_true, ite_false]
    refine ⟨_, rfl, by decide, ?_⟩
    have hR1 : (160000 : ℝ) < adaR1 21228 3 := by
      apply adaR1_gt_of_lb 21228 3 160000 (by norm_num) (by norm_num)
      nlinarith [sqrt_three_gt]
    have hpow : (294552 : ℝ) ^ 7 < adaR1 21228 3 ^ 8 := by
      have h1 : (294552 : ℝ) ^ 7 < (160000 : ℝ) ^ 8 := by norm_num
      have h2 : (160000 : ℝ) ^ 8 < adaR1 21228 3 ^ 8 :=
        pow_lt_pow_left₀ hR1 (by norm_num) (by norm_num)
      linarith
    have h := ada_binding_kl_fails_of_base_gt_one 8 7 256 256 (by norm_num) 21228 3 294552 (by norm_num) hpow
    exact ⟨h.2.1, h.2.2⟩

/-- **Weak AD-Binding `(k, l)` Mismatch Impossibility (End-to-End Refinement)**: EVERY `CoreParams` accepted by the extracted Rust function
`params.approved_pebble_ada` satisfies BOTH `adaBindingKL` and `adaBindingKLHalf` with
separate `(k, l, n)` exponents using its extracted `(p.k, p.l, 4 * p.lambda_bytes, p.sigma1, p.t, p.sigma_ad)`. -/
theorem approved_pebble_ada_implies_ada_binding_kl (level t n : U32) :
    params.approved_pebble_ada level t n ⦃ res =>
      ∀ p, res = some p →
        adaBindingKL p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ∧
        adaBindingKLHalf p.k.val p.l.val 256 (4 * p.lambda_bytes.val) (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ⦄ := by
  have h := params_approved_pebble_ada_only_44 level t n
  refine WP.spec_mono h fun res hres p hp => ?_
  obtain ⟨_, hk, hl, hlam, hsad, hcases, _⟩ := hres.2 p hp
  have had : (params.ADA_44_SIGMA_AD.val : ℝ) = 105424 := by simp [params.ADA_44_SIGMA_AD]
  rw [hk, hl, hlam, hsad, had]
  rcases hcases with ⟨ht, _, hs1⟩ | ⟨ht, _, hs1⟩
  · rw [ht, hs1]; norm_num
    apply ada_binding_kl_of_equal_dim 4 256 128 (by norm_num) (by norm_num) 12000 2 105424 (by norm_num)
    nlinarith [sqrt_two_lt]
  · rw [ht, hs1]; norm_num
    apply ada_binding_kl_of_equal_dim 4 256 128 (by norm_num) (by norm_num) 9798 3 105424 (by norm_num)
    nlinarith [sqrt_three_lt]

/-! ## 10. Extended-Precision `exp(-x)`, 256-Bit Trials, ADA Release Gate, RetryGuard, & DKG Complaints -/

theorem XCAP_EXT_val : fixed.X_CAP_EXT.val = XCAP_EXT := by simp [fixed.X_CAP_EXT]

@[step]
theorem fixed_mask64_spec (b : Bool) :
    fixed.mask64 b ⦃ m => m.val = if b then 2 ^ 64 - 1 else 0 ⦄ := by
  unfold fixed.mask64
  have : fixed.ALL_ONES_64.val = 2 ^ 64 - 1 := by simp [fixed.ALL_ONES_64]
  cases b <;> step* <;> simp_all

private theorem reduce_k0_bounds_ext (x : ℕ) (hx : x < 2 ^ 72) :
    (x / 2 ^ 32 * LOG2E / 2 ^ 64) * LN2 ≤ x ∧ x < (x / 2 ^ 32 * LOG2E / 2 ^ 64 + 3) * LN2 := by
  set a := x / 2 ^ 32 with ha_def
  set k0 := a * LOG2E / 2 ^ 64 with hk0
  have hxa : x = 2 ^ 32 * a + x % 2 ^ 32 := (Nat.div_add_mod x _).symm
  have hxm : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hxm0 : 0 ≤ x % 2 ^ 32 := Nat.zero_le _
  have ha : a < 2 ^ 40 := by
    rw [ha_def]; exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by simpa using hx)
  have hP := log2e_ln2
  have h0 : k0 * 2 ^ 64 ≤ a * LOG2E := Nat.div_mul_le_self _ _
  have h1 : a * LOG2E < (k0 + 1) * 2 ^ 64 := by
    have := Nat.div_add_mod (a * LOG2E) (2 ^ 64)
    have := Nat.mod_lt (a * LOG2E) (show 2 ^ 64 > 0 by norm_num)
    rw [hk0]; linarith
  constructor
  · have e1 : k0 * 2 ^ 64 * LN2 ≤ a * LOG2E * LN2 := Nat.mul_le_mul_right _ h0
    have e2 : k0 * LN2 * 2 ^ 64 ≤ a * 2 ^ 32 * 2 ^ 64 := by nlinarith
    have e3 : k0 * LN2 ≤ a * 2 ^ 32 := Nat.le_of_mul_le_mul_right e2 (by norm_num)
    linarith
  · have e1 : a * LOG2E * LN2 < (k0 + 1) * 2 ^ 64 * LN2 :=
      Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
    have e2 : a * 9199501045675996474 ≤ 2 ^ 40 * 9199501045675996474 :=
      Nat.mul_le_mul_right _ ha.le
    have e3 : a * 2 ^ 32 * 2 ^ 64 < (k0 + 2) * LN2 * 2 ^ 64 := by nlinarith
    have e4 : a * 2 ^ 32 < (k0 + 2) * LN2 := Nat.lt_of_mul_lt_mul_right e3
    have hL : (2 : ℕ) ^ 32 < LN2 := by norm_num
    linarith

@[step]
theorem fixed_reduce_extended_spec (x : U128) (hx : x.val < fixed.X_CAP_EXT.val) :
    fixed.reduce_extended x ⦃ p => p.1.val = (Spec.reduce x.val).1 ∧ p.2.val = (Spec.reduce x.val).2 ⦄ := by
  unfold fixed.reduce_extended
  have hL := LN2_val
  have hE := LOG2E_val
  have hx' : x.val < XCAP_EXT := by rw [← XCAP_EXT_val]; exact hx
  have hb := reduce_k0_bounds_ext x.val (by simpa using hx')
  have hdiv : x.val >>> 32 = x.val / 2 ^ 32 := Nat.shiftRight_eq_div_pow _ _
  have hX : XCAP_EXT = 4722366482869645213696 := rfl
  have ha : x.val / 2 ^ 32 < 2 ^ 40 :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [hX] at hx'; omega)
  have hk : x.val / 2 ^ 32 * LOG2E / 2 ^ 64 < 512 := by
    apply (Nat.div_lt_iff_lt_mul (by norm_num)).2
    have : x.val / 2 ^ 32 * LOG2E ≤ 2 ^ 40 * LOG2E := Nat.mul_le_mul_right _ ha.le
    have hE' : LOG2E = 6196328018 := rfl
    rw [hE'] at this ⊢; omega
  step; step; step
  have hk0 : k0.val = x.val / 2 ^ 32 * LOG2E / 2 ^ 64 := by
    rw [k0_post, i_post, hi_post, hdiv, hE, Nat.shiftRight_eq_div_pow]
  obtain ⟨hb1, hb2⟩ := hb
  rw [← hk0] at hb1 hb2 hk
  clear hdiv ha hk0 i_post hi_post hi_post1 k0_post
  have hL' : LN2 = 12786308645202655659 := rfl
  rw [hL'] at hb1 hb2 hL
  rw [hX] at hx'
  have hbase : k0.val * fixed.LN2_Q64.val ≤ U128.max := by rw [hL]; scalar_tac
  step
  have hb0 : base.val = k0.val * 12786308645202655659 := by rw [base_post, hL]
  have hbx : base.val ≤ x.val := by rw [hb0]; exact hb1
  step; step; step
  obtain ⟨hi2, hi2r⟩ := corr_val r0 i1 i2 i1_post i2_post
  step; step; step
  obtain ⟨hi4, hi4r⟩ := corr_val r1 i3 i4 i3_post i4_post
  step; step; step
  obtain ⟨hi6, hi6r⟩ := corr_val r2 i5 i6 i5_post i6_post
  step
  clear i1_post i2_post i2_post1 i3_post i4_post i4_post1 i5_post i6_post i6_post1 hbase base_post
  have e0 : (decide (r0 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r0.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  have e1 : (decide (r1 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r1.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  have e2 : (decide (r2 ≥ fixed.LN2_Q64)) = decide (LN2 ≤ r2.val) := by
    rw [decide_eq_decide]; exact ge_LN2_iff _
  simp only [e0, e1, e2]
  step*
  have h7 : i7.val = k0.val := by
    rw [i7_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  simp only [Spec.reduce]
  rw [hL'] at hi2 hi4 hi6 i8_post i10_post i12_post ⊢
  have tn : ∀ (p : Prop) [Decidable p], (decide p).toNat = if p then 1 else 0 := by
    intro p _; by_cases hp : p <;> simp [hp]
  simp only [tn] at i8_post i10_post i12_post
  split_ifs at hi2 hi4 hi6 i8_post i10_post i12_post <;> omega

/-- Extracted `fixed.exp_neg_extended` refines `Spec.expNegExtended` for all Q64 inputs `x`. -/
@[step]
theorem exp_neg_extended_spec (x : U128) :
    fixed.exp_neg_extended x ⦃ p =>
      p.1.val = (expNegExtended x.val).1 ∧ p.2.val = (expNegExtended x.val).2 ⦄ := by
  unfold fixed.exp_neg_extended
  have hX := XCAP_EXT_val
  step*
  · rw [k_post1]; simp only [Spec.reduce]
    have := Nat.mod_lt xc.val (show LN2 > 0 by norm_num)
    have : LN2 < 2 ^ 64 := by norm_num
    omega
  · have hxc : xc.val = min x.val (XCAP_EXT - 1) := by rw [xc_post, i_post, hX]
    have hm : mant.val = i1.val := by
      rw [mant_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, i1_post, e_post, k_post, k_post1, hxc]
    exact ⟨rfl, rfl⟩

private theorem hornerAux_last_step (r : ℕ) :
    ∀ n p, p ≤ 2 ^ 64 → ∃ p1 ≤ 2 ^ 64, hornerAux r (n + 1) p = hornerStep r 0 p1
  | 0, p, hp => ⟨p, hp, rfl⟩
  | n + 1, p, _ =>
    hornerAux_last_step r n (hornerStep r (n + 1) p)
      (le_trans (Nat.sub_le _ _) (invFact_le (n + 1)))

private theorem expNegSmall_lower_bound (r : ℕ) (hr : r < LN2) :
    2 ^ 64 - LN2 < expNegSmall r := by
  obtain ⟨p1, hp1, heq⟩ := hornerAux_last_step r 23 (invFact 24) (invFact_le 24)
  unfold expNegSmall
  rw [heq, hornerStep]
  have hinv0 : invFact 0 = 2 ^ 64 := by unfold invFact; simp
  rw [hinv0]
  have hmul : r * p1 / 2 ^ 64 ≤ r := by
    calc r * p1 / 2 ^ 64 ≤ r * 2 ^ 64 / 2 ^ 64 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hp1)
      _ = r := Nat.mul_div_cancel _ (by norm_num)
  have hLN2 : LN2 < 2 ^ 64 := by norm_num
  omega

private theorem u64_and_mask (v m : U64) (p : Prop) [Decidable p]
    (hm : m.val = if p then 2 ^ 64 - 1 else 0) :
    (v &&& m).val = if p then v.val else 0 := by
  rw [UScalar.val_and, hm]
  have hv : v.val < 2 ^ 64 := by scalar_tac
  by_cases hp : p
  · simp [hp, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  · simp [hp]

private theorem hi_lo_combine (mant rem : ℕ) (hm : mant < 2 ^ 64) (hrem : rem < 64) :
    (mant / 2 ^ rem) * 2 ^ 64 + (mant * 2 ^ (64 - rem)) % 2 ^ 64 = mant * 2 ^ (64 - rem) := by
  have hpow : 2 ^ rem * 2 ^ (64 - rem) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hdecomp : mant = (mant / 2 ^ rem) * 2 ^ rem + mant % 2 ^ rem := by
    have := Nat.div_add_mod mant (2 ^ rem)
    rw [Nat.mul_comm] at this
    exact this.symm
  have hprod : mant * 2 ^ (64 - rem) =
      (mant / 2 ^ rem) * 2 ^ 64 + (mant % 2 ^ rem) * 2 ^ (64 - rem) := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul, Nat.mul_assoc, hpow]
  have hrem_lt : (mant % 2 ^ rem) * 2 ^ (64 - rem) < 2 ^ 64 := by
    calc (mant % 2 ^ rem) * 2 ^ (64 - rem)
        < 2 ^ rem * 2 ^ (64 - rem) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by norm_num)))
            (Nat.pow_pos (by norm_num))
      _ = 2 ^ 64 := hpow
  have hmod : (mant * 2 ^ (64 - rem)) % 2 ^ 64 = (mant % 2 ^ rem) * 2 ^ (64 - rem) := by
    rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  omega

/-- Extracted `fixed.exp_neg_u256_threshold` computes the exact 256-bit threshold
`floor(mantissa_q64 * 2^192 / 2^shift)` across all Q64 inputs `x`. -/
@[step]
theorem fixed_exp_neg_u256_threshold_spec (x : U128) :
    fixed.exp_neg_u256_threshold x ⦃ t =>
      u256Val t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val = expNegU256Threshold x.val ⦄ := by
  unfold fixed.exp_neg_u256_threshold
  step
  step
  have hq : q.val = shift.val / 64 := by rw [q_post, Nat.shiftRight_eq_div_pow]
  step
  have hrem : rem.val = shift.val % 64 := by
    rw [rem_post, UScalar.val_and]
    change shift.val &&& (2 ^ 6 - 1) = shift.val % 2 ^ 6
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hremlt : rem.val < 64 := by rw [hrem]; exact Nat.mod_lt _ (by norm_num)
  step
  have hm128 : m128.val = mant.val := by
    rw [m128_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  step
  have hhi_i : i.val = mant.val / 2 ^ rem.val := by
    rw [i_post, hm128, Nat.shiftRight_eq_div_pow]
  step
  have hhi : hi.val = mant.val / 2 ^ rem.val := by
    rw [hi_post, UScalar.cast_val_eq, hhi_i]; simp only [UScalarTy.numBits]
    have : mant.val / 2 ^ rem.val ≤ mant.val := Nat.div_le_self _ _
    exact Nat.mod_eq_of_lt (by scalar_tac)
  step
  step
  have hi2 : i2.val = (mant.val * 2 ^ (64 - rem.val)) % 2 ^ 128 := by
    rw [i2_post, hm128, i1_post, Nat.shiftLeft_eq]
    have : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    rw [this]
  have hprod_lt : mant.val * 2 ^ (64 - rem.val) < 2 ^ 128 := by
    have h1 : mant.val < 2 ^ 64 := by scalar_tac
    have h2 : 2 ^ (64 - rem.val) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc mant.val * 2 ^ (64 - rem.val) ≤ mant.val * 2 ^ 64 := Nat.mul_le_mul_left _ h2
      _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right h1 (by norm_num)
      _ = 2 ^ 128 := by norm_num
  have hi2' : i2.val = mant.val * 2 ^ (64 - rem.val) := by
    rw [hi2, Nat.mod_eq_of_lt hprod_lt]
  step
  have hlo : lo.val = (mant.val * 2 ^ (64 - rem.val)) % 2 ^ 64 := by
    rw [lo_post, UScalar.cast_val_eq, hi2']; simp only [UScalarTy.numBits]
  step; step; step; step
  have hm0 : m0.val = if q.val = 0 then 2 ^ 64 - 1 else 0 := by
    rw [m0_post]; congr 1; simp [UScalar.eq_equiv]
  have hm1 : m1.val = if q.val = 1 then 2 ^ 64 - 1 else 0 := by
    rw [m1_post]; congr 1; simp [UScalar.eq_equiv]
  have hm2 : m2.val = if q.val = 2 then 2 ^ 64 - 1 else 0 := by
    rw [m2_post]; congr 1; simp [UScalar.eq_equiv]
  have hm3 : m3.val = if q.val = 3 then 2 ^ 64 - 1 else 0 := by
    rw [m3_post]; congr 1; simp [UScalar.eq_equiv]
  step; step; step; step; step; step; step; step; step; step
  have ht0 : t0.val = if q.val = 0 then hi.val else 0 := by
    rw [t0_post]; exact u64_and_mask hi m0 (q.val = 0) hm0
  have hi3 : i3.val = if q.val = 0 then lo.val else 0 := by
    rw [i3_post]; exact u64_and_mask lo m0 (q.val = 0) hm0
  have hi4 : i4.val = if q.val = 1 then hi.val else 0 := by
    rw [i4_post]; exact u64_and_mask hi m1 (q.val = 1) hm1
  have hi5 : i5.val = if q.val = 1 then lo.val else 0 := by
    rw [i5_post]; exact u64_and_mask lo m1 (q.val = 1) hm1
  have hi6 : i6.val = if q.val = 2 then hi.val else 0 := by
    rw [i6_post]; exact u64_and_mask hi m2 (q.val = 2) hm2
  have hi7 : i7.val = if q.val = 2 then lo.val else 0 := by
    rw [i7_post]; exact u64_and_mask lo m2 (q.val = 2) hm2
  have hi8 : i8.val = if q.val = 3 then hi.val else 0 := by
    rw [i8_post]; exact u64_and_mask hi m3 (q.val = 3) hm3
  have ht1 : t1.val = (if q.val = 0 then lo.val else 0) ||| (if q.val = 1 then hi.val else 0) := by
    rw [t1_post, UScalar.val_or, hi3, hi4]
  have ht2 : t2.val = (if q.val = 1 then lo.val else 0) ||| (if q.val = 2 then hi.val else 0) := by
    rw [t2_post, UScalar.val_or, hi5, hi6]
  have ht3 : t3.val = (if q.val = 2 then lo.val else 0) ||| (if q.val = 3 then hi.val else 0) := by
    rw [t3_post, UScalar.val_or, hi7, hi8]
  simp only [WP.spec_ok, expNegU256Threshold, ← mant_post, ← mant_post1, u256Val]
  have hm64 : mant.val < 2 ^ 64 := mant.bv.isLt
  have hcomb : hi.val * 2 ^ 64 + lo.val = mant.val * 2 ^ (64 - rem.val) := by
    rw [hhi, hlo]; exact hi_lo_combine mant.val rem.val hm64 hremlt
  have hsh_eq : shift.val = 64 * q.val + rem.val := by
    rw [hq, hrem]; exact (Nat.div_add_mod shift.val 64).symm
  by_cases hq0 : q.val = 0
  · have ht0' : t0.val = hi.val := by rw [ht0]; simp [hq0]
    have ht1' : t1.val = lo.val := by rw [ht1]; simp [hq0]
    have ht2' : t2.val = 0 := by rw [ht2]; simp [hq0]
    have ht3' : t3.val = 0 := by rw [ht3]; simp [hq0]
    rw [ht0', ht1', ht2', ht3']
    have hsh : shift.val = rem.val := by omega
    rw [hsh]
    have hpow : 2 ^ 192 = 2 ^ rem.val * (2 ^ (64 - rem.val) * 2 ^ 128) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hrhs : mant.val * 2 ^ 192 / 2 ^ rem.val = mant.val * 2 ^ (64 - rem.val) * 2 ^ 128 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm mant.val (2 ^ rem.val), Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]
      ring
    rw [hrhs, ← hcomb]; ring
  · by_cases hq1 : q.val = 1
    · have ht0' : t0.val = 0 := by rw [ht0]; simp [hq1]
      have ht1' : t1.val = hi.val := by rw [ht1]; simp [hq1]
      have ht2' : t2.val = lo.val := by rw [ht2]; simp [hq1]
      have ht3' : t3.val = 0 := by rw [ht3]; simp [hq1]
      rw [ht0', ht1', ht2', ht3']
      have hsh : shift.val = 64 + rem.val := by omega
      rw [hsh]
      have hpow : 2 ^ 192 = 2 ^ (64 + rem.val) * (2 ^ (64 - rem.val) * 2 ^ 64) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hrhs : mant.val * 2 ^ 192 / 2 ^ (64 + rem.val) = mant.val * 2 ^ (64 - rem.val) * 2 ^ 64 := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm mant.val (2 ^ (64 + rem.val)), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]
        ring
      rw [hrhs, ← hcomb]; ring
    · by_cases hq2 : q.val = 2
      · have ht0' : t0.val = 0 := by rw [ht0]; simp [hq2]
        have ht1' : t1.val = 0 := by rw [ht1]; simp [hq2]
        have ht2' : t2.val = hi.val := by rw [ht2]; simp [hq2]
        have ht3' : t3.val = lo.val := by rw [ht3]; simp [hq2]
        rw [ht0', ht1', ht2', ht3']
        have hsh : shift.val = 128 + rem.val := by omega
        rw [hsh]
        have hpow : 2 ^ 192 = 2 ^ (128 + rem.val) * 2 ^ (64 - rem.val) := by
          rw [← pow_add]; congr 1; omega
        have hrhs : mant.val * 2 ^ 192 / 2 ^ (128 + rem.val) = mant.val * 2 ^ (64 - rem.val) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm mant.val (2 ^ (128 + rem.val)), Nat.mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]
        rw [hrhs, ← hcomb]; ring
      · by_cases hq3 : q.val = 3
        · have ht0' : t0.val = 0 := by rw [ht0]; simp [hq3]
          have ht1' : t1.val = 0 := by rw [ht1]; simp [hq3]
          have ht2' : t2.val = 0 := by rw [ht2]; simp [hq3]
          have ht3' : t3.val = hi.val := by rw [ht3]; simp [hq3]
          rw [ht0', ht1', ht2', ht3']
          have hsh : shift.val = 192 + rem.val := by omega
          rw [hsh, pow_add, ← Nat.div_div_eq_div_mul,
            Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num)), hhi]
          ring
        · have ht0' : t0.val = 0 := by rw [ht0]; simp [hq0]
          have ht1' : t1.val = 0 := by rw [ht1]; simp [hq0, hq1]
          have ht2' : t2.val = 0 := by rw [ht2]; simp [hq1, hq2]
          have ht3' : t3.val = 0 := by rw [ht3]; simp [hq2, hq3]
          rw [ht0', ht1', ht2', ht3']
          have hq4 : 4 ≤ q.val := by omega
          have hsh256 : 256 ≤ shift.val := by omega
          have hlt : mant.val * 2 ^ 192 < 2 ^ shift.val := by
            calc mant.val * 2 ^ 192 < 2 ^ 64 * 2 ^ 192 := Nat.mul_lt_mul_of_pos_right hm64 (by norm_num)
              _ = 2 ^ 256 := by norm_num
              _ ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by norm_num) hsh256
          have hz : 0 * 2 ^ 192 + 0 * 2 ^ 128 + 0 * 2 ^ 64 + 0 = 0 := by norm_num
          rw [hz]
          exact (Nat.div_eq_of_lt hlt).symm

/-- Extracted branchless `fixed.lt_u256` refines exact 256-bit unsigned strict inequality. -/
@[step]
theorem fixed_lt_u256_spec (u0 u1 u2 u3 t0 t1 t2 t3 : U64) :
    fixed.lt_u256 u0 u1 u2 u3 t0 t1 t2 t3 ⦃ b =>
      b = decide (u256Val u0.val u1.val u2.val u3.val < u256Val t0.val t1.val t2.val t3.val) ⦄ := by
  unfold fixed.lt_u256
  simp only [WP.spec_ok]
  rw [Bool.eq_iff_iff]
  have hu0 : u0.val < 2 ^ 64 := u0.bv.isLt
  have hu1 : u1.val < 2 ^ 64 := u1.bv.isLt
  have hu2 : u2.val < 2 ^ 64 := u2.bv.isLt
  have hu3 : u3.val < 2 ^ 64 := u3.bv.isLt
  have ht0 : t0.val < 2 ^ 64 := t0.bv.isLt
  have ht1 : t1.val < 2 ^ 64 := t1.bv.isLt
  have ht2 : t2.val < 2 ^ 64 := t2.bv.isLt
  have ht3 : t3.val < 2 ^ 64 := t3.bv.isLt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UScalar.eq_equiv, UScalar.lt_equiv]
  dsimp only [u256Val]
  constructor
  · rintro (h | ⟨h0, h | ⟨h1, h | ⟨h2, h3⟩⟩⟩) <;> omega
  · intro h
    by_cases c0 : u0.val < t0.val
    · exact Or.inl c0
    · have q0 : u0.val = t0.val := by omega
      right; refine ⟨q0, ?_⟩
      by_cases c1 : u1.val < t1.val
      · exact Or.inl c1
      · have q1 : u1.val = t1.val := by omega
        right; refine ⟨q1, ?_⟩
        by_cases c2 : u2.val < t2.val
        · exact Or.inl c2
        · have q2 : u2.val = t2.val := by omega
          right; exact ⟨q2, by omega⟩

@[step]
theorem fixed_lt_exp_neg_u256_spec (x : U128) (u0 u1 u2 u3 : U64) :
    fixed.lt_exp_neg_u256 x u0 u1 u2 u3 ⦃ b =>
      b = decide (u256Val u0.val u1.val u2.val u3.val < expNegU256Threshold x.val) ⦄ := by
  unfold fixed.lt_exp_neg_u256
  step*

/-- **Tail non-zero theorem**: Across the entire `5.585 * sigma` Gaussian tail (`2^-141`, `k <= 203`,
i.e. every `x < 204 * LN2`), extracted `fixed.exp_neg_extended` has strictly positive mantissa
`>= 2^64 - LN2 > 2^62`, extracted `fixed.exp_neg_u256_threshold` produces a strictly positive
256-bit threshold, and `fixed.lt_exp_neg_u256 x 0 0 0 0` evaluates to `true`. -/
theorem exp_neg_nonzero_through_tail (x : U128) (hx : x.val < 204 * LN2) :
    (fixed.exp_neg_extended x ⦃ p => 2 ^ 64 - LN2 ≤ p.1.val ∧ 0 < p.1.val ∧ p.2.val ≤ 203 ⦄) ∧
    (fixed.exp_neg_u256_threshold x ⦃ t => 0 < u256Val t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val ⦄) ∧
    (fixed.lt_exp_neg_u256 x 0#u64 0#u64 0#u64 0#u64 ⦃ b => b = true ⦄) := by
  have hx_cap : x.val ≤ XCAP_EXT - 1 := by
    have : 204 * LN2 ≤ XCAP_EXT - 1 := by norm_num [LN2, XCAP_EXT]
    omega
  have hmin : min x.val (XCAP_EXT - 1) = x.val := Nat.min_eq_left hx_cap
  have hr : (Spec.reduce x.val).2 < LN2 := Nat.mod_lt _ (by norm_num [LN2])
  have hsm : 2 ^ 64 - LN2 < expNegSmall (Spec.reduce x.val).2 := expNegSmall_lower_bound _ hr
  have hmant_lb : 2 ^ 64 - LN2 ≤ (expNegExtended x.val).1 := by
    unfold expNegExtended
    rw [hmin]
    have : 2 ^ 64 - LN2 ≤ 2 ^ 64 - 1 := by norm_num [LN2]
    omega
  have hshift_ub : (expNegExtended x.val).2 ≤ 203 := by
    unfold expNegExtended Spec.reduce
    rw [hmin]
    have : x.val / LN2 < 204 := (Nat.div_lt_iff_lt_mul (by norm_num [LN2])).2 (by linarith)
    omega
  have hthr_pos : 0 < expNegU256Threshold x.val := by
    unfold expNegU256Threshold
    have hpow : 2 ^ (expNegExtended x.val).2 ≤ 2 ^ 203 :=
      Nat.pow_le_pow_right (by norm_num) hshift_ub
    have hge : 2 ^ 203 ≤ (expNegExtended x.val).1 * 2 ^ 192 := by
      have hm2 : 2 ^ 62 ≤ (expNegExtended x.val).1 := by
        have : 2 ^ 62 ≤ 2 ^ 64 - LN2 := by norm_num [LN2]
        omega
      calc 2 ^ 203 ≤ 2 ^ 62 * 2 ^ 192 := by norm_num
        _ ≤ (expNegExtended x.val).1 * 2 ^ 192 := Nat.mul_le_mul_right _ hm2
    exact Nat.div_pos (le_trans hpow hge) (Nat.pow_pos (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · refine WP.spec_mono (exp_neg_extended_spec x) fun p hp => ?_
    have hpos : 0 < 2 ^ 64 - LN2 := by norm_num [LN2]
    exact ⟨by rw [hp.1]; exact hmant_lb, by rw [hp.1]; omega, by rw [hp.2]; exact hshift_ub⟩
  · refine WP.spec_mono (fixed_exp_neg_u256_threshold_spec x) fun t ht => ?_
    rw [ht]; exact hthr_pos
  · refine WP.spec_mono (fixed_lt_exp_neg_u256_spec x 0#u64 0#u64 0#u64 0#u64) fun b hb => ?_
    rw [hb]
    have hz : u256Val (0#u64).val (0#u64).val (0#u64).val (0#u64).val = 0 := by simp [u256Val]
    rw [hz]
    exact decide_eq_true hthr_pos

/-- Extracted `gauss.trial_extended` refines `Spec.trialExtended` and ALWAYS outputs `|x| < 2^bits`. -/
@[step]
theorem gauss_trial_extended_spec (coef : U128) (bits : U32) (cand u0 u1 u2 u3 : U64)
    (hbits : bits.val ≤ 40) (hcoef : 2 ^ (2 * bits.val) * coef.val ≤ 2 ^ 128) :
    gauss.trial_extended coef bits cand u0 u1 u2 u3 ⦃ r =>
      r.1 = (Spec.trialExtended coef.val bits.val cand.val u0.val u1.val u2.val u3.val).1 ∧
      r.2.val = (Spec.trialExtended coef.val bits.val cand.val u0.val u1.val u2.val u3.val).2 ∧
      |r.2.val| < (2 : ℤ) ^ bits.val ⦄ := by
  unfold gauss.trial_extended
  have hpow : 2 ^ bits.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpow40 : 2 ^ bits.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hbits
  have hpos : 0 < 2 ^ bits.val := Nat.pow_pos (by norm_num)
  step
  have hi : i.val = 2 ^ bits.val := by
    rw [i_post, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
  clear i_post i_post1
  step; step
  have hm : m.val = cand.val % 2 ^ bits.val := by
    rw [m_post, UScalar.val_and, i1_post, hi, Nat.and_two_pow_sub_one_eq_mod]
  clear m_post m_post1
  have hmlt : m.val < 2 ^ bits.val := by rw [hm]; exact Nat.mod_lt _ hpos
  step
  have hi2 : i2.val = cand.val / 2 ^ bits.val := by rw [i2_post, Nat.shiftRight_eq_div_pow]
  clear i2_post i2_post1
  step
  have hsg : sign.val = cand.val / 2 ^ bits.val % 2 := by
    rw [sign_post, UScalar.val_and, hi2]; exact Nat.and_one_is_mod _
  clear sign_post sign_post1
  have hsg2 : sign.val < 2 := by rw [hsg]; exact Nat.mod_lt _ (by norm_num)
  step
  have h3 : i3.val = m.val := by
    rw [i3_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  step
  have h4 : i4.val = m.val := by
    rw [i4_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; scalar_tac
  clear i3_post i4_post
  have hmm' : m.val * m.val ≤ 2 ^ 80 := by
    calc m.val * m.val ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ 80 := by norm_num
  step
  have hm2 : m2.val = m.val * m.val := by rw [m2_post, h3, h4]
  step
  · rw [hm2]
    have : 2 ^ (2 * bits.val) * coef.val ≤ U128.max + 1 := by scalar_tac
    rcases Nat.eq_zero_or_pos coef.val with hc | hc
    · rw [hc]; simp
    · have : m.val * m.val < 2 ^ (2 * bits.val) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hmlt hmlt
      have := Nat.mul_lt_mul_of_pos_right this hc
      omega
  step
  have ha : a.val = m.val * m.val * coef.val / 2 ^ 32 := by
    rw [a_post, Nat.shiftRight_eq_div_pow, i5_post, hm2]
  clear a_post a_post1
  step
  have hmi_le : (m.val : ℤ) ≤ I64.max := by
    have : (2:ℤ) ^ 40 ≤ I64.max := by simp [I64.max, I64.numBits]
    have : (m.val : ℤ) < 2 ^ 40 := by exact_mod_cast (lt_of_lt_of_le hmlt hpow40)
    omega
  step with UScalar.hcast_inBounds_spec
  step with UScalar.hcast_inBounds_spec
  step; step
  have hs01 : (si.val = 0 ∨ si.val = 1) := by
    rw [si_post]; have : (sign.val : ℤ) < 2 := by exact_mod_cast hsg2
    omega
  have h7 := xor_neg_sign mi i6 i7 i7_post1 si.val hs01 (by rw [i6_post]; ring)
  have hmi0 : (0:ℤ) ≤ mi.val := by rw [mi_post]; positivity
  step
  · have hmx : (0:ℤ) ≤ I64.max := by simp [I64.max, I64.numBits]
    rcases hs01 with h | h <;> rw [h7, h] <;> simp <;> omega
  simp only [Spec.trialExtended, trialMag, trialSign, trialX, ← hm, ← hsg, ← ha, acc_post]
  have hxv : x.val = if sign.val = 1 then -(m.val : ℤ) else (m.val : ℤ) := by
    rw [x_post, h7]
    have hsi : si.val = (sign.val : ℤ) := si_post
    have hmv : mi.val = (m.val : ℤ) := mi_post
    rcases hs01 with h | h
    · have hs0 : sign.val = 0 := by omega
      simp [h, hs0, hmv]
    · have hs1 : sign.val = 1 := by omega
      simp [h, hs1, hmv]
  refine ⟨?_, hxv, ?_⟩
  · have e1 : (m = 0#u64) ↔ m.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    have e2 : (sign = 1#u64) ↔ sign.val = 1 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2]
    cases decide (u256Val u0.val u1.val u2.val u3.val < expNegU256Threshold a.val) <;>
    cases decide (m.val = 0) <;> cases decide (sign.val = 1) <;> rfl
  · rw [hxv]
    have hmltZ : (m.val : ℤ) < (2 : ℤ) ^ bits.val := by exact_mod_cast hmlt
    have hm0Z : (0 : ℤ) ≤ (m.val : ℤ) := Nat.cast_nonneg _
    split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

/-- Extracted `reject.accept_extended` refines `Spec.acceptExtended`. -/
@[step]
theorem reject_accept_extended_spec (a : I128) (u0 u1 u2 u3 : U64) :
    reject.accept_extended a u0 u1 u2 u3 ⦃ b =>
      b = Spec.acceptExtended a.val u0.val u1.val u2.val u3.val ⦄ := by
  unfold reject.accept_extended
  have hmin : I128.min = -2 ^ 127 := by simp [I128.min, I128.numBits]
  have hmax : I128.max = 2 ^ 127 - 1 := by simp [I128.max, I128.numBits]
  have hle : (a ≤ 0#i128) ↔ a.val ≤ 0 := IScalar.le_equiv a 0#i128
  have ha := a.hBounds
  step
  have hi : i.val = if a.val ≤ 0 then 1 else 0 := by
    rw [i_post]; by_cases h : a.val ≤ 0 <;> simp [h, hle]
  step
  all_goals try (have h0 : (0#i128).val = 0 := (by simp); rw [hi, h0]; split <;> omega)
  step; step
  have hap0 : i2.val = if a.val ≤ 0 then 0 else a.val := by
    have ea : a.val = a.bv.toInt := rfl
    have em : m.val = m.bv.toInt := rfl
    by_cases h : a.val ≤ 0
    · have hm1 : m.bv = BitVec.allOnes 128 := by
        apply BitVec.eq_of_toInt_eq; rw [← em, m_post, hi]; simp [h]
      have : i1.bv = 0#128 := by rw [i1_post, show (~~~m).bv = ~~~m.bv from rfl, hm1]; simp
      rw [i2_post]; show (a.bv &&& i1.bv).toInt = _; rw [this]; simp [h]
    · have hm1 : m.bv = 0#128 := by
        apply BitVec.eq_of_toInt_eq; rw [← em, m_post, hi]; simp [h]
      have : i1.bv = BitVec.allOnes 128 := by rw [i1_post, show (~~~m).bv = ~~~m.bv from rfl, hm1]; simp
      rw [i2_post]; show (a.bv &&& i1.bv).toInt = _; rw [this, BitVec.and_allOnes, ← ea]; simp [h]
  step
  have hap : ap.val = a.val.toNat := by
    rw [ap_post, IScalar.hcast_val_eq, hap0]
    by_cases h : a.val ≤ 0
    · simp [h]
    · have hb : (2 : ℤ) ^ (IScalarTy.I128.numBits - 1) = 2 ^ 127 := by simp [IScalarTy.numBits]
      simp only [h, ite_false]
      rw [Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits]; omega)]
  step
  simp only [Spec.acceptExtended, ← hap, acc_post]
  rw [decide_eq_decide.mpr hle]

/-- Extracted `checks.release_ada_proof_ok` holds iff BOTH `sig_ok` and `proof_ok` are true. -/
@[step]
theorem release_ada_proof_ok_iff (sig_ok proof_ok : Bool) :
    checks.release_ada_proof_ok sig_ok proof_ok ⦃ b =>
      b = true ↔ (sig_ok = true ∧ proof_ok = true) ⦄ := by
  unfold checks.release_ada_proof_ok
  cases sig_ok <;> cases proof_ok <;> simp

/-! ## 11. Bounded Round-3 Combine-Failure `RetryGuard` (`core/src/retry_fsm.rs`) -/

def RetryGuardInv (g : retry_fsm.RetryGuard) : Prop :=
  g.aborted = false ∧
  1 ≤ g.max_consecutive.val ∧
  g.max_consecutive.val ≤ MAX_CONSECUTIVE_COMBINE_FAILS ∧
  g.consecutive_combine_fails.val < g.max_consecutive.val

theorem MAX_CONSECUTIVE_COMBINE_FAILS_val :
    retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS.val = MAX_CONSECUTIVE_COMBINE_FAILS := by
  simp [retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS, MAX_CONSECUTIVE_COMBINE_FAILS]

@[step]
theorem retry_guard_new_valid :
    retry_fsm.retry_guard_new ⦃ g =>
      RetryGuardInv g ∧ g.consecutive_combine_fails.val = 0 ∧
      g.max_consecutive.val = MAX_CONSECUTIVE_COMBINE_FAILS ⦄ := by
  unfold retry_fsm.retry_guard_new
  simp only [WP.spec_ok, RetryGuardInv, MAX_CONSECUTIVE_COMBINE_FAILS_val,
    MAX_CONSECUTIVE_COMBINE_FAILS]
  decide

@[step]
theorem retry_record_combine_fail_spec (g : retry_fsm.RetryGuard) :
    retry_fsm.retry_record_combine_fail g ⦃ res =>
      (∀ g', res = some g' →
        RetryGuardInv g ∧ RetryGuardInv g' ∧
        g'.consecutive_combine_fails.val = g.consecutive_combine_fails.val + 1 ∧
        g'.max_consecutive = g.max_consecutive) ∧
      (res = none ↔
        ¬ RetryGuardInv g ∨ g.consecutive_combine_fails.val + 1 ≥ g.max_consecutive.val) ⦄ := by
  unfold retry_fsm.retry_record_combine_fail
  have hmax := MAX_CONSECUTIVE_COMBINE_FAILS_val
  cases hab : g.aborted
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hz : g.max_consecutive = 0#u32
    · have hz' : g.max_consecutive.val = 0 := (UScalar.eq_equiv g.max_consecutive 0#u32).mp hz
      simp [hz, RetryGuardInv, hz']
    · have hz' : g.max_consecutive.val ≠ 0 :=
        fun h => hz ((UScalar.eq_equiv g.max_consecutive 0#u32).mpr h)
      simp only [hz, ite_false]
      by_cases hgt : g.max_consecutive > retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS
      · have hgt' : g.max_consecutive.val > MAX_CONSECUTIVE_COMBINE_FAILS := by
          rw [← hmax]; exact (UScalar.lt_equiv retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS g.max_consecutive).mp hgt
        simp [hgt, RetryGuardInv]; omega
      · have hle' : g.max_consecutive.val ≤ MAX_CONSECUTIVE_COMBINE_FAILS := by
          have : ¬ (retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS.val < g.max_consecutive.val) := hgt
          rw [hmax] at this; omega
        simp only [hgt, ite_false]
        step
        by_cases hge : g.consecutive_combine_fails ≥ i
        · have hge' : g.consecutive_combine_fails.val ≥ g.max_consecutive.val - 1 := by
            have : i.val ≤ g.consecutive_combine_fails.val := hge
            omega
          simp [hge, RetryGuardInv]; omega
        · have hlt' : g.consecutive_combine_fails.val < g.max_consecutive.val - 1 := by
            have : ¬ (i.val ≤ g.consecutive_combine_fails.val) := hge
            omega
          simp only [hge, ite_false]
          step
          simp only [WP.spec_ok, RetryGuardInv, Option.some.injEq, reduceCtorEq, false_iff,
            not_or, not_not]
          refine ⟨fun g' hg' => ?_, ?_, ?_⟩
          · subst hg'
            dsimp only
            refine ⟨⟨hab, by omega, hle', by omega⟩, ⟨rfl, by omega, hle', by omega⟩, by omega, rfl⟩
          · exact ⟨hab, by omega, hle', by omega⟩
          · omega
  · simp [RetryGuardInv, hab]

@[step]
theorem retry_record_combine_ok_spec (g : retry_fsm.RetryGuard) :
    retry_fsm.retry_record_combine_ok g ⦃ res =>
      (∀ g', res = some g' →
        RetryGuardInv g' ∧ g'.consecutive_combine_fails.val = 0 ∧
        g'.max_consecutive = g.max_consecutive) ∧
      (res = none ↔
        g.aborted = true ∨ g.max_consecutive.val = 0 ∨
        g.max_consecutive.val > MAX_CONSECUTIVE_COMBINE_FAILS) ⦄ := by
  unfold retry_fsm.retry_record_combine_ok
  have hmax := MAX_CONSECUTIVE_COMBINE_FAILS_val
  cases hab : g.aborted
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hz : g.max_consecutive = 0#u32
    · have hz' : g.max_consecutive.val = 0 := (UScalar.eq_equiv g.max_consecutive 0#u32).mp hz
      simp [hz, hz']
    · have hz' : g.max_consecutive.val ≠ 0 :=
        fun h => hz ((UScalar.eq_equiv g.max_consecutive 0#u32).mpr h)
      simp only [hz, ite_false]
      by_cases hgt : g.max_consecutive > retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS
      · have hgt' : g.max_consecutive.val > MAX_CONSECUTIVE_COMBINE_FAILS := by
          rw [← hmax]; exact (UScalar.lt_equiv retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS g.max_consecutive).mp hgt
        simp [hgt]; omega
      · have hle' : g.max_consecutive.val ≤ MAX_CONSECUTIVE_COMBINE_FAILS := by
          have : ¬ (retry_fsm.MAX_CONSECUTIVE_COMBINE_FAILS.val < g.max_consecutive.val) := hgt
          rw [hmax] at this; omega
        simp only [hgt, ite_false, WP.spec_ok, RetryGuardInv, Option.some.injEq, reduceCtorEq]
        refine ⟨fun g' hg' => ?_, ?_⟩
        · subst hg'
          dsimp only
          exact ⟨⟨rfl, by omega, hle', by simp; omega⟩, rfl, rfl⟩
        · simp [hab]; omega
  · simp [hab]

/-- Iterated execution of `k` consecutive `retry_record_combine_fail` steps. -/
def retryFailSteps : ℕ → retry_fsm.RetryGuard → Result (Option retry_fsm.RetryGuard)
  | 0, g => ok (some g)
  | k + 1, g => do
      let r ← retry_fsm.retry_record_combine_fail g
      match r with
      | none => ok none
      | some g' => retryFailSteps k g'

private theorem retry_fail_steps_general :
    ∀ k g, RetryGuardInv g →
      retryFailSteps k g ⦃ res =>
        (k ≥ g.max_consecutive.val - g.consecutive_combine_fails.val → res = none) ∧
        (k < g.max_consecutive.val - g.consecutive_combine_fails.val →
          ∃ g', res = some g' ∧ RetryGuardInv g' ∧
            g'.consecutive_combine_fails.val = g.consecutive_combine_fails.val + k ∧
            g'.max_consecutive = g.max_consecutive) ⦄
  | 0, g, hinv => by
      simp only [retryFailSteps, WP.spec_ok]
      refine ⟨fun h => by exfalso; exact absurd h (by unfold RetryGuardInv at hinv; omega),
              fun _ => ⟨g, rfl, hinv, by omega, rfl⟩⟩
  | k + 1, g, hinv => by
      simp only [retryFailSteps]
      step with retry_record_combine_fail_spec g
      cases r with
      | none =>
        simp only [WP.spec_ok]
        have hge : g.consecutive_combine_fails.val + 1 ≥ g.max_consecutive.val := by
          rcases r_post1.mp rfl with hbad | hge
          · exact absurd hinv hbad
          · exact hge
        exact ⟨fun _ => trivial, fun hlt => by omega⟩
      | some g' =>
        obtain ⟨_, hinv', hinc, hmax⟩ := r_post g' rfl
        have hih := retry_fail_steps_general k g' hinv'
        refine WP.spec_mono hih fun res hres => ?_
        rw [hinc, hmax] at hres
        refine ⟨fun hge => hres.1 (by omega), fun hlt => ?_⟩
        obtain ⟨g'', h1, h2, h3, h4⟩ := hres.2 (by omega)
        exact ⟨g'', h1, h2, by omega, h4⟩

/-- **Bounded Combine-Failure Retry Theorem**: Starting from `retry_fsm.retry_guard_new`,
at most 15 consecutive Round-3 combine failures can succeed, and the 16th consecutive
failure (any `k >= MAX_CONSECUTIVE_COMBINE_FAILS = 16`) MUST return `none` (abort). -/
theorem retry_guard_bounds_combine_failures (k : ℕ) :
    (do let g0 ← retry_fsm.retry_guard_new; retryFailSteps k g0) ⦃ res =>
      (k ≥ MAX_CONSECUTIVE_COMBINE_FAILS → res = none) ∧
      (k < MAX_CONSECUTIVE_COMBINE_FAILS →
        ∃ g', res = some g' ∧ RetryGuardInv g' ∧
          g'.consecutive_combine_fails.val = k ∧
          g'.max_consecutive.val = MAX_CONSECUTIVE_COMBINE_FAILS) ⦄ := by
  step with retry_guard_new_valid
  have hgen := retry_fail_steps_general k g0 g0_post
  refine WP.spec_mono hgen fun res hres => ?_
  rw [g0_post1, ‹g0.max_consecutive.val = MAX_CONSECUTIVE_COMBINE_FAILS›, Nat.sub_zero] at hres
  refine ⟨hres.1, fun hlt => ?_⟩
  obtain ⟨g', h1, h2, h3, h4⟩ := hres.2 hlt
  exact ⟨g', h1, h2, by omega, by rw [h4, ‹g0.max_consecutive.val = MAX_CONSECUTIVE_COMBINE_FAILS›]⟩

/-! ## 12. DKG Subset Echo & Verifiable Complaint Framing Prevention (`core/src/dkg_fsm.rs`) -/

/-- Extracted `dkg_fsm.dkg_subset_echo_ok` holds iff all three subset invariants hold. -/
@[step]
theorem dkg_subset_echo_ok_iff (seed_ok opens_ok agree_ok : Bool) :
    dkg_fsm.dkg_subset_echo_ok seed_ok opens_ok agree_ok ⦃ b =>
      b = true ↔ (seed_ok = true ∧ opens_ok = true ∧ agree_ok = true) ⦄ := by
  unfold dkg_fsm.dkg_subset_echo_ok
  cases seed_ok <;> cases opens_ok <;> cases agree_ok <;> simp

/-- **2-of-3 DKG Leader-Framing Impossibility**: Whenever the Round-3 seed openings verify
(`seeds_open_cmts = true`) and the non-leader subset member's `t_I` matches `A * s_I`
(`member_t_ok = true`), extracted `dkg_fsm.dkg_resolve_subset_complaint` NEVER blames
the honest member, and attributes `BlameLeader` whenever the leader's `t_I` diverges. -/
theorem dkg_complaint_prevents_leader_framing (leader_t_ok : Bool) :
    (do
      let v ← dkg_fsm.dkg_resolve_subset_complaint true leader_t_ok true
      let blamed ← dkg_fsm.dkg_member_blamed v
      ok (v, blamed)) ⦃ p =>
      p.2 = false ∧
      (leader_t_ok = false → p.1 = dkg_fsm.ComplaintVerdict.BlameLeader) ∧
      (leader_t_ok = true → p.1 = dkg_fsm.ComplaintVerdict.Consistent) ⦄ := by
  unfold dkg_fsm.dkg_resolve_subset_complaint dkg_fsm.dkg_member_blamed
  cases leader_t_ok <;> simp

/-- Extracted `dkg_fsm.dkg_resolve_subset_complaint` rejects any complaint whose seed openings
fail to open the committed Round-3 subset seed commitments. -/
theorem dkg_complaint_requires_valid_seed_openings (leader_t_ok member_t_ok : Bool) :
    dkg_fsm.dkg_resolve_subset_complaint false leader_t_ok member_t_ok ⦃ v =>
      v = dkg_fsm.ComplaintVerdict.InvalidComplaint ⦄ := by
  unfold dkg_fsm.dkg_resolve_subset_complaint
  simp

end PebbleExtracted.Proofs
