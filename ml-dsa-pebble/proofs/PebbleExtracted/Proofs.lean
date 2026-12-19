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
in `[-4190208, 4190208]` for every `r < Q` with zero branches. -/
@[step]
theorem checks_center_spec (r : U32) (hr : r.val < q) :
    checks.center r ⦃ x => x.val = Spec.center r.val ∧ -4190208 ≤ x.val ∧ x.val ≤ 4190208 ⦄ := by
  unfold checks.center
  have hQ := Q_val
  have hQH := Q_HALF_val
  have hr' : r.val < 8380417 := hr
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
  simp only [Spec.center, Spec.q]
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
    checks.reduce_signed x ⦃ r => r.val = Spec.reduceSigned x.val ∧ r.val < q ⦄ := by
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
  simp only [WP.spec_ok, IScalar.hcast_val_eq, UScalarTy.numBits, Spec.reduceSigned, Spec.q]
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
theorem fixed_reduce_spec (x : U128) (hx : x.val < XCAP) :
    fixed.reduce x ⦃ p => p.1.val = (Spec.reduce x.val).1 ∧ p.2.val = (Spec.reduce x.val).2 ⦄ := by
  unfold fixed.reduce
  have hL := LN2_val
  have hE := LOG2E_val
  have hb := reduce_k0_bounds x.val (by simpa using hx)
  have hdiv : x.val >>> 32 = x.val / 2 ^ 32 := Nat.shiftRight_eq_div_pow _ _
  have hX : XCAP = 2361183241434822606848 := rfl
  have ha : x.val / 2 ^ 32 < 2 ^ 39 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by rw [hX] at hx; omega)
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
  rw [hX] at hx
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
  st.max_epochs.val ≤ Spec.MAX_Q_SIGN ∧
  (st.active = true → st.spent_epoch.val < st.epoch.val)

theorem MAX_Q_SIGN_val : epoch_fsm.MAX_Q_SIGN.val = Spec.MAX_Q_SIGN := by
  simp [epoch_fsm.MAX_Q_SIGN, Spec.MAX_Q_SIGN]

/-- Extracted `epoch_fsm.epoch_new` establishes `EpochInv` iff `1 ≤ max_epochs ≤ MAX_Q_SIGN`. -/
theorem epoch_new_establishes_inv (max_epochs : U64) :
    epoch_fsm.epoch_new max_epochs ⦃ res =>
      (∀ st, res = some st → EpochInv st ∧ st.epoch.val = 0 ∧ st.halted = false) ∧
      (res = none ↔ max_epochs.val < 1 ∨ Spec.MAX_Q_SIGN < max_epochs.val) ⦄ := by
  unfold epoch_fsm.epoch_new
  have hM := MAX_Q_SIGN_val
  by_cases h1 : max_epochs < 1#u64
  · have h1' : max_epochs.val < 1 := h1
    simp [h1, h1']
  · have h1' : ¬ max_epochs.val < 1 := h1
    simp only [h1, ite_false]
    by_cases h2 : max_epochs > epoch_fsm.MAX_Q_SIGN
    · have h2' : Spec.MAX_Q_SIGN < max_epochs.val := by
        have : epoch_fsm.MAX_Q_SIGN.val < max_epochs.val := h2; omega
      simp [h2, h2']
    · have h2' : max_epochs.val ≤ Spec.MAX_Q_SIGN := by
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

/-- Extracted `params.valid_sigma` holds iff `2 ≤ sigma < 2^20`. -/
@[step]
theorem params_valid_sigma_iff (σ : U64) :
    params.valid_sigma σ ⦃ b => b = true ↔ (2 ≤ σ.val ∧ σ.val < 1048576) ⦄ := by
  unfold params.valid_sigma
  have hM : params.MAX_SIGMA.val = 1048576 := by simp [params.MAX_SIGMA]
  split_ifs <;> simp_all [UScalar.le_equiv, UScalar.lt_equiv, hM] <;> omega

/-- Extracted `params.ad_verify_norm_sq_ok` checks the exact `k`-part bound using `sigma1`. -/
@[step]
theorem params_ad_verify_norm_sq_ok_spec (sq : U128) (sigma1 : U64) (t k : U32)
    (hsq : sq.val ≤ 1000000000000000000000000000000)
    (hs1 : sigma1.val < 1048576) (ht : t.val ≤ 16) (hk : k.val ≤ 16) :
    params.ad_verify_norm_sq_ok sq sigma1 t k ⦃ b =>
      b = decide (sq.val * 10000 ≤ 2809 * sigma1.val * sigma1.val * t.val * k.val * 256) ⦄ := by
  unfold params.ad_verify_norm_sq_ok
  have hng : ¬ sq > 1000000000000000000000000000000#u128 := by
    intro hc; have : 1000000000000000000000000000000 < sq.val := hc; omega
  simp only [hng, ite_false]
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

/-- **Weak AD-Binding guard (extracted Rust)**: Extracted `params.approved_pebble_ada` returns `none`
for ALL `level ≠ 44` (including ML-DSA-65 and ML-DSA-87), and EVERY accepted `CoreParams` has
`level = 44, k = l = 4, sigma_ad = 105424`, and passes extracted `params.params_valid`. -/
theorem params_approved_pebble_ada_only_44 (level t n : U32) :
    params.approved_pebble_ada level t n ⦃ res =>
      (level.val ≠ 44 → res = none) ∧
      (∀ p, res = some p →
        p.level.val = 44 ∧ p.k.val = 4 ∧ p.l.val = 4 ∧
        p.sigma_ad.val = 105424 ∧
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
    all_goals refine ⟨rfl, rfl, rfl, by simp [params.ADA_44_SIGMA_AD], ?_, ?_⟩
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

/-- ML-DSA-44 (`T = 2`): Separate-(k, l, n) Weak AD-Binding holds for `k = l = 4, σ_ad = 105424`. -/
theorem ada_binding_kl_separate_44_T2 :
    adaBindingKL 4 4 256 128 12000 2 105424 ∧ adaBindingKLHalf 4 4 256 128 12000 2 105424 := by
  apply ada_binding_kl_of_equal_dim 4 256 128 (by norm_num) (by norm_num) 12000 2 105424 (by norm_num)
  nlinarith [sqrt_two_lt]

/-- ML-DSA-44 (`T = 3`): Separate-(k, l, n) Weak AD-Binding holds for `k = l = 4, σ_ad = 105424`. -/
theorem ada_binding_kl_separate_44_T3 :
    adaBindingKL 4 4 256 128 9798 3 105424 ∧ adaBindingKLHalf 4 4 256 128 9798 3 105424 := by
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

/-- ML-DSA-65 (`k = 6, l = 5, T = 2`, even with width `σ_ad = 294564`):
`R₁^(6·256) / σ_ad^(5·256) > 1`, so Weak AD-Binding FAILS! -/
theorem ada_binding_kl_fails_65_T2 :
    ¬ adaBindingKL 6 5 256 192 26000 2 294564 ∧ ¬ adaBindingKLHalf 6 5 256 192 26000 2 294564 := by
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

/-- ML-DSA-65 (`k = 6, l = 5, T = 3, σ_ad = 294552`): Weak AD-Binding fails because `k > l`. -/
theorem ada_binding_kl_fails_65_T3 :
    ¬ adaBindingKL 6 5 256 192 21228 3 294552 ∧ ¬ adaBindingKLHalf 6 5 256 192 21228 3 294552 := by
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

/-- ML-DSA-87 (`k = 8, l = 7, T = 2, σ_ad = 294564`): Weak AD-Binding fails because `k > l`. -/
theorem ada_binding_kl_fails_87_T2 :
    ¬ adaBindingKL 8 7 256 256 26000 2 294564 ∧ ¬ adaBindingKLHalf 8 7 256 256 26000 2 294564 := by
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

/-- ML-DSA-87 (`k = 8, l = 7, T = 3, σ_ad = 294552`): Weak AD-Binding fails because `k > l`. -/
theorem ada_binding_kl_fails_87_T3 :
    ¬ adaBindingKL 8 7 256 256 21228 3 294552 ∧ ¬ adaBindingKLHalf 8 7 256 256 21228 3 294552 := by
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
separate `(k, l, n)` exponents (`k = l = 4, n = 256, σ_ad = 105424`). -/
theorem approved_pebble_ada_implies_ada_binding_kl (level t n : U32) :
    params.approved_pebble_ada level t n ⦃ res =>
      ∀ p, res = some p →
        adaBindingKL p.k.val p.l.val 256 128 (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ∧
        adaBindingKLHalf p.k.val p.l.val 256 128 (p.sigma1.val : ℝ) (p.t.val : ℝ) (p.sigma_ad.val : ℝ) ⦄ := by
  have h := params_approved_pebble_ada_only_44 level t n
  refine WP.spec_mono h fun res hres p hp => ?_
  obtain ⟨_, hk, hl, hsad, hcases, _⟩ := hres.2 p hp
  rw [hk, hl, hsad]
  rcases hcases with ⟨ht, _, hs1⟩ | ⟨ht, _, hs1⟩
  · rw [ht, hs1]; norm_num; exact ada_binding_kl_separate_44_T2
  · rw [ht, hs1]; norm_num; exact ada_binding_kl_separate_44_T3

end PebbleExtracted.Proofs
