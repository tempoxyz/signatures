import MlDsaExtracted.Types
import MlDsaExtracted.Funs

namespace MlDsaExtracted.Proofs

open Aeneas Aeneas.Std Aeneas.Std.Mono Result
open ml_dsa_extract_harness

/-! ## Helper lemmas for monomorphized stdlib primitives -/

private theorem to_slice_val {T : Type} {N : Usize} (a : Array T N) :
    (Array.to_slice a).val = a.val := by
  simp [Array.to_slice, Slice.from_val]

private theorem ctEqList_of_decide {T : Type} [DecidableEq T]
    (f : T → T → Result ctutils.choice.Choice)
    (hf : ∀ x y, f x y = ok ⟨decide (x = y)⟩) :
    ∀ (xs ys : List T), ctEqList f xs ys = ok (decide (xs = ys))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [ctEqList, hf, ctEqList_of_decide f hf xs ys]
    by_cases h : x = y
    · subst h; simp
    · simp [h]

private theorem ha_ct_eq_u8 {N : Usize} (a b : Array U8 N) :
    ha_ct_eq a b = ok ⟨decide (a = b)⟩ := by
  unfold ha_ct_eq MonoCtEq.ct_eq
  dsimp [instMonoCtEqArray]
  rw [ctEqList_of_decide MonoCtEq.ct_eq (fun _ _ => rfl)]
  simp [Array.eq_iff]

private theorem ha_ct_eq_u32 {N : Usize} (a b : Array U32 N) :
    ha_ct_eq a b = ok ⟨decide (a = b)⟩ := by
  unfold ha_ct_eq MonoCtEq.ct_eq
  dsimp [instMonoCtEqArray]
  rw [ctEqList_of_decide MonoCtEq.ct_eq (fun _ _ => rfl)]
  simp [Array.eq_iff]

private theorem slice_ct_eq_poly (a b : Slice module_lattice.algebra.Polynomial) :
    slice_ct_eq a b = ok ⟨decide (a.val = b.val)⟩ := by
  unfold slice_ct_eq MonoCtEq.ct_eq
  dsimp [instMonoCtEqSlice]
  by_cases hlen : a.length = b.length
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpoly : ∀ x y : module_lattice.algebra.Polynomial,
        (MonoCtEq.ct_eq x y : Result ctutils.choice.Choice) = ok ⟨decide (x = y)⟩ := fun x y => by
      simpa [ha_ct_eq] using ha_ct_eq_u32 x y
    rw [ctEqList_of_decide _ hpoly, bind_ok]
  · have hne : a.val ≠ b.val := fun h => hlen (by simp [Slice.length, h])
    simp [hlen, hne]

private theorem eqList_of_decide {T : Type} [DecidableEq T]
    (f : T → T → Result Bool)
    (hf : ∀ x y, f x y = ok (decide (x = y))) :
    ∀ (xs ys : List T), eqList f xs ys = ok (decide (xs = ys))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [eqList, hf, bind_ok]
    by_cases h : x = y
    · subst h; simp [eqList_of_decide f hf xs ys]
    · simp [h]

private theorem ha_eq_of_decide {T : Type} [DecidableEq T] [MonoPartialEq T T] {N : Usize}
    (a b : Array T N)
    (hf : ∀ x y : T, (MonoPartialEq.eq x y : Result Bool) = ok (decide (x = y))) :
    ha_eq a b = ok (decide (a = b)) := by
  unfold ha_eq MonoPartialEq.eq
  dsimp [instMonoPartialEqArray]
  rw [eqList_of_decide _ hf]
  simp [Array.eq_iff]

private theorem ha_eq_u8 {N : Usize} (a b : Array U8 N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_of_decide a b (fun x y => by
    show ok (x == y) = ok (decide (x = y))
    by_cases h : x = y <;> simp [h])

private theorem ha_eq_u32 {N : Usize} (a b : Array U32 N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_of_decide a b (fun x y => by
    show ok (x == y) = ok (decide (x = y))
    by_cases h : x = y <;> simp [h])

private theorem ha_eq_bool {N : Usize} (a b : Array Bool N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_of_decide a b (fun x y => by
    show ok (x == y) = ok (decide (x = y))
    cases x <;> cases y <;> rfl)

private theorem ha_eq_poly {N : Usize} (a b : Array module_lattice.algebra.Polynomial N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_of_decide a b (fun x y => by simpa [ha_eq] using ha_eq_u32 x y)

private theorem ha_eq_array_bool {M N : Usize} (a b : Array (Array Bool M) N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_of_decide a b (fun x y => by simpa [ha_eq] using ha_eq_bool x y)

/-! ## Headline Theorems on Extracted RustCrypto ml-dsa (FIPS 204: ML-DSA-44, 65, 87) -/

/-- 1. ml_dsa_44_sk_to_seed returns the exact 32-byte seed. -/
theorem ml_dsa_44_sk_to_seed_exact (sk : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_to_seed sk = ok sk.seed.inner := rfl

/-- 2. ml_dsa_65_sk_to_seed returns the exact 32-byte seed. -/
theorem ml_dsa_65_sk_to_seed_exact (sk : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_to_seed sk = ok sk.seed.inner := rfl

/-- 3. ml_dsa_87_sk_to_seed returns the exact 32-byte seed. -/
theorem ml_dsa_87_sk_to_seed_exact (sk : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_to_seed sk = ok sk.seed.inner := rfl

/-- 4. ml_dsa_44_esk_ct_eq compares all 6 canonical key components (rho, K, tr, s1, s2, t0). -/
theorem ml_dsa_44_esk_ct_eq_exact (a b : ml_dsa.signing.ExpandedSigningKey) :
    ml_dsa_44_esk_ct_eq a b =
      ok ⟨decide (a.rho = b.rho ∧ a.K = b.K ∧ a.tr = b.tr ∧
                  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.t0 = b.t0)⟩ := by
  unfold ml_dsa_44_esk_ct_eq
    ml_dsa.signing.ExpandedSigningKey.Insts.CtutilsTraitsCt_eqCtEqExpandedSigningKeyMlDsa44.ct_eq
    module_lattice.algebra.Vector.Insts.CtutilsTraitsCt_eqCtEqVectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.ct_eq
    ha_as_slice choice_and
  simp only [bind_ok, ha_ct_eq_u8, slice_ct_eq_poly, to_slice_val, ← Array.eq_iff]
  by_cases h1 : a.rho = b.rho <;> by_cases h2 : a.K = b.K <;>
    by_cases h3 : a.tr = b.tr <;> by_cases h4 : a.s1 = b.s1 <;>
    by_cases h5 : a.s2 = b.s2 <;> by_cases h6 : a.t0 = b.t0 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- 5. ml_dsa_65_esk_ct_eq compares all 6 canonical key components (rho, K, tr, s1, s2, t0). -/
theorem ml_dsa_65_esk_ct_eq_exact (a b : ml_dsa.signing.ExpandedSigningKey_1) :
    ml_dsa_65_esk_ct_eq a b =
      ok ⟨decide (a.rho = b.rho ∧ a.K = b.K ∧ a.tr = b.tr ∧
                  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.t0 = b.t0)⟩ := by
  unfold ml_dsa_65_esk_ct_eq
    ml_dsa.signing.ExpandedSigningKey_1.Insts.CtutilsTraitsCt_eqCtEqExpandedSigningKey_1MlDsa65.ct_eq
    module_lattice.algebra.Vector_1.Insts.CtutilsTraitsCt_eqCtEqVector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.ct_eq
    module_lattice.algebra.Vector_2.Insts.CtutilsTraitsCt_eqCtEqVector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.ct_eq
    ha_as_slice choice_and
  simp only [bind_ok, ha_ct_eq_u8, slice_ct_eq_poly, to_slice_val, ← Array.eq_iff]
  by_cases h1 : a.rho = b.rho <;> by_cases h2 : a.K = b.K <;>
    by_cases h3 : a.tr = b.tr <;> by_cases h4 : a.s1 = b.s1 <;>
    by_cases h5 : a.s2 = b.s2 <;> by_cases h6 : a.t0 = b.t0 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- 6. ml_dsa_87_esk_ct_eq compares all 6 canonical key components (rho, K, tr, s1, s2, t0). -/
theorem ml_dsa_87_esk_ct_eq_exact (a b : ml_dsa.signing.ExpandedSigningKey_2) :
    ml_dsa_87_esk_ct_eq a b =
      ok ⟨decide (a.rho = b.rho ∧ a.K = b.K ∧ a.tr = b.tr ∧
                  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.t0 = b.t0)⟩ := by
  unfold ml_dsa_87_esk_ct_eq
    ml_dsa.signing.ExpandedSigningKey_2.Insts.CtutilsTraitsCt_eqCtEqExpandedSigningKey_2MlDsa87.ct_eq
    module_lattice.algebra.Vector_3.Insts.CtutilsTraitsCt_eqCtEqVector_3BaseFieldUInt_20UInt_10UInt_5UTermB1B1B1.ct_eq
    module_lattice.algebra.Vector_4.Insts.CtutilsTraitsCt_eqCtEqVector_4BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.ct_eq
    ha_as_slice choice_and
  simp only [bind_ok, ha_ct_eq_u8, slice_ct_eq_poly, to_slice_val, ← Array.eq_iff]
  by_cases h1 : a.rho = b.rho <;> by_cases h2 : a.K = b.K <;>
    by_cases h3 : a.tr = b.tr <;> by_cases h4 : a.s1 = b.s1 <;>
    by_cases h5 : a.s2 = b.s2 <;> by_cases h6 : a.t0 = b.t0 <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- 7. ml_dsa_44_sk_ct_eq checks expanded key components and 32-byte seed in constant time. -/
theorem ml_dsa_44_sk_ct_eq_exact (a b : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_ct_eq a b =
      ok ⟨decide (a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
                  a.expanded_key.inner.K = b.expanded_key.inner.K ∧
                  a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
                  a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
                  a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
                  a.expanded_key.inner.t0 = b.expanded_key.inner.t0 ∧
                  a.seed.inner = b.seed.inner)⟩ := by
  unfold ml_dsa_44_sk_ct_eq
    ml_dsa.signing.SigningKey.Insts.CtutilsTraitsCt_eqCtEqSigningKeyMlDsa44.ct_eq
    module_lattice.maybe_box.MaybeBox.Insts.CoreOpsDerefDeref.deref
    module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref
  have hesk := ml_dsa_44_esk_ct_eq_exact a.expanded_key.inner b.expanded_key.inner
  unfold ml_dsa_44_esk_ct_eq at hesk
  simp only [bind_ok, hesk, ha_ct_eq_u8, choice_and]
  by_cases h1 : a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
      a.expanded_key.inner.K = b.expanded_key.inner.K ∧
      a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
      a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
      a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
      a.expanded_key.inner.t0 = b.expanded_key.inner.t0 <;>
    by_cases h2 : a.seed.inner = b.seed.inner <;> simp [h1, h2]

/-- 8. ml_dsa_65_sk_ct_eq checks expanded key components and 32-byte seed in constant time. -/
theorem ml_dsa_65_sk_ct_eq_exact (a b : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_ct_eq a b =
      ok ⟨decide (a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
                  a.expanded_key.inner.K = b.expanded_key.inner.K ∧
                  a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
                  a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
                  a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
                  a.expanded_key.inner.t0 = b.expanded_key.inner.t0 ∧
                  a.seed.inner = b.seed.inner)⟩ := by
  unfold ml_dsa_65_sk_ct_eq
    ml_dsa.signing.SigningKey_1.Insts.CtutilsTraitsCt_eqCtEqSigningKey_1MlDsa65.ct_eq
    module_lattice.maybe_box.MaybeBox_5.Insts.CoreOpsDerefDeref.deref
    module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref
  have hesk := ml_dsa_65_esk_ct_eq_exact a.expanded_key.inner b.expanded_key.inner
  unfold ml_dsa_65_esk_ct_eq at hesk
  simp only [bind_ok, hesk, ha_ct_eq_u8, choice_and]
  by_cases h1 : a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
      a.expanded_key.inner.K = b.expanded_key.inner.K ∧
      a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
      a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
      a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
      a.expanded_key.inner.t0 = b.expanded_key.inner.t0 <;>
    by_cases h2 : a.seed.inner = b.seed.inner <;> simp [h1, h2]

/-- 9. ml_dsa_87_sk_ct_eq checks expanded key components and 32-byte seed in constant time. -/
theorem ml_dsa_87_sk_ct_eq_exact (a b : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_ct_eq a b =
      ok ⟨decide (a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
                  a.expanded_key.inner.K = b.expanded_key.inner.K ∧
                  a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
                  a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
                  a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
                  a.expanded_key.inner.t0 = b.expanded_key.inner.t0 ∧
                  a.seed.inner = b.seed.inner)⟩ := by
  unfold ml_dsa_87_sk_ct_eq
    ml_dsa.signing.SigningKey_2.Insts.CtutilsTraitsCt_eqCtEqSigningKey_2MlDsa87.ct_eq
    module_lattice.maybe_box.MaybeBox_10.Insts.CoreOpsDerefDeref.deref
    module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref
  have hesk := ml_dsa_87_esk_ct_eq_exact a.expanded_key.inner b.expanded_key.inner
  unfold ml_dsa_87_esk_ct_eq at hesk
  simp only [bind_ok, hesk, ha_ct_eq_u8, choice_and]
  by_cases h1 : a.expanded_key.inner.rho = b.expanded_key.inner.rho ∧
      a.expanded_key.inner.K = b.expanded_key.inner.K ∧
      a.expanded_key.inner.tr = b.expanded_key.inner.tr ∧
      a.expanded_key.inner.s1 = b.expanded_key.inner.s1 ∧
      a.expanded_key.inner.s2 = b.expanded_key.inner.s2 ∧
      a.expanded_key.inner.t0 = b.expanded_key.inner.t0 <;>
    by_cases h2 : a.seed.inner = b.seed.inner <;> simp [h1, h2]

/-- 10. ml_dsa_44_sk_ct_eq is reflexive and symmetric. -/
theorem ml_dsa_44_sk_ct_eq_refl (a : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_ct_eq a a = ok ⟨true⟩ := by
  simp [ml_dsa_44_sk_ct_eq_exact]

theorem ml_dsa_44_sk_ct_eq_symm (a b : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_ct_eq a b = ml_dsa_44_sk_ct_eq b a := by
  simp [ml_dsa_44_sk_ct_eq_exact, eq_comm]

/-- 11. ml_dsa_65_sk_ct_eq is reflexive. -/
theorem ml_dsa_65_sk_ct_eq_refl (a : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_ct_eq a a = ok ⟨true⟩ := by
  simp [ml_dsa_65_sk_ct_eq_exact]

/-- 12. ml_dsa_87_sk_ct_eq is reflexive. -/
theorem ml_dsa_87_sk_ct_eq_refl (a : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_ct_eq a a = ok ⟨true⟩ := by
  simp [ml_dsa_87_sk_ct_eq_exact]

/-- 13. ml_dsa_44_sk_eq agrees with ml_dsa_44_sk_ct_eq. -/
theorem ml_dsa_44_sk_eq_matches_ct_eq (a b : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_eq a b = (do let c ← ml_dsa_44_sk_ct_eq a b; ok c.val) := by
  unfold ml_dsa_44_sk_eq ml_dsa_44_sk_ct_eq
    ml_dsa.signing.SigningKey.Insts.CoreCmpPartialEqSigningKeyMlDsa44.eq
  have h := ml_dsa_44_sk_ct_eq_exact a b
  unfold ml_dsa_44_sk_ct_eq at h
  simp [h, into, MonoFrom.fromVal]

/-- 14. ml_dsa_65_sk_eq agrees with ml_dsa_65_sk_ct_eq. -/
theorem ml_dsa_65_sk_eq_matches_ct_eq (a b : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_eq a b = (do let c ← ml_dsa_65_sk_ct_eq a b; ok c.val) := by
  unfold ml_dsa_65_sk_eq ml_dsa_65_sk_ct_eq
    ml_dsa.signing.SigningKey_1.Insts.CoreCmpPartialEqSigningKey_1MlDsa65.eq
  have h := ml_dsa_65_sk_ct_eq_exact a b
  unfold ml_dsa_65_sk_ct_eq at h
  simp [h, into, MonoFrom.fromVal]

/-- 15. ml_dsa_87_sk_eq agrees with ml_dsa_87_sk_ct_eq. -/
theorem ml_dsa_87_sk_eq_matches_ct_eq (a b : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_eq a b = (do let c ← ml_dsa_87_sk_ct_eq a b; ok c.val) := by
  unfold ml_dsa_87_sk_eq ml_dsa_87_sk_ct_eq
    ml_dsa.signing.SigningKey_2.Insts.CoreCmpPartialEqSigningKey_2MlDsa87.eq
  have h := ml_dsa_87_sk_ct_eq_exact a b
  unfold ml_dsa_87_sk_ct_eq at h
  simp [h, into, MonoFrom.fromVal]

/-- 16. ml_dsa_44_vk_eq decides exact structural equality of ML-DSA-44 verifying keys. -/
theorem ml_dsa_44_vk_eq_exact (a b : ml_dsa.verifying.VerifyingKey) :
    ml_dsa_44_vk_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_44_vk_eq
    ml_dsa.verifying.VerifyingKey.Insts.CoreCmpPartialEqVerifyingKeyMlDsa44.eq
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreCmpPartialEqMaybeBox_3VectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.eq
    module_lattice.algebra.Vector.Insts.CoreCmpPartialEqVectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.eq
    module_lattice.maybe_box.MaybeBox_4.Insts.CoreCmpPartialEqMaybeBox_4PrecomputedValuesMlDsa44.eq
    ml_dsa.verifying.PrecomputedValues.Insts.CoreCmpPartialEqPrecomputedValuesMlDsa44.eq
    ml_dsa.algebra.NttMatrix.Insts.CoreCmpPartialEqNttMatrixUInt_3UInt_4UInt_5UTermB1B0B0UInt_3UInt_4UInt_5UTermB1B0B0.eq
    module_lattice.algebra.NttVector.Insts.CoreCmpPartialEqNttVectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.eq
  have hA : ha_eq a.precomputed_values.inner.A_hat b.precomputed_values.inner.A_hat =
      ok (decide (a.precomputed_values.inner.A_hat = b.precomputed_values.inner.A_hat)) :=
    ha_eq_of_decide _ _ (fun _ _ => rfl)
  simp only [ha_eq_u8, ha_eq_poly, hA, bind_ok]
  cases a with | mk r1 t1 p1 =>
  cases b with | mk r2 t2 p2 =>
  cases t1 with | mk t1i =>
  cases t2 with | mk t2i =>
  cases p1 with | mk p1i =>
  cases p2 with | mk p2i =>
  cases p1i with | mk a1 tr1 th1 =>
  cases p2i with | mk a2 tr2 th2 =>
  by_cases h1 : r1 = r2 <;> by_cases h2 : t1i = t2i <;>
    by_cases h3 : a1 = a2 <;> by_cases h4 : tr1 = tr2 <;> by_cases h5 : th1 = th2 <;>
    simp [h1, h2, h3, h4, h5]

/-- 17. ml_dsa_65_vk_eq decides exact structural equality of ML-DSA-65 verifying keys. -/
theorem ml_dsa_65_vk_eq_exact (a b : ml_dsa.verifying.VerifyingKey_1) :
    ml_dsa_65_vk_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_65_vk_eq
    ml_dsa.verifying.VerifyingKey_1.Insts.CoreCmpPartialEqVerifyingKey_1MlDsa65.eq
    module_lattice.maybe_box.MaybeBox_7.Insts.CoreCmpPartialEqMaybeBox_7Vector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.eq
    module_lattice.algebra.Vector_2.Insts.CoreCmpPartialEqVector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.eq
    module_lattice.maybe_box.MaybeBox_8.Insts.CoreCmpPartialEqMaybeBox_8PrecomputedValues_1MlDsa65.eq
    ml_dsa.verifying.PrecomputedValues_1.Insts.CoreCmpPartialEqPrecomputedValues_1MlDsa65.eq
    ml_dsa.algebra.NttMatrix_1.Insts.CoreCmpPartialEqNttMatrix_1UInt_9UInt_10UInt_5UTermB1B1B0UInt_23UInt_4UInt_5UTermB1B0B1.eq
    module_lattice.algebra.NttVector_2.Insts.CoreCmpPartialEqNttVector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.eq
  have hA : ha_eq a.precomputed_values.inner.A_hat b.precomputed_values.inner.A_hat =
      ok (decide (a.precomputed_values.inner.A_hat = b.precomputed_values.inner.A_hat)) :=
    ha_eq_of_decide _ _ (fun _ _ => rfl)
  simp only [ha_eq_u8, ha_eq_poly, hA, bind_ok]
  cases a with | mk r1 t1 p1 =>
  cases b with | mk r2 t2 p2 =>
  cases t1 with | mk t1i =>
  cases t2 with | mk t2i =>
  cases p1 with | mk p1i =>
  cases p2 with | mk p2i =>
  cases p1i with | mk a1 tr1 th1 =>
  cases p2i with | mk a2 tr2 th2 =>
  by_cases h1 : r1 = r2 <;> by_cases h2 : t1i = t2i <;>
    by_cases h3 : a1 = a2 <;> by_cases h4 : tr1 = tr2 <;> by_cases h5 : th1 = th2 <;>
    simp [h1, h2, h3, h4, h5]

/-- 18. ml_dsa_87_vk_eq decides exact structural equality of ML-DSA-87 verifying keys. -/
theorem ml_dsa_87_vk_eq_exact (a b : ml_dsa.verifying.VerifyingKey_2) :
    ml_dsa_87_vk_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_87_vk_eq
    ml_dsa.verifying.VerifyingKey_2.Insts.CoreCmpPartialEqVerifyingKey_2MlDsa87.eq
    module_lattice.maybe_box.MaybeBox_12.Insts.CoreCmpPartialEqMaybeBox_12Vector_4BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.eq
    module_lattice.algebra.Vector_4.Insts.CoreCmpPartialEqVector_4BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.eq
    module_lattice.maybe_box.MaybeBox_13.Insts.CoreCmpPartialEqMaybeBox_13PrecomputedValues_2MlDsa87.eq
    ml_dsa.verifying.PrecomputedValues_2.Insts.CoreCmpPartialEqPrecomputedValues_2MlDsa87.eq
    ml_dsa.algebra.NttMatrix_2.Insts.CoreCmpPartialEqNttMatrix_2UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_20UInt_10UInt_5UTermB1B1B1.eq
    module_lattice.algebra.NttVector_4.Insts.CoreCmpPartialEqNttVector_4BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.eq
  have hA : ha_eq a.precomputed_values.inner.A_hat b.precomputed_values.inner.A_hat =
      ok (decide (a.precomputed_values.inner.A_hat = b.precomputed_values.inner.A_hat)) :=
    ha_eq_of_decide _ _ (fun _ _ => rfl)
  simp only [ha_eq_u8, ha_eq_poly, hA, bind_ok]
  cases a with | mk r1 t1 p1 =>
  cases b with | mk r2 t2 p2 =>
  cases t1 with | mk t1i =>
  cases t2 with | mk t2i =>
  cases p1 with | mk p1i =>
  cases p2 with | mk p2i =>
  cases p1i with | mk a1 tr1 th1 =>
  cases p2i with | mk a2 tr2 th2 =>
  by_cases h1 : r1 = r2 <;> by_cases h2 : t1i = t2i <;>
    by_cases h3 : a1 = a2 <;> by_cases h4 : tr1 = tr2 <;> by_cases h5 : th1 = th2 <;>
    simp [h1, h2, h3, h4, h5]

/-- 19. ml_dsa_44_sig_eq decides exact structural equality of ML-DSA-44 signatures. -/
theorem ml_dsa_44_sig_eq_exact (a b : ml_dsa.Signature) :
    ml_dsa_44_sig_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_44_sig_eq
    ml_dsa.Signature.Insts.CoreCmpPartialEqSignatureMlDsa44.eq
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreCmpPartialEqMaybeBox_3VectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.eq
    module_lattice.algebra.Vector.Insts.CoreCmpPartialEqVectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0.eq
    ml_dsa.hint.Hint.Insts.CoreCmpPartialEqHintMlDsa44.eq
    module_lattice.maybe_box.MaybeBox_15.Insts.CoreCmpPartialEqMaybeBox_15ArrayArrayBool2564.eq
  simp only [ha_eq_u8, ha_eq_poly, ha_eq_array_bool, bind_ok]
  cases a with | mk c1 z1 h1 =>
  cases b with | mk c2 z2 h2 =>
  cases z1 with | mk z1i =>
  cases z2 with | mk z2i =>
  cases h1 with | mk h1i =>
  cases h2 with | mk h2i =>
  by_cases hc : c1 = c2 <;> by_cases hz : z1i = z2i <;> by_cases hh : h1i = h2i <;>
    simp [hc, hz, hh]

/-- 20. ml_dsa_65_sig_eq decides exact structural equality of ML-DSA-65 signatures. -/
theorem ml_dsa_65_sig_eq_exact (a b : ml_dsa.Signature_1) :
    ml_dsa_65_sig_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_65_sig_eq
    ml_dsa.Signature_1.Insts.CoreCmpPartialEqSignature_1MlDsa65.eq
    module_lattice.maybe_box.MaybeBox_9.Insts.CoreCmpPartialEqMaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.eq
    module_lattice.algebra.Vector_1.Insts.CoreCmpPartialEqVector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.eq
    ml_dsa.hint.Hint_1.Insts.CoreCmpPartialEqHint_1MlDsa65.eq
    module_lattice.maybe_box.MaybeBox_16.Insts.CoreCmpPartialEqMaybeBox_16ArrayArrayBool2566.eq
  simp only [ha_eq_u8, ha_eq_poly, ha_eq_array_bool, bind_ok]
  cases a with | mk c1 z1 h1 =>
  cases b with | mk c2 z2 h2 =>
  cases z1 with | mk z1i =>
  cases z2 with | mk z2i =>
  cases h1 with | mk h1i =>
  cases h2 with | mk h2i =>
  by_cases hc : c1 = c2 <;> by_cases hz : z1i = z2i <;> by_cases hh : h1i = h2i <;>
    simp [hc, hz, hh]

/-- 21. ml_dsa_87_sig_eq decides exact structural equality of ML-DSA-87 signatures. -/
theorem ml_dsa_87_sig_eq_exact (a b : ml_dsa.Signature_2) :
    ml_dsa_87_sig_eq a b = ok (decide (a = b)) := by
  unfold ml_dsa_87_sig_eq
    ml_dsa.Signature_2.Insts.CoreCmpPartialEqSignature_2MlDsa87.eq
    module_lattice.maybe_box.MaybeBox_14.Insts.CoreCmpPartialEqMaybeBox_14Vector_3BaseFieldUInt_20UInt_10UInt_5UTermB1B1B1.eq
    module_lattice.algebra.Vector_3.Insts.CoreCmpPartialEqVector_3BaseFieldUInt_20UInt_10UInt_5UTermB1B1B1.eq
    ml_dsa.hint.Hint_2.Insts.CoreCmpPartialEqHint_2MlDsa87.eq
    module_lattice.maybe_box.MaybeBox_17.Insts.CoreCmpPartialEqMaybeBox_17ArrayArrayBool2568.eq
  simp only [ha_eq_u8, ha_eq_poly, ha_eq_array_bool, bind_ok]
  cases a with | mk c1 z1 h1 =>
  cases b with | mk c2 z2 h2 =>
  cases z1 with | mk z1i =>
  cases z2 with | mk z2i =>
  cases h1 with | mk h1i =>
  cases h2 with | mk h2i =>
  by_cases hc : c1 = c2 <;> by_cases hz : z1i = z2i <;> by_cases hh : h1i = h2i <;>
    simp [hc, hz, hh]

/-- 22. ml_dsa_44/65/87_sig_c_tilde return the exact challenge commitment bytes. -/
theorem ml_dsa_44_sig_c_tilde_exact (sig : ml_dsa.Signature) :
    ml_dsa_44_sig_c_tilde sig = ok sig.c_tilde := rfl

theorem ml_dsa_65_sig_c_tilde_exact (sig : ml_dsa.Signature_1) :
    ml_dsa_65_sig_c_tilde sig = ok sig.c_tilde := rfl

theorem ml_dsa_87_sig_c_tilde_exact (sig : ml_dsa.Signature_2) :
    ml_dsa_87_sig_c_tilde sig = ok sig.c_tilde := rfl

/-- 23. ml_dsa_44/65/87_sk_as_seed return the exact borrowed seed without panic. -/
theorem ml_dsa_44_sk_as_seed_exact (sk : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_as_seed sk = ok sk.seed.inner := rfl

theorem ml_dsa_65_sk_as_seed_exact (sk : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_as_seed sk = ok sk.seed.inner := rfl

theorem ml_dsa_87_sk_as_seed_exact (sk : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_as_seed sk = ok sk.seed.inner := rfl

/-- 24. ml_dsa_44/65/87_sk_as_seed agree identically with ml_dsa_44/65/87_sk_to_seed. -/
theorem ml_dsa_44_sk_as_seed_eq_to_seed (sk : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_as_seed sk = ml_dsa_44_sk_to_seed sk := rfl

theorem ml_dsa_65_sk_as_seed_eq_to_seed (sk : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_as_seed sk = ml_dsa_65_sk_to_seed sk := rfl

theorem ml_dsa_87_sk_as_seed_eq_to_seed (sk : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_as_seed sk = ml_dsa_87_sk_to_seed sk := rfl

/-- 25. ml_dsa_44/65/87_sk_expanded_key project the exact expanded signing key without panic. -/
theorem ml_dsa_44_sk_expanded_key_exact (sk : ml_dsa.signing.SigningKey) :
    ml_dsa_44_sk_expanded_key sk = ok sk.expanded_key.inner := rfl

theorem ml_dsa_65_sk_expanded_key_exact (sk : ml_dsa.signing.SigningKey_1) :
    ml_dsa_65_sk_expanded_key sk = ok sk.expanded_key.inner := rfl

theorem ml_dsa_87_sk_expanded_key_exact (sk : ml_dsa.signing.SigningKey_2) :
    ml_dsa_87_sk_expanded_key sk = ok sk.expanded_key.inner := rfl

/-! ## Live FIPS 204 Arithmetic Kernel Theorems on Extracted Rust MIR -/

/-- 26. Extracted `Elem::infinity_norm` never panics on canonical field elements `x < q`
and computes the exact FIPS 204 centered norm `|x mod± q|`. -/
theorem ml_dsa_elem_infinity_norm_exact (x : Std.U32) (hx : x.val < 8380417) :
    ml_dsa_elem_infinity_norm x =
      ok (if x.val ≤ 4190208 then x else ⟨BitVec.ofNat 32 (8380417 - x.val)⟩) := by
  unfold ml_dsa_elem_infinity_norm ml_dsa.proof_harness.elem_infinity_norm
    module_lattice.algebra.ElemBaseField.new
    module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
    Aeneas.Std.Mono.choice_not Aeneas.Std.Mono.u32_ct_select
  have hsub : (8380417#u32 - x : Result Std.U32) = ok ⟨BitVec.ofNat 32 (8380417 - x.val)⟩ := by
    have hlt : ¬ ((8380417#u32).val < x.val) := by change ¬ (8380417 < x.val); omega
    simp only [HSub.hSub, Sub.sub, UScalar.sub, hlt, ↓reduceIte]
    rfl
  simp only [massert, bind_ok, lift,
    show Std.U32.wrapping_shr 8380417#u32 1#u32 = 4190208#u32 from rfl,
    hsub]
  by_cases h : x.val ≤ 4190208
  · simp [h]
  · simp [h]

/-- 27. Extracted `Elem::infinity_norm` output is always bounded by `(q - 1) / 2 = 4190208`. -/
theorem ml_dsa_elem_infinity_norm_le_half_q (x : Std.U32) (hx : x.val < 8380417) :
    ∃ v, ml_dsa_elem_infinity_norm x = ok v ∧ v.val ≤ 4190208 := by
  rw [ml_dsa_elem_infinity_norm_exact x hx]
  refine ⟨_, rfl, ?_⟩
  by_cases h : x.val ≤ 4190208
  · simp [h]
  · simp only [h, ↓reduceIte]
    change (BitVec.ofNat 32 (8380417 - x.val)).toNat ≤ 4190208
    rw [BitVec.toNat_ofNat]
    omega

private theorem result_bind_fst {α β : Type} (m : Result (α × β)) :
    (do let (e, _) ← m; ok e) = Prod.fst <$> (do let (r1, r0) ← m; ok (r1, r0)) := by
  have hm : (do let (r1, r0) ← m; ok (r1, r0)) = m := bind_pure m
  rw [hm, map_eq_pure_bind]
  rfl

private theorem result_bind_snd {α β : Type} (m : Result (α × β)) :
    (do let (_, e) ← m; ok e) = Prod.snd <$> (do let (r1, r0) ← m; ok (r1, r0)) := by
  have hm : (do let (r1, r0) ← m; ok (r1, r0)) = m := bind_pure m
  rw [hm, map_eq_pure_bind]
  rfl

/-- 28. Extracted `Elem::high_bits` and `Elem::low_bits` for ML-DSA-44 (`2γ₂ = 190464`)
return the exact first and second projections of extracted `Elem::decompose`. -/
theorem ml_dsa_elem_high_bits_44_eq_decompose_fst (x : Std.U32) :
    ml_dsa_elem_high_bits_44 x = Prod.fst <$> ml_dsa_elem_decompose_44 x := by
  unfold ml_dsa_elem_high_bits_44 ml_dsa_elem_decompose_44
    ml_dsa.proof_harness.elem_high_bits_44 ml_dsa.proof_harness.elem_decompose_44
    module_lattice.algebra.ElemBaseField.new
    module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraAlgebraExt.high_bits
  simp only [bind_ok]
  exact result_bind_fst _

theorem ml_dsa_elem_low_bits_44_eq_decompose_snd (x : Std.U32) :
    ml_dsa_elem_low_bits_44 x = Prod.snd <$> ml_dsa_elem_decompose_44 x := by
  unfold ml_dsa_elem_low_bits_44 ml_dsa_elem_decompose_44
    ml_dsa.proof_harness.elem_low_bits_44 ml_dsa.proof_harness.elem_decompose_44
    module_lattice.algebra.ElemBaseField.new
    module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraAlgebraExt.low_bits
  simp only [bind_ok]
  exact result_bind_snd _

/-- 29. Extracted `Elem::high_bits` and `Elem::low_bits` for ML-DSA-65/87 (`2γ₂ = 523776`)
return the exact first and second projections of extracted `Elem::decompose`. -/
theorem ml_dsa_elem_high_bits_65_87_eq_decompose_fst (x : Std.U32) :
    ml_dsa_elem_high_bits_65_87 x = Prod.fst <$> ml_dsa_elem_decompose_65_87 x := by
  unfold ml_dsa_elem_high_bits_65_87 ml_dsa_elem_decompose_65_87
    ml_dsa.proof_harness.elem_high_bits_65_87 ml_dsa.proof_harness.elem_decompose_65_87
    module_lattice.algebra.ElemBaseField.new
    module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraAlgebraExt.high_bits_1
  simp only [bind_ok]
  exact result_bind_fst _

theorem ml_dsa_elem_low_bits_65_87_eq_decompose_snd (x : Std.U32) :
    ml_dsa_elem_low_bits_65_87 x = Prod.snd <$> ml_dsa_elem_decompose_65_87 x := by
  unfold ml_dsa_elem_low_bits_65_87 ml_dsa_elem_decompose_65_87
    ml_dsa.proof_harness.elem_low_bits_65_87 ml_dsa.proof_harness.elem_decompose_65_87
    module_lattice.algebra.ElemBaseField.new
    module_lattice.algebra.Elem.Insts.Ml_dsaAlgebraAlgebraExt.low_bits_1
  simp only [bind_ok]
  exact result_bind_snd _

private theorem cloneListLen_id {α : Type} (l : List α) :
    Aeneas.Std.Mono.cloneListLen (fun x => ok x) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [Aeneas.Std.Mono.cloneListLen, ih]

private theorem ha_clone_u8_eq {N : Usize} (a : Array Std.U8 N) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  simp only [Aeneas.Std.Mono.ha_clone, Aeneas.Std.Mono.MonoClone.clone, cloneListLen_id, bind_ok]
  congr 1
  rw [Array.eq_iff, Array.from_val]

/-- 41. Extracted `Signature<MlDsa65>::try_from` rejects any byte slice whose length is not 3309
    without panicking (FIPS 204 ML-DSA-65 signature length check). -/
theorem ml_dsa_65_sig_try_from_bad_len (s : Slice Std.U8) (hne : s.val.length ≠ 3309) :
    ml_dsa_65_sig_try_from s = ok none := by
  unfold ml_dsa_65_sig_try_from
    ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
    ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
    ml_dsa_extract_harness.signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  simp [hne, core.result.Result.ok_opt]

/-- 42. Extracted `Signature<MlDsa65>::decode` rejects any 3309-byte signature whose hint bytes
    fail `Hint::bit_unpack` (non-monotonic cuts, cut > ω, non-zero tail, or non-increasing indices). -/
theorem ml_dsa_65_sig_decode_rejects_bad_hint
    (enc : Array Std.U8 3309#usize)
    (c_tilde : Array Std.U8 48#usize)
    (z_bytes : Array Std.U8 3200#usize)
    (h_bytes : Array Std.U8 61#usize)
    (z_vec : module_lattice.algebra.Vector_1)
    (hsplit : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig enc =
      ok (c_tilde, z_bytes, h_bytes))
    (hdz : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z z_bytes = ok z_vec)
    (hbad : ml_dsa.hint.Hint_1MlDsa65.bit_unpack h_bytes = ok none) :
    ml_dsa.Signature_1MlDsa65.decode enc = ok none := by
  unfold ml_dsa.Signature_1MlDsa65.decode
  rw [hsplit, bind_ok]
  change (do
    let c_tilde1 ← Aeneas.Std.Mono.ha_clone c_tilde
    let v ← ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z z_bytes
    let z1 ← module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new v
    let o ← ml_dsa.hint.Hint_1MlDsa65.bit_unpack h_bytes
    match o with
    | none => ok none
    | some h1 => do
      let v1 ← module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref z1
      let i ← module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm v1
      let i1 ← ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
      if i >= i1 then ok none else ok (some ({ c_tilde := c_tilde1, z := z1, h := h1 } : ml_dsa.Signature_1))) = ok none
  rw [ha_clone_u8_eq, bind_ok, hdz, bind_ok]
  simp [module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new, hbad]

/-- 43. Extracted `Signature<MlDsa65>::decode` rejects any 3309-byte signature whose decoded `z`
    violates the FIPS 204 ML-DSA-65 norm bound `‖z‖∞ < γ1 - β` (524092). -/
theorem ml_dsa_65_sig_decode_rejects_large_z_norm
    (enc : Array Std.U8 3309#usize)
    (c_tilde : Array Std.U8 48#usize)
    (z_bytes : Array Std.U8 3200#usize)
    (h_bytes : Array Std.U8 61#usize)
    (z_vec : module_lattice.algebra.Vector_1)
    (h_val : ml_dsa.hint.Hint_1)
    (z_norm : Std.U32)
    (hsplit : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig enc =
      ok (c_tilde, z_bytes, h_bytes))
    (hdz : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z z_bytes = ok z_vec)
    (hgood : ml_dsa.hint.Hint_1MlDsa65.bit_unpack h_bytes = ok (some h_val))
    (hnorm : module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm z_vec =
      ok z_norm)
    (hbound : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524092#u32)
    (hge : z_norm.val ≥ 524092) :
    ml_dsa.Signature_1MlDsa65.decode enc = ok none := by
  unfold ml_dsa.Signature_1MlDsa65.decode
  rw [hsplit, bind_ok]
  change (do
    let c_tilde1 ← Aeneas.Std.Mono.ha_clone c_tilde
    let v ← ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z z_bytes
    let z1 ← module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new v
    let o ← ml_dsa.hint.Hint_1MlDsa65.bit_unpack h_bytes
    match o with
    | none => ok none
    | some h1 => do
      let v1 ← module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref z1
      let i ← module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm v1
      let i1 ← ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
      if i >= i1 then ok none else ok (some ({ c_tilde := c_tilde1, z := z1, h := h1 } : ml_dsa.Signature_1))) = ok none
  rw [ha_clone_u8_eq, bind_ok, hdz, bind_ok]
  simp only [module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new,
    module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref,
    hgood, hnorm, hbound, bind_ok]
  simp [hge]

end MlDsaExtracted.Proofs
