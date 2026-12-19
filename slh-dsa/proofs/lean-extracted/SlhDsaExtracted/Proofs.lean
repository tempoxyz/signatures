import SlhDsaExtracted.Types
import SlhDsaExtracted.Funs

namespace SlhDsaExtracted.Proofs

open Aeneas Aeneas.Std Aeneas.Std.Mono Result
open slh_dsa_extract_harness

/-! ## Helper lemmas for monomorphized stdlib primitives -/

private theorem cloneListLen_id {T : Type} :
    ∀ (xs : List T), cloneListLen (fun x => ok x) xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by simp [cloneListLen, cloneListLen_id xs]

private theorem ha_clone_u8 {N : Usize} (a : Array U8 N) :
    ha_clone a = ok a := by
  unfold ha_clone
  change (do let r ← cloneListLen (fun x : U8 => ok x) a.val
             ok (Array.from r.val (r.property.trans a.property))) = ok a
  rw [cloneListLen_id]
  simp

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

private theorem slice_ct_eq_u8 (a b : Slice U8) :
    slice_ct_eq a b = ok ⟨decide (a.val = b.val)⟩ := by
  unfold slice_ct_eq MonoCtEq.ct_eq
  dsimp [instMonoCtEqSlice]
  by_cases hlen : a.length = b.length
  · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [ctEqList_of_decide MonoCtEq.ct_eq (fun _ _ => rfl), bind_ok]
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

private theorem ha_eq_dec {T : Type} [DecidableEq T] [MonoPartialEq T T] {N : Usize}
    (a b : Array T N)
    (hinst : ∀ x y : T, (MonoPartialEq.eq x y : Result Bool) = ok (decide (x = y))) :
    ha_eq a b = ok (decide (a = b)) := by
  unfold ha_eq MonoPartialEq.eq
  dsimp [instMonoPartialEqArray]
  rw [eqList_of_decide _ hinst]
  simp [Array.eq_iff]

private theorem ha_eq_u8 {N : Usize} (a b : Array U8 N) :
    ha_eq a b = ok (decide (a = b)) :=
  ha_eq_dec a b (fun x y => by
    show ok (x == y) = ok (decide (x = y))
    by_cases h : x = y <;> simp [h])

private theorem to_slice_val {T : Type} {N : Usize} (a : Array T N) :
    (Array.to_slice a).val = a.val := by
  simp [Array.to_slice, Slice.from_val]

private theorem array_from_self {T : Type} {N : Usize} (a : Array T N) (h : a.val.length = N.val) :
    Array.from a.val h = a := by
  rw [Array.eq_iff, Array.from_val]

private theorem ha_default_u8 {N : Usize} :
    (ha_default : Result (Array U8 N)) = ok (Array.repeat N 0#u8) := by
  simp [ha_default, MonoDefault.default]

private theorem ha_clone_from_slice_u8 {N : Usize} (s : Slice U8) (h : s.val.length = N.val) :
    ha_clone_from_slice (N := N) s = ok (Array.from s.val h) := by
  unfold ha_clone_from_slice
  change (do let r ← cloneListLen (fun x : U8 => ok x) s.val
             if h' : r.val.length = N.val then ok (Array.from r.val h') else fail Error.panic) =
    ok (Array.from s.val h)
  rw [cloneListLen_id, bind_ok]
  simp [h]

private theorem slice_copy_from_slice_ok {T : Type} (dst src : Slice T)
    (hlen : dst.length = src.length) :
    slice_copy_from_slice dst src = ok src := by
  unfold slice_copy_from_slice core.slice.Slice.copy_from_slice
  have h : dst.len = src.len := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using hlen
  simp [h]

private theorem usize_wrapping_mul_16_2 :
    (lift (Std.Usize.wrapping_mul 16#usize 2#usize) : Result Usize) = ok 32#usize := by
  change ok (Std.Usize.wrapping_mul 16#usize 2#usize) = ok 32#usize
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [Std.Usize.wrapping_mul, UScalar.wrapping_mul, UScalar.val]
  have hbits : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  have hpow : 32 < 2 ^ System.Platform.numBits := by
    have : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) hbits
    omega
  simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hpow]

private theorem usize_mul_16_2 : (16#usize * 2#usize : Result Usize) = ok 32#usize := by
  change UScalar.tryMk .Usize ((16#usize).val * (2#usize).val) = ok 32#usize
  have h := UScalar.tryMkOpt_eq .Usize ((16#usize).val * (2#usize).val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize ((16#usize).val * (2#usize).val) with
  | none =>
    rw [hopt] at h
    exfalso; apply h
    unfold UScalar.inBounds
    scalar_tac
  | some y =>
    rw [hopt] at h
    simp only [Result.ofOption]
    congr 1
    apply UScalar.eq_of_val_eq
    have hval : (16#usize).val * (2#usize).val = 32 := by decide
    have h32 : (32#usize).val = 32 := by decide
    omega

private theorem usize_mul_2_16 : (2#usize * 16#usize : Result Usize) = ok 32#usize := by
  change UScalar.tryMk .Usize ((2#usize).val * (16#usize).val) = ok 32#usize
  have h := UScalar.tryMkOpt_eq .Usize ((2#usize).val * (16#usize).val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize ((2#usize).val * (16#usize).val) with
  | none =>
    rw [hopt] at h
    exfalso; apply h
    unfold UScalar.inBounds
    scalar_tac
  | some y =>
    rw [hopt] at h
    simp only [Result.ofOption]
    congr 1
    apply UScalar.eq_of_val_eq
    have hval : (2#usize).val * (16#usize).val = 32 := by decide
    have h32 : (32#usize).val = 32 := by decide
    omega

private theorem array_index_mut_range_to_val {T : Type} {N : Usize}
    (a : Array T N) (k : Usize) (hk : k.val ≤ N.val) :
    ∃ s back,
      array_index_mut_range_to a { «end» := k } = ok (s, back) ∧
      s.length = k.val ∧
      ∀ s' : Slice T, s'.length = k.val →
        (back s').val = s'.val ++ a.val.drop k.val := by
  have ha : a.val.length = N.val := a.property
  have hle : k.val ≤ (Array.to_slice a).length := by simp [Slice.length, ha, hk]
  let s0 : Slice T := Slice.from (List.slice 0 k.val (Array.to_slice a).val) (by scalar_tac)
  let f0 : Slice T → Slice T :=
    fun s' => Slice.from ((Array.to_slice a).val.setSlice! 0 s'.val) (by scalar_tac)
  have hsub : slice_index_mut_range_to (Array.to_slice a) { «end» := k } = ok (s0, f0) := by
    unfold slice_index_mut_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [hle, ↓reduceIte]
    rfl
  refine ⟨s0, fun s' => a.from_slice (f0 s'), ?_, ?_, ?_⟩
  · unfold array_index_mut_range_to
    simp [Array.to_slice_mut, hsub]
  · simp [s0, Slice.length, Slice.from_val, List.slice, ha, hk]
  · intro s' hs'
    have hs'len : s'.val.length = k.val := hs'
    have hmin : min k.val N.val = k.val := Nat.min_eq_left hk
    have hcond : k.val + (N.val - k.val) = N.val := by omega
    simp [f0, Array.from_slice, Slice.from_val, List.setSlice!, hs'len, hmin, hcond]

private theorem array_index_mut_range_from_val {T : Type} {N : Usize}
    (a : Array T N) (k : Usize) (hk : k.val ≤ N.val) :
    ∃ s back,
      array_index_mut_range_from a { start := k } = ok (s, back) ∧
      s.length = N.val - k.val ∧
      ∀ s' : Slice T, s'.length = N.val - k.val →
        (back s').val = a.val.take k.val ++ s'.val := by
  have ha : a.val.length = N.val := a.property
  have hle : k.val ≤ (Array.to_slice a).length := by simp [Slice.length, ha, hk]
  let s0 : Slice T := (Array.to_slice a).drop k
  let f0 : Slice T → Slice T :=
    fun s2 => Slice.from ((Array.to_slice a).val.setSlice! k.val s2.val) (by scalar_tac)
  have hsub : slice_index_mut_range_from (Array.to_slice a) { start := k } = ok (s0, f0) := by
    unfold slice_index_mut_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    simp only [hle, ↓reduceIte]
    rfl
  refine ⟨s0, fun s' => a.from_slice (f0 s'), ?_, ?_, ?_⟩
  · unfold array_index_mut_range_from
    simp [Array.to_slice_mut, hsub]
  · simp [s0, Slice.length, Slice.getElem!_val_drop, ha]
  · intro s' hs'
    have hs'len : s'.val.length = N.val - k.val := hs'
    have hdrop : a.val.drop (k.val + (N.val - k.val)) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    have hcond : min k.val N.val + (N.val - k.val) = N.val := by omega
    simp [f0, Array.from_slice, Slice.from_val, List.setSlice!, hs'len, hdrop, hcond]

private theorem array_index_mut_range_val {T : Type} {N : Usize}
    (a : Array T N) (lo hi : Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ N.val) :
    ∃ s back,
      array_index_mut_range a { start := lo, «end» := hi } = ok (s, back) ∧
      s.length = hi.val - lo.val ∧
      ∀ s' : Slice T, s'.length = hi.val - lo.val →
        (back s').val = a.val.take lo.val ++ s'.val ++ a.val.drop hi.val := by
  have ha : a.val.length = N.val := a.property
  have hlo' : lo ≤ hi := hlo
  have hle : hi.val ≤ (Array.to_slice a).length := by simp [Slice.length, ha, hhi]
  let s0 : Slice T := Slice.from (List.slice lo.val hi.val (Array.to_slice a).val) (by scalar_tac)
  let f0 : Slice T → Slice T :=
    fun s' => Slice.from ((Array.to_slice a).val.setSlice! lo.val s'.val) (by scalar_tac)
  have hsub : slice_index_mut_range (Array.to_slice a) { start := lo, «end» := hi } = ok (s0, f0) := by
    unfold slice_index_mut_range core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    simp only [hlo', hle, and_self, ↓reduceIte]
    rfl
  refine ⟨s0, fun s' => a.from_slice (f0 s'), ?_, ?_, ?_⟩
  · unfold array_index_mut_range
    simp [Array.to_slice_mut, hsub]
  · simp [s0, Slice.length, Slice.from_val, List.slice, ha]; omega
  · intro s' hs'
    have hs'len : s'.val.length = hi.val - lo.val := hs'
    have hmin1 : min (hi.val - lo.val) (N.val - lo.val) = hi.val - lo.val := by omega
    have hsum : lo.val + (hi.val - lo.val) = hi.val := by omega
    have hcond : min lo.val N.val + (hi.val - lo.val + (N.val - hi.val)) = N.val := by omega
    simp [f0, Array.from_slice, Slice.from_val, List.setSlice!,
      hs'len, hmin1, hsum, hcond, List.append_assoc]

/-! ## Headline Theorems on Extracted RustCrypto slh-dsa -/

/-- 1. shake128s_verifying_key returns the exact embedded verifying key. -/
theorem shake128s_verifying_key_exact (sk : slh_dsa.signing_key.SigningKey) :
    shake128s_verifying_key sk = ok sk.verifying_key := by
  unfold shake128s_verifying_key
    slh_dsa.signing_key.SigningKey.Insts.CoreConvertAsRefVerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.as_ref
    slh_dsa.verifying_key.VerifyingKey.Insts.CoreCloneClone.clone
    slh_dsa.verifying_key.PkSeed.Insts.CoreCloneClone.clone
  simp [ha_clone_u8]

/-- 2. sha2_128s_verifying_key returns the exact embedded verifying key. -/
theorem sha2_128s_verifying_key_exact (sk : slh_dsa.signing_key.SigningKey_1) :
    sha2_128s_verifying_key sk = ok sk.verifying_key := by
  unfold sha2_128s_verifying_key
    slh_dsa.signing_key.SigningKey_1.Insts.CoreConvertAsRefVerifyingKey_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.as_ref
    slh_dsa.verifying_key.VerifyingKey_1.Insts.CoreCloneClone.clone
    slh_dsa.verifying_key.PkSeed.Insts.CoreCloneClone.clone
  simp [ha_clone_u8]

/-- 3. shake128s_sk_ct_eq decides exact structural equality of SHAKE-128s signing keys. -/
theorem shake128s_sk_ct_eq_exact (a b : slh_dsa.signing_key.SigningKey) :
    shake128s_sk_ct_eq a b = ok ⟨decide (a = b)⟩ := by
  unfold shake128s_sk_ct_eq
    slh_dsa.signing_key.SigningKey.Insts.CtutilsTraitsCt_eqCtEqSigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.ct_eq
    ha_as_slice choice_and
  simp only [bind_ok, slice_ct_eq_u8, to_slice_val, ← Array.eq_iff]
  cases a with | mk s1 p1 v1 =>
  cases b with | mk s2 p2 v2 =>
  cases v1 with | mk ps1 pr1 =>
  cases v2 with | mk ps2 pr2 =>
  by_cases h1 : s1 = s2 <;> by_cases h2 : p1 = p2 <;>
    by_cases h3 : ps1 = ps2 <;> by_cases h4 : pr1 = pr2 <;>
    simp [h1, h2, h3, h4]

/-- 4. shake128s_sk_ct_eq is reflexive. -/
theorem shake128s_sk_ct_eq_refl (a : slh_dsa.signing_key.SigningKey) :
    shake128s_sk_ct_eq a a = ok ⟨true⟩ := by
  simp [shake128s_sk_ct_eq_exact]

/-- 5. shake128s_sk_ct_eq is symmetric. -/
theorem shake128s_sk_ct_eq_symm (a b : slh_dsa.signing_key.SigningKey) :
    shake128s_sk_ct_eq a b = shake128s_sk_ct_eq b a := by
  simp [shake128s_sk_ct_eq_exact, eq_comm]

/-- 6. shake128s_sk_eq decides exact structural equality via ct_eq. -/
theorem shake128s_sk_eq_exact (a b : slh_dsa.signing_key.SigningKey) :
    shake128s_sk_eq a b = ok (decide (a = b)) := by
  unfold shake128s_sk_eq
    slh_dsa.signing_key.SigningKey.Insts.CoreCmpPartialEqSigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
  have h := shake128s_sk_ct_eq_exact a b
  unfold shake128s_sk_ct_eq at h
  simp [h, into, MonoFrom.fromVal]

/-- 7. shake128s_vk_eq decides exact structural equality of SHAKE-128s verifying keys. -/
theorem shake128s_vk_eq_exact (a b : slh_dsa.verifying_key.VerifyingKey) :
    shake128s_vk_eq a b = ok (decide (a = b)) := by
  unfold shake128s_vk_eq
    slh_dsa.verifying_key.VerifyingKey.Insts.CoreCmpPartialEqVerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.verifying_key.PkSeed.Insts.CoreCmpPartialEqPkSeedUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0.eq
  simp only [ha_eq_u8, bind_ok]
  cases a with | mk ps1 pr1 =>
  cases b with | mk ps2 pr2 =>
  by_cases h1 : ps1 = ps2 <;> by_cases h2 : pr1 = pr2 <;> simp [h1, h2]

/-- 8. shake128s_sig_eq decides exact structural equality of SHAKE-128s signatures. -/
theorem shake128s_sig_eq_exact (a b : slh_dsa.signature_encoding.Signature) :
    shake128s_sig_eq a b = ok (decide (a = b)) := by
  unfold shake128s_sig_eq
    slh_dsa.signature_encoding.Signature.Insts.CoreCmpPartialEqSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.fors.ForsSignature.Insts.CoreCmpPartialEqForsSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.hypertree.HypertreeSig.Insts.CoreCmpPartialEqHypertreeSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
  have hf : ha_eq a.fors_sig b.fors_sig = ok (decide (a.fors_sig = b.fors_sig)) :=
    ha_eq_dec a.fors_sig b.fors_sig (fun _ _ => rfl)
  have hh : ha_eq a.ht_sig b.ht_sig = ok (decide (a.ht_sig = b.ht_sig)) :=
    ha_eq_dec a.ht_sig b.ht_sig (fun _ _ => rfl)
  simp only [ha_eq_u8, hf, hh, bind_ok]
  cases a with | mk r1 f1 h1 =>
  cases b with | mk r2 f2 h2 =>
  by_cases hr : r1 = r2 <;> by_cases hfeq : f1 = f2 <;> by_cases hheq : h1 = h2 <;>
    simp [hr, hfeq, hheq]

/-- 9. sha2_128s_sk_ct_eq decides exact structural equality of SHA2-128s signing keys. -/
theorem sha2_128s_sk_ct_eq_exact (a b : slh_dsa.signing_key.SigningKey_1) :
    sha2_128s_sk_ct_eq a b = ok ⟨decide (a = b)⟩ := by
  unfold sha2_128s_sk_ct_eq
    slh_dsa.signing_key.SigningKey_1.Insts.CtutilsTraitsCt_eqCtEqSigningKey_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.ct_eq
    ha_as_slice choice_and
  simp only [bind_ok, slice_ct_eq_u8, to_slice_val, ← Array.eq_iff]
  cases a with | mk s1 p1 v1 =>
  cases b with | mk s2 p2 v2 =>
  cases v1 with | mk ps1 pr1 =>
  cases v2 with | mk ps2 pr2 =>
  by_cases h1 : s1 = s2 <;> by_cases h2 : p1 = p2 <;>
    by_cases h3 : ps1 = ps2 <;> by_cases h4 : pr1 = pr2 <;>
    simp [h1, h2, h3, h4]

/-- 10. sha2_128s_sk_eq decides exact structural equality via ct_eq. -/
theorem sha2_128s_sk_eq_exact (a b : slh_dsa.signing_key.SigningKey_1) :
    sha2_128s_sk_eq a b = ok (decide (a = b)) := by
  unfold sha2_128s_sk_eq
    slh_dsa.signing_key.SigningKey_1.Insts.CoreCmpPartialEqSigningKey_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
  have h := sha2_128s_sk_ct_eq_exact a b
  unfold sha2_128s_sk_ct_eq at h
  simp [h, into, MonoFrom.fromVal]

/-- 11. sha2_128s_vk_eq decides exact structural equality of SHA2-128s verifying keys. -/
theorem sha2_128s_vk_eq_exact (a b : slh_dsa.verifying_key.VerifyingKey_1) :
    sha2_128s_vk_eq a b = ok (decide (a = b)) := by
  unfold sha2_128s_vk_eq
    slh_dsa.verifying_key.VerifyingKey_1.Insts.CoreCmpPartialEqVerifyingKey_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.verifying_key.PkSeed.Insts.CoreCmpPartialEqPkSeedUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0.eq
  simp only [ha_eq_u8, bind_ok]
  cases a with | mk ps1 pr1 =>
  cases b with | mk ps2 pr2 =>
  by_cases h1 : ps1 = ps2 <;> by_cases h2 : pr1 = pr2 <;> simp [h1, h2]

/-- 12. sha2_128s_sig_eq decides exact structural equality of SHA2-128s signatures. -/
theorem sha2_128s_sig_eq_exact (a b : slh_dsa.signature_encoding.Signature_1) :
    sha2_128s_sig_eq a b = ok (decide (a = b)) := by
  unfold sha2_128s_sig_eq
    slh_dsa.signature_encoding.Signature_1.Insts.CoreCmpPartialEqSignature_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.fors.ForsSignature_1.Insts.CoreCmpPartialEqForsSignature_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
    slh_dsa.hypertree.HypertreeSig_1.Insts.CoreCmpPartialEqHypertreeSig_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.eq
  have hf : ha_eq a.fors_sig b.fors_sig = ok (decide (a.fors_sig = b.fors_sig)) :=
    ha_eq_dec a.fors_sig b.fors_sig (fun _ _ => rfl)
  have hh : ha_eq a.ht_sig b.ht_sig = ok (decide (a.ht_sig = b.ht_sig)) :=
    ha_eq_dec a.ht_sig b.ht_sig (fun _ _ => rfl)
  simp only [ha_eq_u8, hf, hh, bind_ok]
  cases a with | mk r1 f1 h1 =>
  cases b with | mk r2 f2 h2 =>
  by_cases hr : r1 = r2 <;> by_cases hfeq : f1 = f2 <;> by_cases hheq : h1 = h2 <;>
    simp [hr, hfeq, hheq]

/-- 13. shake128s_vk_to_bytes serializes pk_seed || pk_root into 32 bytes without panicking. -/
theorem shake128s_vk_to_bytes_exact (vk : slh_dsa.verifying_key.VerifyingKey) :
    ∃ arr, shake128s_vk_to_bytes vk = ok arr ∧
      arr.val = vk.pk_seed.val ++ vk.pk_root.val := by
  unfold shake128s_vk_to_bytes
    slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.to_bytes
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨s0, b0, h0, hs0, hb0⟩ :=
    array_index_mut_range_to_val (Array.repeat 32#usize 0#u8) 16#usize (by decide)
  have hlen1 : s0.length = (Array.to_slice vk.pk_seed).length := by
    simp [hs0, Slice.length, vk.pk_seed.property]
  have hcopy1 := slice_copy_from_slice_ok s0 (Array.to_slice vk.pk_seed) hlen1
  let bytes1 := b0 (Array.to_slice vk.pk_seed)
  have hbytes1_val : bytes1.val = vk.pk_seed.val ++ (Array.repeat 32#usize 0#u8).val.drop 16 := by
    simpa [to_slice_val] using hb0 (Array.to_slice vk.pk_seed)
      (by simp [Slice.length, vk.pk_seed.property])
  obtain ⟨s3, b3, h3, hs3, hb3⟩ :=
    array_index_mut_range_from_val bytes1 16#usize (by decide)
  have hlen2 : s3.length = (Array.to_slice vk.pk_root).length := by
    simp [hs3, Slice.length, vk.pk_root.property]
  have hcopy2 := slice_copy_from_slice_ok s3 (Array.to_slice vk.pk_root) hlen2
  refine ⟨b3 (Array.to_slice vk.pk_root), ?_, ?_⟩
  · simp [ha_default_u8, usize_wrapping_mul_16_2, usize_mul_16_2, h0, ha_as_slice, hcopy1, bytes1, h3, hcopy2]
  · have hval := hb3 (Array.to_slice vk.pk_root)
      (by simp [Slice.length, vk.pk_root.property])
    rw [hval, hbytes1_val, to_slice_val]
    have hps : vk.pk_seed.val.length = 16 := vk.pk_seed.property
    simp [hps]

/-- 14. shake128s_vk_try_from rejects any slice whose length is not 32. -/
theorem shake128s_vk_try_from_bad_len (s : Slice U8) (hne : s.val.length ≠ 32) :
    shake128s_vk_try_from s = ok (.Err ()) := by
  unfold shake128s_vk_try_from
    slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  simp only [usize_mul_16_2, bind_ok]
  have hne' : (Slice.len s != 32#usize) = true := by
    simp [bne_iff_ne]
    exact hne
  simp [hne']

/-- 15. shake128s_vk_try_from composed with shake128s_vk_to_bytes is the exact identity. -/
theorem shake128s_vk_roundtrip (vk : slh_dsa.verifying_key.VerifyingKey) :
    (do let b ← shake128s_vk_to_bytes vk
        shake128s_vk_try_from (Array.to_slice b)) = ok (.Ok vk) := by
  obtain ⟨arr, hto, hval⟩ := shake128s_vk_to_bytes_exact vk
  rw [hto, bind_ok]
  unfold shake128s_vk_try_from
    slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hlen : Slice.len (Array.to_slice arr) = 32#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, arr.property]
  have hps : vk.pk_seed.val.length = 16 := vk.pk_seed.property
  have hpr : vk.pk_root.val.length = 16 := vk.pk_root.property
  have hidx1 : slice_index_range_to (Array.to_slice arr) { «end» := 16#usize } =
      ok (Array.to_slice vk.pk_seed) := by
    unfold slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
    simp [Slice.length, Slice.eq_iff, Slice.from_val, List.slice, hval, hps]
  have hidx2 : slice_index_range_from (Array.to_slice arr) { start := 16#usize } =
      ok (Array.to_slice vk.pk_root) := by
    unfold slice_index_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index
    simp [Slice.length, Slice.eq_iff, Slice.getElem!_val_drop, hval, hps]
  simp only [usize_mul_16_2, bind_ok, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hidx1, hidx2]
  have hps' : (Array.to_slice vk.pk_seed).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hps
  have hpr' : (Array.to_slice vk.pk_root).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hpr
  rw [ha_clone_from_slice_u8 (Array.to_slice vk.pk_seed) hps', bind_ok]
  rw [ha_clone_from_slice_u8 (Array.to_slice vk.pk_root) hpr', bind_ok]
  have heq1 : Array.from (Array.to_slice vk.pk_seed).val hps' = vk.pk_seed := by
    rw [Array.eq_iff, Array.from_val, to_slice_val]
  have heq2 : Array.from (Array.to_slice vk.pk_root).val hpr' = vk.pk_root := by
    rw [Array.eq_iff, Array.from_val, to_slice_val]
  rw [heq1, heq2]

/-- 16. shake128s_sk_to_bytes serializes sk_seed || sk_prf || pk_seed || pk_root (64 bytes). -/
theorem shake128s_sk_to_bytes_exact (sk : slh_dsa.signing_key.SigningKey) :
    ∃ arr, shake128s_sk_to_bytes sk = ok arr ∧
      arr.val = sk.sk_seed.val ++ sk.sk_prf.val ++
        sk.verifying_key.pk_seed.val ++ sk.verifying_key.pk_root.val := by
  unfold shake128s_sk_to_bytes
    slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.to_bytes
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨s0, b0, h0, hs0, hb0⟩ :=
    array_index_mut_range_to_val (Array.repeat 64#usize 0#u8) 16#usize (by decide)
  have hcopy1 := slice_copy_from_slice_ok s0 (Array.to_slice sk.sk_seed)
    (by simp [hs0, Slice.length, sk.sk_seed.property])
  let bytes1 := b0 (Array.to_slice sk.sk_seed)
  have hbytes1 : bytes1.val = sk.sk_seed.val ++ (Array.repeat 64#usize 0#u8).val.drop 16 := by
    simpa [to_slice_val] using hb0 (Array.to_slice sk.sk_seed)
      (by simp [Slice.length, sk.sk_seed.property])
  obtain ⟨s3, b3, h3, hs3, hb3⟩ :=
    array_index_mut_range_val bytes1 16#usize 32#usize (by decide) (by decide)
  have hcopy2 := slice_copy_from_slice_ok s3 (Array.to_slice sk.sk_prf)
    (by simp [hs3, Slice.length, sk.sk_prf.property])
  let bytes2 := b3 (Array.to_slice sk.sk_prf)
  have hbytes2 : bytes2.val = bytes1.val.take 16 ++ sk.sk_prf.val ++ bytes1.val.drop 32 := by
    simpa [to_slice_val] using hb3 (Array.to_slice sk.sk_prf)
      (by simp [Slice.length, sk.sk_prf.property])
  obtain ⟨s6, b6, h6, hs6, hb6⟩ :=
    array_index_mut_range_from_val bytes2 32#usize (by decide)
  obtain ⟨vk_arr, hvk_to, hvk_val⟩ := shake128s_vk_to_bytes_exact sk.verifying_key
  unfold shake128s_vk_to_bytes at hvk_to
  have hcopy3 := slice_copy_from_slice_ok s6 (Array.to_slice vk_arr)
    (by simp [hs6, Slice.length, vk_arr.property])
  refine ⟨b6 (Array.to_slice vk_arr), ?_, ?_⟩
  · simp [ha_default_u8, h0, ha_as_slice, hcopy1, bytes1, usize_mul_2_16, h3, hcopy2,
      bytes2, h6, hvk_to, hcopy3]
  · have hval := hb6 (Array.to_slice vk_arr)
      (by simp [Slice.length, vk_arr.property])
    rw [hval, hbytes2, hbytes1, to_slice_val]
    have hss : sk.sk_seed.val.length = 16 := sk.sk_seed.property
    have hsp : sk.sk_prf.val.length = 16 := sk.sk_prf.property
    have htake1 : (sk.sk_seed.val ++ (Array.repeat 64#usize 0#u8).val.drop 16).take 16 =
        sk.sk_seed.val := by
      simp [hss]
    rw [htake1]
    have hlen12 : (sk.sk_seed.val ++ sk.sk_prf.val).length = 32 := by simp [hss, hsp]
    have htake2 :
        (sk.sk_seed.val ++ sk.sk_prf.val ++
          (sk.sk_seed.val ++ (Array.repeat 64#usize 0#u8).val.drop 16).drop 32).take 32 =
        sk.sk_seed.val ++ sk.sk_prf.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    change List.take 32 _ ++ _ = _
    rw [htake2, hvk_val]
    simp [List.append_assoc]

/-- 17. shake128s_sk_try_from rejects any slice whose length is not 64. -/
theorem shake128s_sk_try_from_bad_len (s : Slice U8) (hne : s.val.length ≠ 64) :
    shake128s_sk_try_from s = ok (.Err ()) := by
  unfold shake128s_sk_try_from
    slh_dsa.signing_key.SigningKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE
    signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  have hne' : (Slice.len s != 64#usize) = true := by
    simp [bne_iff_ne]
    exact hne
  simp [hne']

/-- 18. shake128s_sk_try_from composed with shake128s_sk_to_bytes is the exact identity. -/
theorem shake128s_sk_roundtrip (sk : slh_dsa.signing_key.SigningKey) :
    (do let b ← shake128s_sk_to_bytes sk
        shake128s_sk_try_from (Array.to_slice b)) = ok (.Ok sk) := by
  obtain ⟨arr, hto, hval⟩ := shake128s_sk_to_bytes_exact sk
  rw [hto, bind_ok]
  unfold shake128s_sk_try_from
    slh_dsa.signing_key.SigningKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hss : sk.sk_seed.val.length = 16 := sk.sk_seed.property
  have hsp : sk.sk_prf.val.length = 16 := sk.sk_prf.property
  have hps : sk.verifying_key.pk_seed.val.length = 16 := sk.verifying_key.pk_seed.property
  have hpr : sk.verifying_key.pk_root.val.length = 16 := sk.verifying_key.pk_root.property
  have hlen : Slice.len (Array.to_slice arr) = 64#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, arr.property]
  let rest_slice : Slice U8 :=
    Slice.from (sk.sk_prf.val ++ sk.verifying_key.pk_seed.val ++ sk.verifying_key.pk_root.val)
      (by simp [hsp, hps, hpr]; scalar_tac)
  let vk_slice : Slice U8 :=
    Slice.from (sk.verifying_key.pk_seed.val ++ sk.verifying_key.pk_root.val)
      (by simp [hps, hpr]; scalar_tac)
  have hsplit1 : core.slice.Slice.split_at (Array.to_slice arr) 16#usize =
      ok (Array.to_slice sk.sk_seed, rest_slice) := by
    unfold core.slice.Slice.split_at
    simp [Slice.length, rest_slice, hval,
      Slice.eq_iff, Slice.from_val, List.append_assoc, hss]
  have hsplit2 : core.slice.Slice.split_at rest_slice 16#usize =
      ok (Array.to_slice sk.sk_prf, vk_slice) := by
    unfold core.slice.Slice.split_at
    simp [Slice.length, rest_slice, vk_slice, hsp, hps, hpr,
      Slice.eq_iff, Slice.from_val, List.append_assoc]
  have hvk_try :
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from vk_slice =
      ok (.Ok sk.verifying_key) := by
    unfold slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
      typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    have hvklen : Slice.len vk_slice = 32#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, vk_slice, Slice.from_val, hps, hpr]
    have hidx1 : slice_index_range_to vk_slice { «end» := 16#usize } =
        ok (Array.to_slice sk.verifying_key.pk_seed) := by
      unfold slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
      simp [Slice.length, vk_slice, Slice.eq_iff, Slice.from_val,
        List.slice, hps, hpr]
    have hidx2 : slice_index_range_from vk_slice { start := 16#usize } =
        ok (Array.to_slice sk.verifying_key.pk_root) := by
      unfold slice_index_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index
      simp [Slice.length, vk_slice, Slice.eq_iff, Slice.from_val,
        Slice.getElem!_val_drop, hps, hpr]
    simp only [usize_mul_16_2, bind_ok, hvklen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hidx1, hidx2]
    have hps' : (Array.to_slice sk.verifying_key.pk_seed).val.length = (16#usize).val := by
      rw [to_slice_val]; exact hps
    have hpr' : (Array.to_slice sk.verifying_key.pk_root).val.length = (16#usize).val := by
      rw [to_slice_val]; exact hpr
    rw [ha_clone_from_slice_u8 (Array.to_slice sk.verifying_key.pk_seed) hps', bind_ok]
    rw [ha_clone_from_slice_u8 (Array.to_slice sk.verifying_key.pk_root) hpr', bind_ok]
    have heq1 : Array.from (Array.to_slice sk.verifying_key.pk_seed).val hps' =
        sk.verifying_key.pk_seed := by
      rw [Array.eq_iff, Array.from_val, to_slice_val]
    have heq2 : Array.from (Array.to_slice sk.verifying_key.pk_root).val hpr' =
        sk.verifying_key.pk_root := by
      rw [Array.eq_iff, Array.from_val, to_slice_val]
    rw [heq1, heq2]
  simp [hlen, hsplit1, hsplit2, hvk_try,
    core.result.Result.Insts.CoreOpsTry.branch,
    slh_dsa.signing_key.SkSeed.Insts.CoreConvertFromSharedSliceU8.from,
    slh_dsa.signing_key.SkPrf.Insts.CoreConvertFromSharedSliceU8.from]
  have hss' : (Array.to_slice sk.sk_seed).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hss
  have hsp' : (Array.to_slice sk.sk_prf).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hsp
  rw [ha_clone_from_slice_u8 (Array.to_slice sk.sk_seed) hss', bind_ok]
  rw [ha_clone_from_slice_u8 (Array.to_slice sk.sk_prf) hsp', bind_ok]
  simp

/-- 19. sha2_128s_vk_to_bytes serializes pk_seed || pk_root into 32 bytes. -/
theorem sha2_128s_vk_to_bytes_exact (vk : slh_dsa.verifying_key.VerifyingKey_1) :
    ∃ arr, sha2_128s_vk_to_bytes vk = ok arr ∧
      arr.val = vk.pk_seed.val ++ vk.pk_root.val := by
  unfold sha2_128s_vk_to_bytes
    slh_dsa.verifying_key.VerifyingKey_1Sha2L1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.to_bytes
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨s0, b0, h0, hs0, hb0⟩ :=
    array_index_mut_range_to_val (Array.repeat 32#usize 0#u8) 16#usize (by decide)
  have hcopy1 := slice_copy_from_slice_ok s0 (Array.to_slice vk.pk_seed)
    (by simp [hs0, Slice.length, vk.pk_seed.property])
  let bytes1 := b0 (Array.to_slice vk.pk_seed)
  have hbytes1_val : bytes1.val = vk.pk_seed.val ++ (Array.repeat 32#usize 0#u8).val.drop 16 := by
    simpa [to_slice_val] using hb0 (Array.to_slice vk.pk_seed)
      (by simp [Slice.length, vk.pk_seed.property])
  obtain ⟨s3, b3, h3, hs3, hb3⟩ :=
    array_index_mut_range_from_val bytes1 16#usize (by decide)
  have hcopy2 := slice_copy_from_slice_ok s3 (Array.to_slice vk.pk_root)
    (by simp [hs3, Slice.length, vk.pk_root.property])
  refine ⟨b3 (Array.to_slice vk.pk_root), ?_, ?_⟩
  · simp [ha_default_u8, usize_wrapping_mul_16_2, usize_mul_16_2, h0, ha_as_slice, hcopy1, bytes1, h3, hcopy2]
  · have hval := hb3 (Array.to_slice vk.pk_root)
      (by simp [Slice.length, vk.pk_root.property])
    rw [hval, hbytes1_val, to_slice_val]
    have hps : vk.pk_seed.val.length = 16 := vk.pk_seed.property
    simp [hps]

/-- 20. sha2_128s_vk_try_from composed with sha2_128s_vk_to_bytes is the exact identity. -/
theorem sha2_128s_vk_roundtrip (vk : slh_dsa.verifying_key.VerifyingKey_1) :
    (do let b ← sha2_128s_vk_to_bytes vk
        sha2_128s_vk_try_from (Array.to_slice b)) = ok (.Ok vk) := by
  obtain ⟨arr, hto, hval⟩ := sha2_128s_vk_to_bytes_exact vk
  rw [hto, bind_ok]
  unfold sha2_128s_vk_try_from
    slh_dsa.verifying_key.VerifyingKey_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hlen : Slice.len (Array.to_slice arr) = 32#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, arr.property]
  have hps : vk.pk_seed.val.length = 16 := vk.pk_seed.property
  have hpr : vk.pk_root.val.length = 16 := vk.pk_root.property
  have hidx1 : slice_index_range_to (Array.to_slice arr) { «end» := 16#usize } =
      ok (Array.to_slice vk.pk_seed) := by
    unfold slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
    simp [Slice.length, Slice.eq_iff, Slice.from_val, List.slice, hval, hps]
  have hidx2 : slice_index_range_from (Array.to_slice arr) { start := 16#usize } =
      ok (Array.to_slice vk.pk_root) := by
    unfold slice_index_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index
    simp [Slice.length, Slice.eq_iff, Slice.getElem!_val_drop, hval, hps]
  simp only [usize_mul_16_2, bind_ok, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hidx1, hidx2]
  have hps' : (Array.to_slice vk.pk_seed).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hps
  have hpr' : (Array.to_slice vk.pk_root).val.length = (16#usize).val := by
    rw [to_slice_val]; exact hpr
  rw [ha_clone_from_slice_u8 (Array.to_slice vk.pk_seed) hps', bind_ok]
  rw [ha_clone_from_slice_u8 (Array.to_slice vk.pk_root) hpr', bind_ok]
  have heq1 : Array.from (Array.to_slice vk.pk_seed).val hps' = vk.pk_seed := by
    rw [Array.eq_iff, Array.from_val, to_slice_val]
  have heq2 : Array.from (Array.to_slice vk.pk_root).val hpr' = vk.pk_root := by
    rw [Array.eq_iff, Array.from_val, to_slice_val]
  rw [heq1, heq2]

/-- 21. shake128s_sig_try_from rejects any slice whose length is not 7856 (FIPS 205 SLH-DSA-SHAKE-128s). -/
theorem shake128s_sig_try_from_bad_len (s : Slice U8) (hne : s.val.length ≠ 7856) :
    shake128s_sig_try_from s = ok (.Err ()) := by
  unfold shake128s_sig_try_from
    slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE
    signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  have hne' : (Slice.len s != 7856#usize) = true := by
    simp [bne_iff_ne]
    exact hne
  simp [hne']

/-- 22. sha2_128s_sig_try_from rejects any slice whose length is not 7856 (FIPS 205 SLH-DSA-SHA2-128s). -/
theorem sha2_128s_sig_try_from_bad_len (s : Slice U8) (hne : s.val.length ≠ 7856) :
    sha2_128s_sig_try_from s = ok (.Err ()) := by
  unfold sha2_128s_sig_try_from
    slh_dsa.signature_encoding.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
    typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE
    signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  have hne' : (Slice.len s != 7856#usize) = true := by
    simp [bne_iff_ne]
    exact hne
  simp [hne']

/-- 23. Extracted `VerifyingKey<Shake128s>::raw_try_verify_with_context` rejects any context
    whose length exceeds 255 bytes without panicking (FIPS 205 Algorithm 24 context length bound). -/
theorem shake128s_verify_rejects_oversized_ctx
    (vk : slh_dsa.verifying_key.VerifyingKey)
    (msg : Slice (Slice Std.U8))
    (ctx : Slice Std.U8)
    (sig : slh_dsa.signature_encoding.Signature)
    (hgt : ctx.val.length > 255) :
    slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_try_verify_with_context
      vk msg ctx sig = ok (.Err ()) := by
  unfold
    slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_try_verify_with_context
    U8.Insts.CoreConvertTryFromUsize.try_from
    signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default
  have hnotle : ¬(ctx.val.length ≤ U8.max) := by scalar_tac
  simp [hnotle]

end SlhDsaExtracted.Proofs
