import Slhdsa.Proofs.Slh
open Aeneas Aeneas.Std Result

/-! The crate's interface, module `api`, for any valid parameter set. -/

namespace slhdsa

@[step]
theorem api_keygen_spec {N : Usize} {vsp : params.ValidSecurityParam (params.SecurityParam N)} (p : params.Params) (hp : PN p N) (seeds sk pk : Slice U8)
    (hseeds : seeds.length = 3 * N.val) (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    api.keygen vsp p seeds sk pk ⦃ r =>
      (bytes r.1.val, bytes r.2.val) =
        Spec.slhKeygenInternal (paramsS p) (Spec.block (paramsS p) (bytes seeds.val) 0)
          (Spec.block (paramsS p) (bytes seeds.val) 1) (Spec.block (paramsS p) (bytes seeds.val) 2) ∧
      r.1.length = 4 * N.val ∧ r.2.length = 2 * N.val ⦄ := by
  unfold api.keygen
  let* ⟨ sk_seed, sk_seed_post ⟩ ← block_spec
  let* ⟨ sk_prf, sk_prf_post ⟩ ← block_spec
  let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
  apply WP.spec_mono (slh_keygen_internal_spec p hp sk_seed sk_prf pk_seed sk pk hsk hpk)
  rintro r ⟨h1, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  rw [h1, bytes_block_N p hp seeds sk_seed 0 sk_seed_post, bytes_block_N p hp seeds sk_prf 1 sk_prf_post,
    bytes_block_N p hp seeds pk_seed 2 pk_seed_post]

@[step]
theorem api_public_key_spec {N : Usize} {vsp : params.ValidSecurityParam (params.SecurityParam N)} (p : params.Params) (hp : PN p N) (sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    api.public_key vsp sk pk ⦃ r => bytes r.val = Spec.skPk (paramsS p) (bytes sk.val) ∧
      r.length = 2 * N.val ⦄ := by
  have hN := hp.le32
  unfold api.public_key
  let* ⟨ i, i_post ⟩ ← Usize.mul_spec
  let* ⟨ i1, i1_post ⟩ ← Usize.mul_spec
  rw [slice_get_range_some sk i i1 (by scalar_tac) (by scalar_tac)]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  let* ⟨ r, r_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  · simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop] at hsk hpk ⊢
    omega
  subst r_post
  refine ⟨?_, by
    simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop] at hsk ⊢
    omega⟩
  simp only [Slice.from_val, List.slice, Spec.skPk, hp.n, bytes_take, bytes_drop, i_post, i1_post]
  rw [List.take_of_length_le (by simp only [List.length_drop, bytes_length]; simp only [Slice.length] at hsk; omega)]

/-- `api.sign` is the plain signer `slh_sign`. -/
@[step]
theorem api_sign_spec {N : Usize} {vsp : params.ValidSecurityParam (params.SecurityParam N)} (p : params.Params) (hp : PN p N) (m ctx sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    api.sign vsp p m ctx sk addrnd ⦃ r =>
      r.map (fun v => bytes v.val) =
        Spec.slhSign (paramsS p) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes addrnd.val) ⦄ := by
  unfold api.sign
  exact slh_sign_spec p hp m ctx sk addrnd hsk hm

@[step]
theorem api_sign_deterministic_spec {N : Usize} {vsp : params.ValidSecurityParam (params.SecurityParam N)} (p : params.Params) (hp : PN p N) (m ctx sk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    api.sign_deterministic vsp p m ctx sk ⦃ r =>
      r.map (fun v => bytes v.val) =
        Spec.slhSign (paramsS p) (bytes m.val) (bytes ctx.val) (bytes sk.val)
          (Spec.block (paramsS p) (bytes sk.val) 2) ⦄ := by
  unfold api.sign_deterministic
  let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
  apply WP.spec_mono (slh_sign_spec p hp m ctx sk pk_seed hsk hm)
  intro r hr
  rw [hr, bytes_block_N p hp sk pk_seed 2 pk_seed_post]

@[step]
theorem api_verify_spec {N : Usize} {vsp : params.ValidSecurityParam (params.SecurityParam N)} (p : params.Params) (hp : PN p N) (m sig ctx pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    api.verify vsp p m sig ctx pk ⦃ b =>
      b = Spec.slhVerify (paramsS p) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄ := by
  unfold api.verify
  exact slh_verify_spec p hp m sig ctx pk hpk hm

end slhdsa
