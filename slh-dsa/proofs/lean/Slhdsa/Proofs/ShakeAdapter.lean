import Slhdsa.Proofs.ShakeApi
import Slhdsa.Proofs.Adapter
open Aeneas Aeneas.Std Result

/-! The SHAKE copy of the adapter (`rust/src/shake/adapter.rs`): the statements
of `Proofs/Adapter.lean` against the SHAKE parameter sets (`params p`). -/

namespace slhdsa.Shake

@[step]
theorem adapter_sk_ok_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Slice U8) :
    adapter.sk_ok N p sk ⦃ r => r = decide (sk.length = 4 * N.val) ⦄ := by
  unfold adapter.sk_ok
  have := hp.le32
  simp only [hp.n_eq, ↓reduceIte]
  step*

@[step]
theorem adapter_pk_ok_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (pk : Slice U8) :
    adapter.pk_ok N p pk ⦃ r => r = decide (pk.length = 2 * N.val) ⦄ := by
  unfold adapter.pk_ok
  have := hp.le32
  simp only [hp.n_eq, ↓reduceIte]
  step*

@[step]
theorem adapter_addrnd_ok_spec (N : Usize) (addrnd : Option (Slice U8)) :
    adapter.addrnd_ok N addrnd ⦃ r => r = true ↔ (∀ r' ∈ addrnd, r'.length = N.val) ⦄ := by
  unfold adapter.addrnd_ok
  cases addrnd <;> simp [len_eq_iff]

@[step]
theorem adapter_randomizer_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Slice U8)
    (addrnd : Option (Slice U8)) (hsk : sk.length = 4 * N.val)
    (hr : ∀ r' ∈ addrnd, r'.length = N.val) :
    adapter.randomizer N sk addrnd ⦃ a => bytes a.val = randS (paramsS p) (bytes sk.val) addrnd ⦄ := by
  unfold adapter.randomizer
  have := hp.le32
  cases addrnd with
  | none =>
    let* ⟨ b, b_post ⟩ ← block_spec
    simp only [randS]
    exact bytes_block_N p hp sk b 2 b_post
  | some r =>
    have hl := hr r rfl
    let* ⟨ r1, r1_post ⟩ ← block_spec
    have := bytes_block_N p hp r r1 0 r1_post
    rw [this]
    simp only [randS, Spec.block, Nat.zero_mul, List.drop_zero]
    have hl' : r.val.length = N.val := hl
    rw [List.take_of_length_le (by simp only [bytes_length, hp.n]; omega)]

/-- **Signing through the shake.adapter.** A context of more than 255 bytes is
refused, with `sig` untouched; otherwise `sig` receives the signature of
Algorithm 22 with the adapter's randomness. -/
@[step]
theorem shake_pub_slh_sign_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) :
    (family.Shake.Insts.SlhdsaFamilySlhPublicOps N).SlhInternalOpsInst.slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (params p) (bytes m.val) (bytes sk.val) (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilySlhPublicOps
  exact shake_inst_slh_sign_internal_spec p hp m sk addrnd hsk

@[step]
theorem shake_inst_slh_verify_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig ctx pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    (family.Shake.Insts.SlhdsaFamilySlhPublicOps N).slh_verify p m sig ctx pk ⦃ b =>
      b = Spec.slhVerify (params p) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilySlhPublicOps family.Shake.Insts.SlhdsaFamilySlhPublicOps.slh_verify
  exact slh_verify_spec p hp m sig ctx pk hpk hm

theorem adapter_sign_into_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)}
    (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (m ctx sk : Slice U8) (addrnd : Option (Slice U8)) (sig : Slice U8)
    (hsk : sk.length = 4 * N.val) (hsig : sig.length = (paramsS p).sigBytes)
    (hr : ∀ r' ∈ addrnd, r'.length = N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    shake.adapter.sign_into vsp p m ctx sk addrnd sig ⦃ r =>
      (r.1 = true ↔ ctx.length ≤ 255) ∧
      (r.1 = true → Spec.slhSign (params p) (bytes m.val) (bytes ctx.val) (bytes sk.val)
          (randS (paramsS p) (bytes sk.val) addrnd) = some (bytes r.2.val)) ∧
      (r.1 = false → r.2 = sig) ⦄ := by
  unfold shake.adapter.sign_into adapter.sign_into_with
  simp only
  split
  · rename_i hc
    have : ¬ ctx.length ≤ 255 := by scalar_tac
    simp [this]
  · rename_i hc
    have hc' : ctx.length ≤ 255 := by scalar_tac
    have hm' := hm
    simp only [Room] at hm'
    let* ⟨ b, hb ⟩ ← adapter_sk_ok_spec p hp sk
    simp only [hb, hsk, decide_true, ↓reduceIte]
    let* ⟨ b1, hb1 ⟩ ← adapter_addrnd_ok_spec
    simp only [hb1.2 hr, ↓reduceIte]
    let* ⟨ i2, hi2 ⟩ ← sig_bytes_spec p hp.valid
    have hne : (Slice.len sig != i2) = false := by
      simp only [bne_eq_false_iff_eq, len_eq_iff, hsig, hi2]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    let* ⟨ rand, rand_post ⟩ ← adapter_randomizer_spec p hp sk addrnd hsk hr
    let* ⟨ mp, mp_post, mp_len ⟩ ← with_context_spec m ctx hc' (by omega)
    have hl : (alloc.vec.Vec.deref mp).length = 2 + ctx.length + m.length := by
      simpa [alloc.vec.Vec.deref, Slice.length] using mp_len
    have hroom : Room (alloc.vec.Vec.deref mp).length (msgSlack N.val) := by
      simp only [Room] at hm ⊢; rw [hl]; omega
    let* ⟨ s, s_post, s_len ⟩ ← shake_pub_slh_sign_internal_spec p hp (alloc.vec.Vec.deref mp) sk rand hsk
    step*
    have hnot : ¬ (bytes ctx.val).length > 255 := by simp; scalar_tac
    refine ⟨by simp [hc'], fun _ => ?_, fun h => by simp at h⟩
    simp only [Spec.slhSign, hnot, ↓reduceIte, Option.some.injEq]
    rw [sig1_post, ← rand_post, ← mp_post]
    simpa [alloc.vec.Vec.deref] using s_post.symm

/-- The context test comes first: a long context is refused whatever the other
arguments. -/
theorem adapter_sign_into_long_ctx (N : Usize) {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)}
    (p : _root_.slhdsa.params.Params) (m ctx sk : Slice U8)
    (addrnd : Option (Slice U8)) (sig : Slice U8) (hc : 255 < ctx.length) :
    shake.adapter.sign_into vsp p m ctx sk addrnd sig = ok (false, sig) := by
  unfold shake.adapter.sign_into adapter.sign_into_with
  have : Slice.len ctx > 255#usize := by simp [GT.gt, UScalar.lt_equiv]; scalar_tac
  simp [this]

/-- A private key or randomizer of the wrong length is refused, with `sig`
untouched. -/
theorem adapter_sign_into_bad_len {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)}
    (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (m ctx sk : Slice U8) (addrnd : Option (Slice U8)) (sig : Slice U8)
    (h : ¬ (sk.length = 4 * N.val ∧ (∀ r' ∈ addrnd, r'.length = N.val))) :
    shake.adapter.sign_into vsp p m ctx sk addrnd sig ⦃ r => r = (false, sig) ⦄ := by
  unfold shake.adapter.sign_into adapter.sign_into_with
  simp only
  split
  · simp
  · let* ⟨ b, hb ⟩ ← adapter_sk_ok_spec p hp sk
    by_cases hsk : sk.length = 4 * N.val
    · simp only [hb, hsk, decide_true, ↓reduceIte]
      let* ⟨ b1, hb1 ⟩ ← adapter_addrnd_ok_spec
      have : b1 = false := by
        cases b1
        · rfl
        · exact absurd ⟨hsk, hb1.1 rfl⟩ h
      simp [this]
    · simp [hb, hsk]

/-- **Signing without context through the adapter**: `sig` receives the
signature of Algorithm 19 with the adapter's randomness. -/
@[step]
theorem adapter_sign_internal_into_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)}
    (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (m sk : Slice U8) (addrnd : Option (Slice U8)) (sig : Slice U8)
    (hsk : sk.length = 4 * N.val) (hsig : sig.length = (paramsS p).sigBytes)
    (hr : ∀ r' ∈ addrnd, r'.length = N.val) (hm : Room m.length (msgSlack N.val)) :
    shake.adapter.sign_internal_into vsp p m sk addrnd sig ⦃ r =>
      r.1 = true ∧ bytes r.2.val = Spec.slhSignInternal (params p) (bytes m.val) (bytes sk.val)
        (randS (paramsS p) (bytes sk.val) addrnd) ⦄ := by
  unfold shake.adapter.sign_internal_into adapter.sign_internal_into_with
  let* ⟨ b, hb ⟩ ← adapter_sk_ok_spec p hp sk
  simp only [hb, hsk, decide_true, ↓reduceIte]
  let* ⟨ b1, hb1 ⟩ ← adapter_addrnd_ok_spec
  simp only [hb1.2 hr, ↓reduceIte]
  let* ⟨ i1, hi1 ⟩ ← sig_bytes_spec p hp.valid
  have hne : (Slice.len sig != i1) = false := by
    simp only [bne_eq_false_iff_eq, len_eq_iff, hsig, hi1]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  let* ⟨ rand, rand_post ⟩ ← adapter_randomizer_spec p hp sk addrnd hsk hr
  let* ⟨ s, s_post, s_len ⟩ ← shake_inst_slh_sign_internal_spec p hp m sk rand hsk
  step*
  try refine ⟨rfl, ?_⟩
  rw [sig1_post, ← rand_post, ← s_post]
  simp [alloc.vec.Vec.deref]

/-- **Key generation from three separate seeds**: Algorithm 18. -/
@[step]
theorem adapter_keygen_seeds_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed sk pk : Slice U8)
    (h1 : sk_seed.length = N.val) (h2 : sk_prf.length = N.val) (h3 : pk_seed.length = N.val)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    shake.adapter.keygen_seeds vsp p sk_seed sk_prf pk_seed sk pk ⦃ r =>
      r.1 = true ∧ (bytes r.2.1.val, bytes r.2.2.val) =
        Spec.slhKeygenInternal (params p) (bytes sk_seed.val) (bytes sk_prf.val) (bytes pk_seed.val) ⦄ := by
  unfold shake.adapter.keygen_seeds adapter.keygen_seeds_with
  have := hp.le32
  have hn : (N != p.n) = false := by simp [hp.n_eq]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  have e : ∀ (s : Slice U8) (n : Usize), s.length = n.val → (Slice.len s != n) = false := by
    intro s n h; simp [len_eq_iff, h]
  simp only [e _ _ h1, e _ _ h2, e _ _ h3, Bool.false_eq_true, ↓reduceIte]
  step*
  all_goals try (simp only [len_eq_iff] at *; scalar_tac)
  try refine ⟨rfl, ?_⟩
  rw [sk1_post, slhdsa.bytes_block0 _ _ h1 a_post, slhdsa.bytes_block0 _ _ h2 b_post, slhdsa.bytes_block0 _ _ h3 c_post]

/-- Seeds or key buffers of the wrong length are refused, with the buffers
untouched. -/
theorem adapter_keygen_seeds_bad_len {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed sk pk : Slice U8)
    (h : ¬ (sk_seed.length = N.val ∧ sk_prf.length = N.val ∧ pk_seed.length = N.val ∧
      sk.length = 4 * N.val ∧ pk.length = 2 * N.val)) :
    shake.adapter.keygen_seeds vsp p sk_seed sk_prf pk_seed sk pk ⦃ r => r = (false, sk, pk) ⦄ := by
  unfold shake.adapter.keygen_seeds adapter.keygen_seeds_with
  have := hp.le32
  have hn : (N != p.n) = false := by simp [hp.n_eq]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : sk_seed.length = N.val
  · by_cases h2 : sk_prf.length = N.val
    · by_cases h3 : pk_seed.length = N.val
      · simp only [(len_eq_iff _ _).2 h1, (len_eq_iff _ _).2 h2, (len_eq_iff _ _).2 h3,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step*
        all_goals simp_all [len_eq_iff, Slice.length]
        all_goals scalar_tac
      · simp [len_eq_iff, h1, h2, h3]
    · simp [len_eq_iff, h1, h2]
  · simp [len_eq_iff, h1]

/-- **Key generation from `3n` bytes of seeds**: Algorithm 18 on the three
blocks. -/
@[step]
theorem adapter_keygen_into_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N) (seeds sk pk : Slice U8)
    (hseeds : seeds.length = 3 * N.val) (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    shake.adapter.keygen_into vsp p seeds sk pk ⦃ r =>
      r.1 = true ∧ (bytes r.2.1.val, bytes r.2.2.val) =
        Spec.slhKeygenInternal (params p) (Spec.block (paramsS p) (bytes seeds.val) 0)
          (Spec.block (paramsS p) (bytes seeds.val) 1) (Spec.block (paramsS p) (bytes seeds.val) 2) ⦄ := by
  unfold shake.adapter.keygen_into adapter.keygen_into_with
  have := hp.le32
  have hn : (N != p.n) = false := by simp [hp.n_eq]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  step*
  all_goals try (simp only [len_eq_iff] at *; scalar_tac)
  try refine ⟨rfl, ?_⟩
  rw [sk1_post, bytes_block_N p hp seeds a 0 a_post, bytes_block_N p hp seeds b 1 b_post,
    bytes_block_N p hp seeds c 2 c_post]

/-- **Verification through the adapter**: Algorithm 24 on a public key of the
right length, and `false` on any other. -/
@[step]
theorem adapter_verify_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig ctx pk : Slice U8)
    (hm : Room m.length (msgSlack N.val + 257)) :
    shake.adapter.verify vsp p m sig ctx pk ⦃ b =>
      b = (decide (pk.length = 2 * N.val) &&
        Spec.slhVerify (params p) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val)) ⦄ := by
  unfold shake.adapter.verify adapter.verify_with
  let* ⟨ b, hb ⟩ ← adapter_pk_ok_spec p hp pk
  by_cases hpk : pk.length = 2 * N.val
  · simp only [hb, hpk, decide_true, ↓reduceIte, Bool.true_and]
    exact shake_inst_slh_verify_spec p hp m sig ctx pk hpk hm
  · simp [hb, hpk]

/-- **Verification without context through the adapter**: Algorithm 20 on a
public key of the right length, and `false` on any other. -/
@[step]
theorem adapter_verify_internal_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hm : Room m.length (msgSlack N.val)) :
    shake.adapter.verify_internal vsp p m sig pk ⦃ b =>
      b = (decide (pk.length = 2 * N.val) &&
        Spec.slhVerifyInternal (params p) (bytes m.val) (bytes sig.val) (bytes pk.val)) ⦄ := by
  unfold shake.adapter.verify_internal adapter.verify_internal_with
  let* ⟨ b, hb ⟩ ← adapter_pk_ok_spec p hp pk
  by_cases hpk : pk.length = 2 * N.val
  · simp only [hb, hpk, decide_true, ↓reduceIte, Bool.true_and]
    exact slh_verify_internal_spec p hp m sig pk hpk hm
  · simp [hb, hpk]

/-- **A private key from bytes, unchecked**: exactly the `4n`-byte strings are
accepted; the public key is then the one the private key holds. Buffers of the
wrong length are refused. -/
@[step]
theorem adapter_signing_key_from_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N) (b sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    adapter.signing_key_from vsp b sk pk ⦃ r =>
      (r.1 = true ↔ b.length = 4 * N.val) ∧
      (r.1 = true → r.2.1.val = b.val ∧ bytes r.2.2.val = Spec.skPk (paramsS p) (bytes b.val)) ∧
      (r.1 = false → r.2.1 = sk ∧ r.2.2 = pk) ⦄ := by
  unfold adapter.signing_key_from
  have := hp.le32
  let* ⟨ i1, i1_post ⟩ ← Usize.mul_spec
  have e1 : (Slice.len sk != i1) = false := by simp [len_eq_iff, hsk, i1_post]
  simp only [e1, Bool.false_eq_true, ↓reduceIte]
  let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
  have e2 : (Slice.len pk != i3) = false := by simp [len_eq_iff, hpk, i3_post]
  simp only [e2, Bool.false_eq_true, ↓reduceIte]
  let* ⟨ ok1, sk1, h1, h2, h3 ⟩ ← enc_secret_key_from_spec
  split
  · rename_i hok
    have hb : b.length = sk.length := by rw [h1] at hok; simpa using hok
    have hs : sk1.val = b.val := h2 hok
    have hs1 : sk1.length = 4 * N.val := by
      simp only [Slice.length] at hb hsk ⊢; rw [hs]; omega
    let* ⟨ pk1, pk1_post, pk1_len ⟩ ← api_public_key_spec p hp sk1 pk hs1 hpk
    refine ⟨?_, fun _ => ⟨hs, ?_⟩, fun h => by simp at h⟩
    · simp only [true_iff]; simp only [Slice.length] at hb hsk ⊢; omega
    · rw [pk1_post, hs]
  · rename_i hok
    have hf : ok1 = false := by simpa using hok
    have hb : ¬ b.length = sk.length := by rw [h1] at hf; simpa using hf
    simp only [WP.spec_ok]
    refine ⟨?_, fun h => by simp at h, fun _ => by simp [h3 hf]⟩
    simp only [Bool.false_eq_true, false_iff]
    intro e; apply hb; simp only [Slice.length] at e hsk ⊢; omega

/-- **A private key from bytes, checked**: exactly the well-formed `4n`-byte
strings are accepted (`Spec.KeyOk`: the last block is the root that key
generation derives from the first three); the public key is then the one the
private key holds. Anything else is refused with the buffers untouched. -/
@[step]
theorem adapter_signing_key_from_checked_spec {N : Usize} {vsp : _root_.slhdsa.params.ValidSecurityParam (_root_.slhdsa.params.SecurityParam N)} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (b sk pk : Slice U8) (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    shake.adapter.signing_key_from_checked vsp p b sk pk ⦃ r =>
      (r.1 = true ↔ b.length = 4 * N.val ∧ Spec.KeyOk (params p) (bytes b.val)) ∧
      (r.1 = true → r.2.1.val = b.val ∧ bytes r.2.2.val = Spec.skPk (paramsS p) (bytes b.val)) ∧
      (r.1 = false → r.2.1 = sk ∧ r.2.2 = pk) ⦄ := by
  unfold shake.adapter.signing_key_from_checked adapter.signing_key_from_checked_with
  have hN := hp.le32
  have hv : (params p).Valid := by
    have h := hp.valid
    exact ⟨h.n_cases, h.lgw_eq, h.d_ge, h.d_le, h.hp_pos, h.hp_le, h.h_eq, h.tree_le, h.a_pos, h.a_le,
      h.k_pos, h.k_le, h.m_eq⟩
  let* ⟨ i1, i1_post ⟩ ← Usize.mul_spec
  let* ⟨ i4, i4_post ⟩ ← Usize.mul_spec
  have hn : (N != p.n) = false := by simp [hp.n_eq]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : b.length = 4 * N.val
  swap
  · have : (Slice.len b != i1) = true := by simp [len_eq_iff, hb, i1_post]
    simp [this, hb]
  have e1 : (Slice.len b != i1) = false := by simp [len_eq_iff, hb, i1_post]
  have e2 : (Slice.len sk != i1) = false := by simp [len_eq_iff, hsk, i1_post]
  have e3 : (Slice.len pk != i4) = false := by simp [len_eq_iff, hpk, i4_post]
  simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte]
  let* ⟨ a, a_post ⟩ ← block_spec
  let* ⟨ b', b'_post ⟩ ← block_spec
  let* ⟨ c, c_post ⟩ ← block_spec
  step as ⟨ s, tsb, s_post, tsb_post ⟩
  have hsl : s.val.length = 128 := by simp [s_post]
  step with slice_get_mut_range_spec s 0#usize i1 (by rw [UScalar.le_equiv]; simp)
    (by simp only [Slice.length, hsl, i1_post]; omega) as ⟨ o, back, o_post, back_post ⟩
  subst o_post
  simp only [core.option.Option.expect_mut, bind_ok]
  step as ⟨ t, tsb1, t_post, tsb1_post ⟩
  have htl : t.val.length = 64 := by simp [t_post]
  step with slice_get_mut_range_spec t 0#usize i4 (by rw [UScalar.le_equiv]; simp)
    (by simp only [Slice.length, htl, i4_post]; omega) as ⟨ o1, back1, o1_post, back1_post ⟩
  subst o1_post
  simp only [core.option.Option.expect_mut, bind_ok]
  let* ⟨ s3, s4, kg, s3_len, s4_len ⟩ ← shake_inst_slh_keygen_internal_spec p hp a b' c
  all_goals try (simp [Slice.length, hsl, htl, i1_post, i4_post]; omega; done)
  have hbk := back_post s3 (by rw [s3_len, i1_post]; rfl)
  have hbk1 := back1_post s4 (by rw [s4_len, i4_post]; rfl)
  simp only [hbk, hbk1]
  let* ⟨ s5a, s5a_post ⟩ ← Array.to_slice.step_spec
  step with slice_get_range_spec s5a 0#usize i1 (by rw [UScalar.le_equiv]; simp)
    (by simp [Slice.length, s5a_post, i1_post]; omega) as ⟨ o5, ho5 ⟩
  step with option_expect_slice_spec _ _ ho5 as ⟨ s5, s5_post, _ ⟩
  have hs5 : s5.val = s3.val := by
    simp only [Slice.length] at s3_len
    have hs5_eq : s5.val = s5a.val.slice 0 i1.val := by simp [s5_post]
    rw [hs5_eq, s5a_post, Array.val_to_slice, tsb_post, Array.from_slice_val _ _ (by simp [s_post])]
    simp only [Slice.from_val, Nat.zero_add]
    exact slhdsa.slice_setSlice_zero _ _ _ (by rw [s3_len, i1_post]) (by rw [hsl, i1_post]; omega)
  let* ⟨ ok1, ok1_post ⟩ ← enc_secret_keys_equal_spec s5 b
    (by simp only [Slice.length] at s3_len hb ⊢; rw [hs5]; omega)
  let* ⟨ _sk2z, _ ⟩ ← Array.Insts.ZeroizeZeroize.zeroize_u8_spec
  have hbN : (bytes b.val).length = 4 * (paramsS p).n := by rw [bytes_length, hp.n]; exact hb
  have hblk : bytes a.val = Spec.block (paramsS p) (bytes b.val) 0 ∧
      bytes b'.val = Spec.block (paramsS p) (bytes b.val) 1 ∧
      bytes c.val = Spec.block (paramsS p) (bytes b.val) 2 :=
    ⟨bytes_block_N p hp b a 0 a_post, bytes_block_N p hp b b' 1 b'_post,
      bytes_block_N p hp b c 2 c_post⟩
  have kg1 : bytes s3.val = (Spec.slhKeygenInternal (params p) (Spec.block (paramsS p) (bytes b.val) 0)
      (Spec.block (paramsS p) (bytes b.val) 1) (Spec.block (paramsS p) (bytes b.val) 2)).1 := by
    rw [← hblk.1, ← hblk.2.1, ← hblk.2.2, ← kg]
  have kg2 : bytes s4.val = (Spec.slhKeygenInternal (params p) (Spec.block (paramsS p) (bytes b.val) 0)
      (Spec.block (paramsS p) (bytes b.val) 1) (Spec.block (paramsS p) (bytes b.val) 2)).2 := by
    rw [← hblk.1, ← hblk.2.1, ← hblk.2.2, ← kg]
  have kb := Spec.keygen_blocks_iff (params p) hv _ hbN
  rw [show Spec.block (params p) = Spec.block (paramsS p) from rfl] at kb
  have hiff : ok1 = true ↔ Spec.KeyOk (params p) (bytes b.val) := by
    rw [← kb, ← kg1, ok1_post, decide_eq_true_iff, hs5]
    exact ⟨fun h => by rw [h], fun h => (bytes_inj _ _).1 h⟩
  split
  · rename_i hok
    have hk := hiff.1 hok
    have hl1 : sk.length = b.length := by rw [hsk, hb]
    let* ⟨ sk1, sk1_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
    let* ⟨ s6a, s6a_post ⟩ ← Array.to_slice.step_spec
    step with slice_get_range_spec s6a 0#usize i4 (by rw [UScalar.le_equiv]; simp)
      (by simp [Slice.length, s6a_post, i4_post]; omega) as ⟨ o6, ho6 ⟩
    step with option_expect_slice_spec _ _ ho6 as ⟨ s6, s6_post, _ ⟩
    have hs6_eq : s6.val = s6a.val.slice 0 i4.val := by simp [s6_post]
    have hs6l : s6.length = pk.length := by
      simp only [Slice.length, hs6_eq, s6a_post, Array.val_to_slice, List.slice, List.length_take,
        List.length_drop, Array.length]
      simp only [Slice.length] at hpk; rw [hpk, i4_post]; simp; omega
    let* ⟨ pk1, pk1_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
    refine ⟨⟨fun _ => ⟨hb, hk⟩, fun _ => trivial⟩, fun _ => ⟨by rw [sk1_post], ?_⟩, fun h => nomatch h⟩
    have hkg := Spec.keygen_keyOk (params p) hv (Spec.block (paramsS p) (bytes b.val) 0)
      (Spec.block (paramsS p) (bytes b.val) 1) (Spec.block (paramsS p) (bytes b.val) 2)
      (slhdsa.blk_len _ _ _ (by omega)) (slhdsa.blk_len _ _ _ (by omega)) (slhdsa.blk_len _ _ _ (by omega))
    rw [kb.2 hk] at hkg
    change _ ∧ _ = Spec.skPk (paramsS p) _ at hkg
    rw [← hkg.2, ← kg2, pk1_post, hs6_eq, s6a_post, Array.val_to_slice, tsb1_post,
      Array.from_slice_val _ _ (by simp [t_post])]
    congr 1
    simp only [Slice.length] at s4_len
    simp only [Slice.from_val, Nat.zero_add]
    exact slhdsa.slice_setSlice_zero _ _ _ (by rw [s4_len, i4_post]) (by rw [htl, i4_post]; omega)
  · rename_i hok
    have hk : ¬ Spec.KeyOk (params p) (bytes b.val) := fun h => hok (hiff.2 h)
    simp [hk]

/-- **A public key from bytes**: exactly the `2n`-byte strings. -/
@[step]
theorem adapter_public_key_from_spec (b pk : Slice U8) :
    adapter.public_key_from b pk ⦃ r =>
      r.1 = decide (b.length = pk.length) ∧ (r.1 = true → r.2.val = b.val) ∧ (r.1 = false → r.2 = pk) ⦄ := by
  unfold adapter.public_key_from
  exact enc_public_key_from_spec b pk

/-- **A signature from bytes**: exactly the strings of the length of Table 2. -/
@[step]
theorem adapter_signature_from_spec (p : _root_.slhdsa.params.Params) (hv : (paramsS p).Valid) (b sig : Slice U8)
    (hsig : sig.length = (paramsS p).sigBytes) :
    adapter.signature_from p b sig ⦃ r =>
      (r.1 = true ↔ b.length = (paramsS p).sigBytes) ∧
      (r.1 = true → r.2.val = b.val) ∧ (r.1 = false → r.2 = sig) ⦄ := by
  unfold adapter.signature_from
  let* ⟨ ok1, ok1_post ⟩ ← enc_signature_len_ok_spec p hv b
  split
  · rename_i hok
    have hb : b.length = (paramsS p).sigBytes := by simpa [ok1_post] using hok
    have e : (Slice.len sig != Slice.len b) = false := by simp [len_eq_iff, hsig, hb]
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    step*
  · rename_i hok
    have hb : ¬ b.length = (paramsS p).sigBytes := by simpa [ok1_post] using hok
    simp [hb]

/-- **DER encoding into a buffer**: `prefix ‖ key` when the buffer has exactly
that length, and a refusal otherwise. -/
@[step]
theorem adapter_der_encode_into_spec («prefix» key out : Slice U8)
    (h : «prefix».length + key.length ≤ Usize.max) :
    adapter.der_encode_into «prefix» key out ⦃ r =>
      (r.1 = true ↔ out.length = «prefix».length + key.length) ∧
      (r.1 = true → r.2.val = «prefix».val ++ key.val) ∧ (r.1 = false → r.2 = out) ⦄ := by
  unfold adapter.der_encode_into
  let* ⟨ i3, i3_post ⟩ ← Usize.add_spec
  by_cases hl : out.length = «prefix».length + key.length
  · have e : (Slice.len out != i3) = false := by simp [len_eq_iff, hl, i3_post]
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    let* ⟨ r, r_post ⟩ ← enc_der_encode_spec «prefix» key out hl
    simp [hl, r_post]
  · have e : (Slice.len out != i3) = true := by simp [len_eq_iff, hl, i3_post]
    simp [e, hl]

/-- **Comparison of byte strings**: equality, strings of different lengths
included. -/
@[step]
theorem adapter_bytes_equal_spec (a b : Slice U8) :
    adapter.bytes_equal a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold adapter.bytes_equal
  by_cases hl : a.length = b.length
  · exact enc_secret_keys_equal_spec a b hl
  · unfold encoding.secret_keys_equal
    have : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply hl
      have := congrArg UScalar.val e; simpa [Slice.length] using this
    have hne : a.val ≠ b.val := fun e => hl (by simp [Slice.length, e])
    simp [this, hne]

end slhdsa.Shake
