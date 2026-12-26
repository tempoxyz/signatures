import Facade.Keygen

open Aeneas Aeneas.Std Result
open slhdsa (bytes Room)
namespace slh_dsa

/-- A successful draw supplies the FIPS 205 randomizer. A failed draw yields a
signature error, and both branches return the state reached by the RNG call. -/
def RandomizedSignCorrect {P Vk Rand : Type} {Sk Sig : Usize}
    (C : params.Core P (Array U8 Sk) Vk (Array U8 Sig) Rand) (p : Spec.Params) (slack : Nat) : Prop :=
  ∀ {R E : Type} (rng : rand_core.TryCryptoRng R E) (r0 r1 : R)
    (status : Std.core.result.Result Unit E) (written : Slice U8)
    (sk : signing_key.SigningKey P (Array U8 Sk) Vk (Array U8 Sig) Rand) (m : Slice U8),
    Room m.length slack → written.length = p.n →
    (∀ buf : Slice U8, buf.val = List.replicate p.n 0#u8 →
      rng.TryRngInst.try_fill_bytes r0 buf = ok (status, r1, written)) →
    signing_key.SigningKey.Insts.SignatureSignerRandomizedSignerSignature.try_sign_with_rng
      C rng sk r0 m ⦃ result => result.2 = r1 ∧ signatureBytes result.1 =
        match status with
        | .Err _ => none
        | .Ok _ => Spec.slhSign p (bytes m.val) [] (bytes sk.bytes.val) (bytes written.val) ⦄

private theorem randomized_spec {P Vk : Type} {Sk Sig N : Usize}
    (C : params.Core P (Array U8 Sk) Vk (Array U8 Sig) (Array U8 N)) (p : Spec.Params) (slack : Nat)
    (storeRand : C.RandomizerStorageInst.BufferInst = ArrayU8N.Insts.Slh_dsaParamsBuffer N)
    (hn : N.val = p.n)
    (signs : ∀ sk m (w : Slice U8), w.length = p.n → Room m.length slack →
      signing_key.SigningKey.try_sign_with_context C sk m (Array.to_slice (Std.Array.empty U8)) (some w)
        ⦃ ret => signatureBytes ret = Spec.slhSign p (bytes m.val) [] (bytes sk.bytes.val) (bytes w.val) ⦄) :
    RandomizedSignCorrect C p slack := by
  intro R E rng r0 r1 status written sk m hm hw draw
  unfold signing_key.SigningKey.Insts.SignatureSignerRandomizedSignerSignature.try_sign_with_rng
    signing_key.SigningKey.Insts.SignatureSignerRandomizedMultipartSignerSignature.try_multipart_sign_with_rng
    signing_key.SigningKey.raw_try_sign_with_rng
  rw [storeRand]
  simp only [lift, ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed, ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,
    Array.to_slice_mut, bind_ok, uncurry]
  have initial : (Array.repeat N 0#u8).to_slice.val = List.replicate p.n 0#u8 := by
    simp [Array.val_to_slice, Array.repeat_val, hn]
  unfold signing_key.SigningKey.sign_with_rng_buffer
  rw [draw _ initial]
  simp only [bind_ok, uncurry]
  cases status with
  | Err err =>
    simp only [signature.error.Error.new, bind_ok, uncurry]
    obtain ⟨t, ht⟩ := wipe_slice_returns (Array.from_slice (Array.repeat N 0#u8) written).to_slice
    simp [ht, signatureBytes]
  | Ok u =>
    obtain ⟨sig, hs, hout⟩ := _root_.slhdsa.spec_imp_exists (signs sk m written hw hm)
    unfold signing_key.SigningKey.try_sign_with_context at hs
    simp only [lift, bind_ok] at hs
    rw [hs]
    simp only [bind_ok, uncurry]
    obtain ⟨t, ht⟩ := wipe_slice_returns (Array.from_slice (Array.repeat N 0#u8) written).to_slice
    simpa [ht] using hout

theorem sha2_128s_randomized_sign : RandomizedSignCorrect
    params.Sha2_128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816 Spec.sha2_128s 409 := by
  apply randomized_spec (N := 16#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_128s_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_128s] using hw) hm
#print axioms sha2_128s_randomized_sign

theorem sha2_128f_randomized_sign : RandomizedSignCorrect
    params.Sha2_128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816 Spec.sha2_128f 409 := by
  apply randomized_spec (N := 16#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_128f_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_128f] using hw) hm
#print axioms sha2_128f_randomized_sign

theorem sha2_192s_randomized_sign : RandomizedSignCorrect
    params.Sha2_192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824 Spec.sha2_192s 561 := by
  apply randomized_spec (N := 24#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_192s_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_192s] using hw) hm
#print axioms sha2_192s_randomized_sign

theorem sha2_192f_randomized_sign : RandomizedSignCorrect
    params.Sha2_192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824 Spec.sha2_192f 561 := by
  apply randomized_spec (N := 24#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_192f_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_192f] using hw) hm
#print axioms sha2_192f_randomized_sign

theorem sha2_256s_randomized_sign : RandomizedSignCorrect
    params.Sha2_256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832 Spec.sha2_256s 561 := by
  apply randomized_spec (N := 32#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_256s_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_256s] using hw) hm
#print axioms sha2_256s_randomized_sign

theorem sha2_256f_randomized_sign : RandomizedSignCorrect
    params.Sha2_256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832 Spec.sha2_256f 561 := by
  apply randomized_spec (N := 32#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact sha2_256f_sign_with_context sk m _ (some w) (by simpa [Spec.sha2_256f] using hw) hm
#print axioms sha2_256f_randomized_sign

theorem shake_128s_randomized_sign : RandomizedSignCorrect
    params.Shake128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816 Spec.shake_128s 409 := by
  apply randomized_spec (N := 16#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_128s_sign_with_context sk m _ (some w) (by simpa [Spec.shake_128s, Spec.sha2_128s] using hw) hm
#print axioms shake_128s_randomized_sign

theorem shake_128f_randomized_sign : RandomizedSignCorrect
    params.Shake128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816 Spec.shake_128f 409 := by
  apply randomized_spec (N := 16#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_128f_sign_with_context sk m _ (some w) (by simpa [Spec.shake_128f, Spec.sha2_128f] using hw) hm
#print axioms shake_128f_randomized_sign

theorem shake_192s_randomized_sign : RandomizedSignCorrect
    params.Shake192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824 Spec.shake_192s 561 := by
  apply randomized_spec (N := 24#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_192s_sign_with_context sk m _ (some w) (by simpa [Spec.shake_192s, Spec.sha2_192s] using hw) hm
#print axioms shake_192s_randomized_sign

theorem shake_192f_randomized_sign : RandomizedSignCorrect
    params.Shake192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824 Spec.shake_192f 561 := by
  apply randomized_spec (N := 24#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_192f_sign_with_context sk m _ (some w) (by simpa [Spec.shake_192f, Spec.sha2_192f] using hw) hm
#print axioms shake_192f_randomized_sign

theorem shake_256s_randomized_sign : RandomizedSignCorrect
    params.Shake256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832 Spec.shake_256s 561 := by
  apply randomized_spec (N := 32#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_256s_sign_with_context sk m _ (some w) (by simpa [Spec.shake_256s, Spec.sha2_256s] using hw) hm
#print axioms shake_256s_randomized_sign

theorem shake_256f_randomized_sign : RandomizedSignCorrect
    params.Shake256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832 Spec.shake_256f 561 := by
  apply randomized_spec (N := 32#usize) _ _ _ rfl (by decide)
  · intro sk m w hw hm
    exact shake_256f_sign_with_context sk m _ (some w) (by simpa [Spec.shake_256f, Spec.sha2_256f] using hw) hm
#print axioms shake_256f_randomized_sign

end slh_dsa
