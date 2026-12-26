import Facade.Suite
import Facade.Sign
open Aeneas Aeneas.Std Result
open slhdsa (bytes paramsS PN)

namespace slh_dsa

/-- Private and public key bytes visible after key generation. -/
def keyBytes {P Sig Rand : Type} {Sk Vk : Usize}
    (k : signing_key.SigningKey P (Array U8 Sk) (Array U8 Vk) Sig Rand) :=
  (bytes k.bytes.val, bytes k.verifying_key.bytes.val)

theorem seeded_spec (family : Spec.HashFamily) {P Sig : Type} {Sk Vk N : Usize}
    (C : params.Core P (Array U8 Sk) (Array U8 Vk) Sig (Array U8 N))
    (p : _root_.slhdsa.params.Params) (hp : PN p N) (hsk : Sk.val = 4 * N.val) (hvk : Vk.val = 2 * N.val)
    (storeSk : C.SigningKeyStorageInst.BufferInst = ArrayU8N.Insts.Slh_dsaParamsBuffer Sk)
    (storeVk : C.VerifyingKeyStorageInst.BufferInst = ArrayU8N.Insts.Slh_dsaParamsBuffer Vk)
    (storeRand : C.RandomizerStorageInst.BufferInst = ArrayU8N.Insts.Slh_dsaParamsBuffer N)
    (dispatch : C.keygen_seeds = _root_.slhdsa.Suite.keygen_seeds family (N := N) ⟨{}⟩ p)
    (a b c : Array U8 N) :
    signing_key.SigningKey.from_seeds C a b c ⦃ key =>
      keyBytes key = Spec.slhKeygenInternal (_root_.slhdsa.Suite.view family p) (bytes a.val) (bytes b.val) (bytes c.val) ⦄ := by
  unfold signing_key.SigningKey.from_seeds
  rw [storeSk, storeVk, storeRand, dispatch]
  simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed, ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,
    ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice, Array.to_slice_mut, bind_ok, uncurry]
  obtain ⟨⟨ok1, sk, vk⟩, hgen, hok, hbytes⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.Suite.adapter_keygen_seeds_spec family (vsp := ⟨{}⟩) p hp a.to_slice b.to_slice c.to_slice
      (Array.repeat Sk 0#u8).to_slice (Array.repeat Vk 0#u8).to_slice
      (by simp [Slice.length]) (by simp [Slice.length]) (by simp [Slice.length])
      (by simpa [Slice.length] using hsk) (by simpa [Slice.length] using hvk))
  rw [hgen]
  simp only at hok hbytes
  subst hok
  simp only [Array.val_to_slice] at hbytes
  have lengths := congrArg (fun (x : Spec.Bytes × Spec.Bytes) => (x.1.length, x.2.length)) hbytes
  simp only [Spec.slhKeygenInternal, List.length_append, Spec.xmssNode_length _ (_root_.slhdsa.Suite.valid family hp),
    _root_.slhdsa.bytes_length, Prod.mk.injEq, Array.length] at lengths
  have hn : (_root_.slhdsa.Suite.view family p).n = N.val := hp.n
  have la : a.val.length = N.val := a.property
  have lb : b.val.length = N.val := b.property
  have lc : c.val.length = N.val := c.property
  have h1 : sk.val.length = Sk.val := by omega
  have h2 : vk.val.length = Vk.val := by omega
  simpa only [massert, ↓reduceIte, bind_ok, uncurry, WP.spec_ok, keyBytes, Array.from_slice_val _ _ h1,
    Array.from_slice_val _ _ h2] using hbytes

theorem wipe_slice_returns (s : Slice U8) :
    ∃ t, Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s = ok t := by
  simp [Slice.Insts.ZeroizeZeroize.zeroize]

/-- The RNG is a parameter of the theorem. Each draw returns the next state and
the bytes it supplied. Only the three n-byte calls in Algorithm 21 are needed. -/
private theorem new_spec (family : Spec.HashFamily) {P R E Sig : Type} {Sk Vk N : Usize}
    (C : params.Core P (Array U8 Sk) (Array U8 Vk) Sig (Array U8 N)) (p : _root_.slhdsa.params.Params)
    (hp : PN p N) (storeRand : C.RandomizerStorageInst.BufferInst = ArrayU8N.Insts.Slh_dsaParamsBuffer N)
    (seeded : ∀ a b c : Array U8 N,
      signing_key.SigningKey.from_seeds C a b c ⦃ key =>
        keyBytes key = Spec.slhKeygenInternal (_root_.slhdsa.Suite.view family p) (bytes a.val) (bytes b.val) (bytes c.val) ⦄)
    (rng : rand_core.CryptoRng R E) (r0 r1 r2 r3 : R) (a b c : Slice U8)
    (ha : a.length = N.val) (hb : b.length = N.val) (hc : c.length = N.val)
    (draw1 : ∀ buf : Slice U8, buf.val = List.replicate N.val 0#u8 → rng.RngInst.fill_bytes r0 buf = ok (r1, a))
    (draw2 : ∀ buf : Slice U8, buf.val = List.replicate N.val 0#u8 → rng.RngInst.fill_bytes r1 buf = ok (r2, b))
    (draw3 : ∀ buf : Slice U8, buf.val = List.replicate N.val 0#u8 → rng.RngInst.fill_bytes r2 buf = ok (r3, c)) :
    signing_key.SigningKey.new C rng r0 ⦃ result =>
      keyBytes result.1 = Spec.slhKeygenInternal (_root_.slhdsa.Suite.view family p) (bytes a.val) (bytes b.val) (bytes c.val) ∧ result.2 = r3 ⦄ := by
  unfold signing_key.SigningKey.new
  rw [storeRand]
  simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed, ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,
    Array.to_slice_mut, bind_ok, uncurry]
  have initial : (Array.repeat N 0#u8).to_slice.val = List.replicate N.val 0#u8 := by
    simp [Array.val_to_slice, Array.repeat_val]
  rw [draw1 _ initial]
  simp only [bind_ok, uncurry]
  rw [draw2 _ initial]
  simp only [bind_ok, uncurry]
  rw [draw3 _ initial]
  simp only [bind_ok, uncurry]
  obtain ⟨key, hkey, out⟩ := _root_.slhdsa.spec_imp_exists (seeded
    (Array.from_slice (Array.repeat N 0#u8) a) (Array.from_slice (Array.repeat N 0#u8) b)
    (Array.from_slice (Array.repeat N 0#u8) c))
  rw [hkey]
  simp only [bind_ok, uncurry]
  obtain ⟨t1, h1⟩ := wipe_slice_returns (Array.from_slice (Array.repeat N 0#u8) a).to_slice
  obtain ⟨t2, h2⟩ := wipe_slice_returns (Array.from_slice (Array.repeat N 0#u8) b).to_slice
  obtain ⟨t3, h3⟩ := wipe_slice_returns (Array.from_slice (Array.repeat N 0#u8) c).to_slice
  simp only [h1, h2, h3, bind_ok, WP.spec_ok]
  refine ⟨?_, by simp⟩
  rw [out, Array.from_slice_val _ _ ha, Array.from_slice_val _ _ hb, Array.from_slice_val _ _ hc]

/-- The public constructor refines FIPS 205 seeded key generation under the
observed RNG draws. The RNG implementation supplies both bytes and next state. -/
def KeygenCorrect {P Sig Rand : Type} {Sk Vk : Usize}
    (C : params.Core P (Array U8 Sk) (Array U8 Vk) Sig Rand) (p : Spec.Params) : Prop :=
  ∀ {R E : Type} (rng : rand_core.CryptoRng R E) (r0 r1 r2 r3 : R) (a b c : Slice U8),
    a.length = p.n → b.length = p.n → c.length = p.n →
    (∀ buf : Slice U8, buf.val = List.replicate p.n 0#u8 → rng.RngInst.fill_bytes r0 buf = ok (r1, a)) →
    (∀ buf : Slice U8, buf.val = List.replicate p.n 0#u8 → rng.RngInst.fill_bytes r1 buf = ok (r2, b)) →
    (∀ buf : Slice U8, buf.val = List.replicate p.n 0#u8 → rng.RngInst.fill_bytes r2 buf = ok (r3, c)) →
    signing_key.SigningKey.new C rng r0 ⦃ result =>
      keyBytes result.1 = Spec.slhKeygenInternal p (bytes a.val) (bytes b.val) (bytes c.val) ∧ result.2 = r3 ⦄

theorem sha2_128s_new : KeygenCorrect
    params.Sha2_128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816 Spec.sha2_128s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_128s.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_128s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_128s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816.keygen_seeds, slhdsa.sets.sha2_128s.params.PARAMS, bind_ok]
#print axioms sha2_128s_new

theorem sha2_128f_new : KeygenCorrect
    params.Sha2_128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816 Spec.sha2_128f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_128f.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_128f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_128f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816.keygen_seeds, slhdsa.sets.sha2_128f.params.PARAMS, bind_ok]
#print axioms sha2_128f_new

theorem sha2_192s_new : KeygenCorrect
    params.Sha2_192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824 Spec.sha2_192s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_192s.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_192s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_192s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824.keygen_seeds, slhdsa.sets.sha2_192s.params.PARAMS, bind_ok]
#print axioms sha2_192s_new

theorem sha2_192f_new : KeygenCorrect
    params.Sha2_192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824 Spec.sha2_192f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_192f.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_192f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_192f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824.keygen_seeds, slhdsa.sets.sha2_192f.params.PARAMS, bind_ok]
#print axioms sha2_192f_new

theorem sha2_256s_new : KeygenCorrect
    params.Sha2_256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832 Spec.sha2_256s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_256s.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_256s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_256s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832.keygen_seeds, slhdsa.sets.sha2_256s.params.PARAMS, bind_ok]
#print axioms sha2_256s_new

theorem sha2_256f_new : KeygenCorrect
    params.Sha2_256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832 Spec.sha2_256f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.sha2_256f.hP]
  apply new_spec .sha2 _ _ _root_.slhdsa.sha2_256f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .sha2 _ _ _root_.slhdsa.sha2_256f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Sha2_256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832.keygen_seeds, slhdsa.sets.sha2_256f.params.PARAMS, bind_ok]
#print axioms sha2_256f_new

theorem shake_128s_new : KeygenCorrect
    params.Shake128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816 Spec.shake_128s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_128s.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_128s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_128s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816.keygen_seeds, slhdsa.sets.shake_128s.params.PARAMS, bind_ok]
#print axioms shake_128s_new

theorem shake_128f_new : KeygenCorrect
    params.Shake128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816 Spec.shake_128f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_128f.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_128f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_128f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816.keygen_seeds, slhdsa.sets.shake_128f.params.PARAMS, bind_ok]
#print axioms shake_128f_new

theorem shake_192s_new : KeygenCorrect
    params.Shake192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824 Spec.shake_192s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_192s.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_192s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_192s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824.keygen_seeds, slhdsa.sets.shake_192s.params.PARAMS, bind_ok]
#print axioms shake_192s_new

theorem shake_192f_new : KeygenCorrect
    params.Shake192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824 Spec.shake_192f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_192f.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_192f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_192f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824.keygen_seeds, slhdsa.sets.shake_192f.params.PARAMS, bind_ok]
#print axioms shake_192f_new

theorem shake_256s_new : KeygenCorrect
    params.Shake256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832 Spec.shake_256s := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_256s.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_256s.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_256s.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832.keygen_seeds, slhdsa.sets.shake_256s.params.PARAMS, bind_ok]
#print axioms shake_256s_new

theorem shake_256f_new : KeygenCorrect
    params.Shake256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832 Spec.shake_256f := by
  intro R E rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  rw [← _root_.slhdsa.shake_256f.hP]
  apply new_spec .shake _ _ _root_.slhdsa.shake_256f.pn rfl _ rng r0 r1 r2 r3 a b c ha hb hc d1 d2 d3
  · apply seeded_spec .shake _ _ _root_.slhdsa.shake_256f.pn (by decide) (by decide) rfl rfl rfl
    funext a b c sk pk
    simp only [params.Shake256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832.keygen_seeds, slhdsa.sets.shake_256f.params.PARAMS, bind_ok]
#print axioms shake_256f_new

end slh_dsa
