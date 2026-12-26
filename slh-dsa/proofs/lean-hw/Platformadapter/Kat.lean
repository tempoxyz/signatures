import Platformadapter.KatProgram
import Facade.Keygen
import Facade.Verify
open Aeneas Aeneas.Std Result
open slhdsa (Room msgSlack bytes paramsS PN)
open slh_dsa

namespace slh_dsa.Kat

def Algorithms {P Sk Vk Sig Rand} (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (S : Spec.Params) : Prop :=
  (∀ (a b c : Slice U8), a.length=S.n → b.length=S.n → c.length=S.n →
    signing_key.SigningKey.slh_keygen_internal C a b c ⦃ out => keyBytes out = Spec.slhKeygenInternal S (bytes a.val) (bytes b.val) (bytes c.val) ⦄) ∧
  (∀ (key : slh_dsa.signing_key.SigningKey P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (parts : Slice (Slice U8)) (rnd : Option (Slice U8)), (∀ r ∈ rnd, r.length=S.n) →
    Room (parts.val.flatMap (·.val)).length (msgSlack S.n) →
    signing_key.SigningKey.slh_sign_internal C key parts rnd ⦃ out =>
      bytes out.bytes.val=Spec.slhSignInternal S (bytes (parts.val.flatMap (·.val))) (bytes key.bytes.val)
        ((rnd.map (fun r => bytes r.val)).getD (Spec.block S (bytes key.bytes.val) 2)) ⦄) ∧
  (∀ (key : slh_dsa.verifying_key.VerifyingKey P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (parts : Slice (Slice U8))
    (sig : signature_encoding.Signature P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand),
    Room (parts.val.flatMap (·.val)).length (msgSlack S.n) →
    verifying_key.VerifyingKey.slh_verify_internal C key parts sig ⦃ out =>
      out=if Spec.slhVerifyInternal S (bytes (parts.val.flatMap (·.val))) (bytes sig.bytes.val) (bytes key.bytes.val) then .Ok () else .Err () ⦄)

theorem kat_algorithms {P N Sk Vk Sig Rand}
    (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sklen : Sk.val=4*N.val) (vklen : Vk.val=2*N.val) (siglen : Sig.val=(paramsS p).sigBytes)
    (skBuf : C.SigningKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sk)
    (vkBuf : C.VerifyingKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Vk)
    (sigBuf : C.SignatureStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sig)
    (kg : C.keygen_seeds=_root_.slhdsa.adapter.keygen_seeds (N := N) ⟨{}⟩ p)
    (sg : ∀ m sk r dest, C.sign_internal m sk r dest=
      _root_.slhdsa.adapter.sign_internal_into (N := N) ⟨{}⟩ p m sk r dest)
    (vf : C.verify_internal=_root_.slhdsa.adapter.verify_internal (N := N) ⟨{}⟩ p) :
    Algorithms C (paramsS p) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c ha hb hc
    unfold signing_key.SigningKey.slh_keygen_internal
    rw [skBuf, vkBuf, kg]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed, ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,
      Array.to_slice_mut, bind_ok, uncurry]
    obtain ⟨⟨ok1, sk, vk⟩, hgen, hok, hbytes⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.adapter_keygen_seeds_spec (vsp := ⟨{}⟩) p hp a b c
        (Array.repeat Sk 0#u8).to_slice (Array.repeat Vk 0#u8).to_slice
        (ha.trans hp.n) (hb.trans hp.n) (hc.trans hp.n)
        (by simpa [Slice.length] using sklen) (by simpa [Slice.length] using vklen))
    rw [hgen]
    simp only at hok hbytes
    subst hok
    have lengths := congrArg (fun (x : Spec.Bytes × Spec.Bytes) => (x.1.length, x.2.length)) hbytes
    simp only [Spec.slhKeygenInternal, List.length_append, Spec.xmssNode_length _ hp.valid,
      _root_.slhdsa.bytes_length, Prod.mk.injEq] at lengths
    have hn : (paramsS p).n = N.val := hp.n
    have la : a.val.length = N.val := ha.trans hp.n
    have lb : b.val.length = N.val := hb.trans hp.n
    have lc : c.val.length = N.val := hc.trans hp.n
    have h1 : sk.val.length = Sk.val := by omega
    have h2 : vk.val.length = Vk.val := by omega
    simpa only [massert, ↓reduceIte, bind_ok, uncurry, WP.spec_ok, keyBytes, Array.from_slice_val _ _ h1,
      Array.from_slice_val _ _ h2] using hbytes
  · intro sk parts rnd valid room
    unfold signing_key.SigningKey.slh_sign_internal
    rw [skBuf,sigBuf]
    have fits := room.1
    obtain ⟨m,join,mval⟩ := _root_.slhdsa.spec_imp_exists (multipart.join_spec parts (by omega))
    rw [join]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed,ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,
      ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,Array.to_slice_mut,bind_ok,uncurry,sg]
    have validRnd : ∀ r ∈ rnd, r.length = N.val := fun r hr => (valid r hr).trans hp.n
    obtain ⟨⟨ok1, out⟩, eq, hok, data⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.adapter_sign_internal_into_spec (vsp := ⟨{}⟩) p hp m.deref
      sk.bytes.to_slice rnd (Array.repeat Sig 0#u8).to_slice
      (by simpa [Slice.length] using sklen) (by simpa [Slice.length] using siglen) validRnd
      (by simpa only [Slice.length,_root_.slhdsa.vec_deref_val,mval,hp.n] using room))
    rw [eq]
    simp only at hok data
    subst hok
    simp only [_root_.slhdsa.vec_deref_val,Array.val_to_slice,mval] at data
    have sized := congrArg List.length data
    rw [_root_.slhdsa.bytes_length,Spec.slhSignInternal_length _ hp.valid,←siglen] at sized
    have hv : ((Array.repeat Sig 0#u8).from_slice out).val = out.val :=
      Array.from_slice_val _ _ (by simpa [Slice.length] using sized)
    simp only [massert, bind_ok]
    cases rnd <;> simp [_root_.slhdsa.randS, hv, data]
  · intro pk parts sig room
    unfold verifying_key.VerifyingKey.slh_verify_internal
    have fits := room.1
    obtain ⟨m,join,mval⟩ := _root_.slhdsa.spec_imp_exists (multipart.join_spec parts (by omega))
    rw [join,vkBuf,sigBuf]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,bind_ok,vf]
    obtain ⟨b,eq,correct⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.adapter_verify_internal_spec (vsp := ⟨{}⟩) p hp m.deref
      sig.bytes.to_slice pk.bytes.to_slice
      (by simpa only [Slice.length,_root_.slhdsa.vec_deref_val,mval,hp.n] using room))
    have pklen : pk.bytes.to_slice.length = 2 * N.val := by simpa [Slice.length] using vklen
    simp only [pklen, decide_true, Bool.true_and, _root_.slhdsa.vec_deref_val, Array.val_to_slice, mval] at correct
    rw [eq, ←correct]
    cases b <;> simp [core.bool.Bool.then_some, signature.error.Error.new,Std.core.option.Option.ok_or]
end slh_dsa.Kat
