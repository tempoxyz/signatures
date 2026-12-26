import Facade.Funs
open Aeneas Aeneas.Std Result
open slh_dsa
namespace slh_dsa.Kat
/-- [slh_dsa::signing_key::{slh_dsa::signing_key::SigningKey<P, Clause0_Clause0_Sk, Clause0_Clause1_Vk, Clause0_Clause2_Sig, Clause0_Clause3_Rand>}::slh_keygen_internal]:
    Source: 'src/signing_key.rs', lines 152:4-163:5
    Visibility: public -/
def signing_key.SigningKey.slh_keygen_internal
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) (sk_seed : Slice Std.U8)
  (sk_prf : Slice Std.U8) (pk_seed : Slice Std.U8) :
  Result (signing_key.SigningKey P Clause0_Clause0_Sk Clause0_Clause1_Vk
    Clause0_Clause2_Sig Clause0_Clause3_Rand)
  := do
  let t ← paramsCoreInst.SigningKeyStorageInst.BufferInst.zeroed
  let pk ← paramsCoreInst.VerifyingKeyStorageInst.BufferInst.zeroed
  let (s, as_mut_slice_back) ←
    paramsCoreInst.SigningKeyStorageInst.BufferInst.as_mut_slice t
  let (s1, as_mut_slice_back1) ←
    paramsCoreInst.VerifyingKeyStorageInst.BufferInst.as_mut_slice pk
  let (b, s2, s3) ← paramsCoreInst.keygen_seeds sk_seed sk_prf pk_seed s s1
  massert b
  let bytes := as_mut_slice_back s2
  let pk1 := as_mut_slice_back1 s3
  ok { bytes, verifying_key := { bytes := pk1 } }

/-- [slh_dsa::signing_key::{slh_dsa::signing_key::SigningKey<P, Clause0_Clause0_Sk, Clause0_Clause1_Vk, Clause0_Clause2_Sig, Clause0_Clause3_Rand>}::slh_sign_internal]:
    Source: 'src/signing_key.rs', lines 174:4-182:5
    Visibility: public -/
def signing_key.SigningKey.slh_sign_internal
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (self : signing_key.SigningKey P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) (msg : Slice (Slice Std.U8))
  (opt_rand : Option (Slice Std.U8)) :
  Result (signature_encoding.Signature P Clause0_Clause0_Sk Clause0_Clause1_Vk
    Clause0_Clause2_Sig Clause0_Clause3_Rand)
  := do
  let m ← multipart.join msg
  let sig ← paramsCoreInst.SignatureStorageInst.BufferInst.zeroed
  let s := alloc.vec.Vec.deref m
  let s1 ←
    paramsCoreInst.SigningKeyStorageInst.BufferInst.as_slice self.bytes
  let (s2, as_mut_slice_back) ←
    paramsCoreInst.SignatureStorageInst.BufferInst.as_mut_slice sig
  let (b, s3) ← paramsCoreInst.sign_internal s s1 opt_rand s2
  massert b
  let sig1 := as_mut_slice_back s3
  ok { bytes := sig1 }

/-- [slh_dsa::verifying_key::{slh_dsa::verifying_key::VerifyingKey<P, Clause0_Clause0_Sk, Clause0_Clause1_Vk, Clause0_Clause2_Sig, Clause0_Clause3_Rand>}::slh_verify_internal]:
    Source: 'src/verifying_key.rs', lines 55:4-64:5
    Visibility: public -/
def verifying_key.VerifyingKey.slh_verify_internal
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (self : verifying_key.VerifyingKey P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) (msg : Slice (Slice Std.U8))
  (sig : signature_encoding.Signature P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) :
  Result (core.result.Result Unit signature.error.Error)
  := do
  let m ← multipart.join msg
  let s := alloc.vec.Vec.deref m
  let s1 ← paramsCoreInst.SignatureStorageInst.BufferInst.as_slice sig.bytes
  let s2 ←
    paramsCoreInst.VerifyingKeyStorageInst.BufferInst.as_slice self.bytes
  let b ← paramsCoreInst.verify_internal s s1 s2
  let o ← core.bool.Bool.then_some b ()
  let e ← signature.error.Error.new
  core.option.Option.ok_or o e

end slh_dsa.Kat
