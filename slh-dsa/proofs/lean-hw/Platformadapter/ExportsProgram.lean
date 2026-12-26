import Facade.Funs
open Aeneas Aeneas.Std Result
open slh_dsa
namespace slh_dsa.PlatformExports

/-- Interface to the external DER document constructors. Their argument, return
value and error conversion remain observable for every possible implementation. -/
class Documents where
  Public : Type
  Secret : Type
  DecodeError : Type
  PkcsError : Type
  SpkiError : Type
  secret : Slice U8 → Result (core.result.Result Secret DecodeError)
  publicDoc : Slice U8 → Result (core.result.Result Public DecodeError)
  pkcsError : DecodeError → Result PkcsError
  spkiError : DecodeError → Result SpkiError
  kindError : _root_.slh_dsa.der.error.ErrorKind → Result DecodeError

variable [doc : Documents]
abbrev der.document.Document := doc.Public
abbrev der.document.SecretDocument := doc.Secret
abbrev der.error.Error := doc.DecodeError
abbrev pkcs8.error.Error := doc.PkcsError
abbrev spki.error.Error := doc.SpkiError
abbrev der.document.Document.Insts.CoreConvertTryFromShared0SliceU8Error.try_from := doc.publicDoc
abbrev der.document.SecretDocument.Insts.CoreConvertTryFromShared0SliceU8Error.try_from := doc.secret
abbrev pkcs8.error.Error.Insts.CoreConvertFromError.from := doc.pkcsError
abbrev spki.error.Error.Insts.CoreConvertFromError.from := doc.spkiError
abbrev der.error.ErrorKind.to_error := doc.kindError

/-- `Option::unwrap_or_else`: the value, or the closure's result when there is none. -/
def core.option.Option.unwrap_or_else {T F : Type _} (inst : core.ops.function.FnOnce F Unit T)
    (o : Option T) (f : F) : Result T :=
  match o with
  | some x => ok x
  | none => inst.call_once f ()

@[reducible]
def signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1 (P : Type _)
  (Clause0_Clause0_Sk : Type _) (Clause0_Clause1_Vk : Type _)
  (Clause0_Clause2_Sig : Type _) (Clause0_Clause3_Rand : Type _) :=
Unit

@[reducible]
def signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure (P : Type _)
  (Clause0_Clause0_Sk : Type _) (Clause0_Clause1_Vk : Type _)
  (Clause0_Clause2_Sig : Type _) (Clause0_Clause3_Rand : Type _) :=
Unit

@[reducible]
def verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1 (P :
  Type _) (Clause0_Clause0_Sk : Type _) (Clause0_Clause1_Vk : Type _)
  (Clause0_Clause2_Sig : Type _) (Clause0_Clause3_Rand : Type _) :=
Unit

@[reducible]
def verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure (P :
  Type _) (Clause0_Clause0_Sk : Type _) (Clause0_Clause1_Vk : Type _)
  (Clause0_Clause2_Sig : Type _) (Clause0_Clause3_Rand : Type _) :=
Unit

@[reducible, rust_trait_impl
  "core::convert::From<pkcs8::error::Error, der::error::Error>"]
def pkcs8.error.Error.Insts.CoreConvertFromError : core.convert.From
  pkcs8.error.Error der.error.Error := {
  «from» := pkcs8.error.Error.Insts.CoreConvertFromError.from
}

@[reducible, rust_trait_impl
  "core::convert::From<spki::error::Error, der::error::Error>"]
def spki.error.Error.Insts.CoreConvertFromError : core.convert.From
  spki.error.Error der.error.Error := {
  «from» := spki.error.Error.Insts.CoreConvertFromError.from
}

def
  signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultSecretDocumentError.call_once
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (c : signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1 P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (_ : Unit) :
  Result (core.result.Result der.document.SecretDocument pkcs8.error.Error)
  := do
  let ek ← der.tag.Tag.value_error der.tag.Tag.OctetString
  let e ← der.error.ErrorKind.to_error ek
  let e1 ←
    core.convert.IntoFrom.into pkcs8.error.Error.Insts.CoreConvertFromError e
  ok (core.result.Result.Err e1)

@[reducible]
def
  signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultSecretDocumentError
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) : core.ops.function.FnOnce
  (signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1 P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) Unit (core.result.Result der.document.SecretDocument
  pkcs8.error.Error) := {
  call_once :=
    signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultSecretDocumentError.call_once
    paramsCoreInst
}

def
  signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultSecretDocumentError.call_once
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (c : signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (tupled_args : Slice Std.U8) :
  Result (core.result.Result der.document.SecretDocument pkcs8.error.Error)
  := do
  let r ←
    der.document.SecretDocument.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
      tupled_args
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      der.document.SecretDocument pkcs8.error.Error.Insts.CoreConvertFromError
      residual

@[reducible]
def
  signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultSecretDocumentError
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) : core.ops.function.FnOnce
  (signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (Slice Std.U8) (core.result.Result
  der.document.SecretDocument pkcs8.error.Error) := {
  call_once :=
    signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultSecretDocumentError.call_once
    paramsCoreInst
}

def signing_key.SigningKey.Insts.Pkcs8TraitsEncodePrivateKey.to_pkcs8_der
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (self : signing_key.SigningKey P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) :
  Result (core.result.Result der.document.SecretDocument pkcs8.error.Error)
  := do
  let s ← paramsCoreInst.SigningKeyStorageInst.BufferInst.as_slice self.bytes
  let o ←
    paramsCoreInst.with_pkcs8
      (signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultSecretDocumentError
      paramsCoreInst) s ()
  core.option.Option.unwrap_or_else
    (signing_key.EncodePrivateKeySigningKey.to_pkcs8_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultSecretDocumentError
    paramsCoreInst) o ()

def
  verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultDocumentError.call_once
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (c : verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1 P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (_ : Unit) :
  Result (core.result.Result der.document.Document spki.error.Error)
  := do
  let ek ← der.tag.Tag.value_error der.tag.Tag.BitString
  let e ← der.error.ErrorKind.to_error ek
  let e1 ←
    core.convert.IntoFrom.into spki.error.Error.Insts.CoreConvertFromError e
  ok (core.result.Result.Err e1)

@[reducible]
def
  verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultDocumentError
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) : core.ops.function.FnOnce
  (verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1 P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) Unit (core.result.Result der.document.Document
  spki.error.Error) := {
  call_once :=
    verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultDocumentError.call_once
    paramsCoreInst
}

def
  verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultDocumentError.call_once
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (c : verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (tupled_args : Slice Std.U8) :
  Result (core.result.Result der.document.Document spki.error.Error)
  := do
  let r ←
    der.document.Document.Insts.CoreConvertTryFromShared0SliceU8Error.try_from
      tupled_args
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      der.document.Document spki.error.Error.Insts.CoreConvertFromError
      residual

@[reducible]
def
  verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultDocumentError
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) : core.ops.function.FnOnce
  (verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure P
  Clause0_Clause0_Sk Clause0_Clause1_Vk Clause0_Clause2_Sig
  Clause0_Clause3_Rand) (Slice Std.U8) (core.result.Result
  der.document.Document spki.error.Error) := {
  call_once :=
    verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultDocumentError.call_once
    paramsCoreInst
}

def
  verifying_key.VerifyingKey.Insts.SpkiTraitsEncodePublicKey.to_public_key_der
  {P : Type _} {Clause0_Clause0_Sk : Type _} {Clause0_Clause1_Vk : Type _}
  {Clause0_Clause2_Sig : Type _} {Clause0_Clause3_Rand : Type _}
  (paramsCoreInst : params.Core P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand)
  (self : verifying_key.VerifyingKey P Clause0_Clause0_Sk Clause0_Clause1_Vk
  Clause0_Clause2_Sig Clause0_Clause3_Rand) :
  Result (core.result.Result der.document.Document spki.error.Error)
  := do
  let s ←
    paramsCoreInst.VerifyingKeyStorageInst.BufferInst.as_slice self.bytes
  let o ←
    paramsCoreInst.with_spki
      (verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8ResultDocumentError
      paramsCoreInst) s ()
  core.option.Option.unwrap_or_else
    (verifying_key.EncodePublicKeyVerifyingKey.to_public_key_der.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultDocumentError
    paramsCoreInst) o ()

end slh_dsa.PlatformExports
