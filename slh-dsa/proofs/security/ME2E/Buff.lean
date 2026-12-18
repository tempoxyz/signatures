import ME2E.Sha2_128s
import ME2E.Sha2_128f
import ME2E.Sha2_192s
import ME2E.Sha2_192f
import ME2E.Sha2_256s
import ME2E.Sha2_256f
import ME2E.ShakeRust
import Reduction.MessageBindingBytes

/-!
# BUFF message binding for the Rust verifiers

For every SHA-2 and SHAKE parameter set: if the Rust verifier (`slh_verify` or
`slh_verify_internal`) accepts one signature under one public key for two inputs, then the
outcome of `Reduction.messageBinding_extract` holds for the decoded signature and key. That is, `H_msg`
collides on the bits verification reads, or `Thash` collides between the two verifications, or
a WOTS+ chain of the signature has a cycle. For `slh_verify`, distinct `(message, context)` pairs
hash distinct encodings `0x00 ‖ |ctx| ‖ ctx ‖ M`.

The proofs compose `rust_verify_bytes` / `rust_verify_internal_bytes` (SHA-2) and
`ShakeSecurity.Rust.verifyPure` / `verifyInternal` (SHAKE) with
`Reduction.byteVerifyPure_messageBinding` / `byteVerify_messageBinding`, at the set's
`Structural` instance.
-/

open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Security
open slhdsa (Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (byteVerify byteVerifyPure MbOutcome)

namespace ME2E.sha2_128s

/-- **Message binding for Rust `sha2_128s::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 409) (hm' : Room m'.length 409)
    (hv : slhdsa.sets.sha2_128s.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_128s.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s128s.vp (codec Sha2Set.s128s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s128s) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s128s)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_128s::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 152) (hm' : Room m'.length 152)
    (hv : slhdsa.sets.sha2_128s.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_128s.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s128s.vp (codec Sha2Set.s128s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s128s) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s128s)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_128s

namespace ME2E.sha2_128f

/-- **Message binding for Rust `sha2_128f::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 409) (hm' : Room m'.length 409)
    (hv : slhdsa.sets.sha2_128f.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_128f.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s128f.vp (codec Sha2Set.s128f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s128f) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s128f)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_128f::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 152) (hm' : Room m'.length 152)
    (hv : slhdsa.sets.sha2_128f.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_128f.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s128f.vp (codec Sha2Set.s128f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s128f) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s128f)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_128f

namespace ME2E.sha2_192s

/-- **Message binding for Rust `sha2_192s::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 48#usize)
    (hm : Room m.length 561) (hm' : Room m'.length 561)
    (hv : slhdsa.sets.sha2_192s.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_192s.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s192s.vp (codec Sha2Set.s192s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s192s) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s192s)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_192s::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 48#usize)
    (hm : Room m.length 304) (hm' : Room m'.length 304)
    (hv : slhdsa.sets.sha2_192s.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_192s.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s192s.vp (codec Sha2Set.s192s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s192s) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s192s)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_192s

namespace ME2E.sha2_192f

/-- **Message binding for Rust `sha2_192f::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 48#usize)
    (hm : Room m.length 561) (hm' : Room m'.length 561)
    (hv : slhdsa.sets.sha2_192f.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_192f.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s192f.vp (codec Sha2Set.s192f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s192f) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s192f)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_192f::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 48#usize)
    (hm : Room m.length 304) (hm' : Room m'.length 304)
    (hv : slhdsa.sets.sha2_192f.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_192f.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s192f.vp (codec Sha2Set.s192f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s192f) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s192f)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_192f

namespace ME2E.sha2_256s

/-- **Message binding for Rust `sha2_256s::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 64#usize)
    (hm : Room m.length 561) (hm' : Room m'.length 561)
    (hv : slhdsa.sets.sha2_256s.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_256s.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s256s.vp (codec Sha2Set.s256s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s256s) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s256s)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_256s::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 64#usize)
    (hm : Room m.length 304) (hm' : Room m'.length 304)
    (hv : slhdsa.sets.sha2_256s.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_256s.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s256s.vp (codec Sha2Set.s256s) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s256s) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s256s)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_256s

namespace ME2E.sha2_256f

/-- **Message binding for Rust `sha2_256f::slh_verify`.** -/
theorem rust_verify_messageBinding (m m' sig ctx ctx' : Slice U8) (pk : Array U8 64#usize)
    (hm : Room m.length 561) (hm' : Room m'.length 561)
    (hv : slhdsa.sets.sha2_256f.slh_verify m sig ctx pk = ok true)
    (hv' : slhdsa.sets.sha2_256f.slh_verify m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature Sha2Set.s256f.vp (codec Sha2Set.s256f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s256f) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  rw [rust_verify_bytes m sig ctx pk hm] at hv
  rw [rust_verify_bytes m' sig ctx' pk hm'] at hv'
  exact Reduction.byteVerifyPure_messageBinding (MReduction.structural Sha2Set.s256f)
    (by simpa using hv) (by simpa using hv')

/-- **Message binding for Rust `sha2_256f::slh_verify_internal`.** -/
theorem rust_verify_internal_messageBinding (m m' sig : Slice U8) (pk : Array U8 64#usize)
    (hm : Room m.length 304) (hm' : Room m'.length 304)
    (hv : slhdsa.sets.sha2_256f.slh_verify_internal m sig pk = ok true)
    (hv' : slhdsa.sets.sha2_256f.slh_verify_internal m' sig pk = ok true) :
    ∃ s k, decodeSignature Sha2Set.s256f.vp (codec Sha2Set.s256f) (wire sig.val) = .ok s ∧
      decodePublicKey (codec Sha2Set.s256f) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  rw [rust_verify_internal_bytes m sig pk hm] at hv
  rw [rust_verify_internal_bytes m' sig pk hm'] at hv'
  exact Reduction.byteVerify_messageBinding (MReduction.structural Sha2Set.s256f)
    (by simpa using hv) (by simpa using hv')

end ME2E.sha2_256f

namespace ShakeSecurity.Rust

open MLink slhdsa Reduction ME2E

variable (S : Sha2Set)

/-- **Message binding for Rust SHAKE `slh_verify`**, at every SHAKE parameter set. -/
theorem verify_messageBinding (m m' sig ctx ctx' pk : Slice U8)
    (hp : pk.length = 2 * (width S).val)
    (hm : Room m.length (msgSlack (width S).val + 257))
    (hm' : Room m'.length (msgSlack (width S).val + 257))
    (hv : shake.slh.slh_verify (width S) (rustParams S) m sig ctx pk = ok true)
    (hv' : shake.slh.slh_verify (width S) (rustParams S) m' sig ctx' pk = ok true) :
    ∃ s k M M', decodeSignature S.vp (wireCodec S.vp.params) (wire sig.val) = .ok s ∧
      decodePublicKey (wireCodec S.vp.params) (wire pk.val) = .ok k ∧
      External.encodePureMessage (wire ctx.val) (wire m.val) = .ok M ∧
      External.encodePureMessage (wire ctx'.val) (wire m'.val) = .ok M' ∧
      ((wire m.val, wire ctx.val) ≠ (wire m'.val, wire ctx'.val) → M ≠ M') ∧
      MbOutcome k s M M' := by
  have h1 := ShakeSecurity.Rust.verifyPure S m sig ctx pk hp hm
  have h2 := ShakeSecurity.Rust.verifyPure S m' sig ctx' pk hp hm'
  rw [hv, WP.spec_ok] at h1
  rw [hv', WP.spec_ok] at h2
  exact byteVerifyPure_messageBinding (ShakeSecurity.structural S) h1.symm h2.symm

/-- **Message binding for Rust SHAKE `slh_verify_internal`**, at every SHAKE parameter set. -/
theorem verify_internal_messageBinding (m m' sig pk : Slice U8)
    (hp : pk.length = 2 * (width S).val)
    (hv : shake.slh.slh_verify_internal (width S) (rustParams S) m sig pk = ok true)
    (hv' : shake.slh.slh_verify_internal (width S) (rustParams S) m' sig pk = ok true) :
    ∃ s k, decodeSignature S.vp (wireCodec S.vp.params) (wire sig.val) = .ok s ∧
      decodePublicKey (wireCodec S.vp.params) (wire pk.val) = .ok k ∧
      MbOutcome k s (wire m.val) (wire m'.val) := by
  have h1 := ShakeSecurity.Rust.verifyInternal S m sig pk hp
  have h2 := ShakeSecurity.Rust.verifyInternal S m' sig pk hp
  rw [hv, WP.spec_ok] at h1
  rw [hv', WP.spec_ok] at h2
  exact byteVerify_messageBinding (ShakeSecurity.structural S) h1.symm h2.symm

end ShakeSecurity.Rust

#print axioms ME2E.sha2_128s.rust_verify_messageBinding
#print axioms ME2E.sha2_256f.rust_verify_internal_messageBinding
#print axioms ShakeSecurity.Rust.verify_messageBinding
#print axioms ShakeSecurity.Rust.verify_internal_messageBinding
