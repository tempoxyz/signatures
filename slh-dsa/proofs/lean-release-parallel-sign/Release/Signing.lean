import Release.Refinement
import Release.Path.AuthPath

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease
open Direct

/-- FIPS 205 Algorithm 19: the extracted internal signer returns the entire
    signature, with PK.seed as the default randomizer input. -/
theorem raw_sign_refines_fips205 (k : Key) (m : Groups) (opt : Option Node) :
    ∃ sig, raw_slh_sign_internal k m (opt.map Array.to_slice) = ok sig ∧
      signatureBytes sig = signInternal shake_128s (encodeSk (secret k)) (Sponge.message m)
        (Split.bytes (opt.getD k.verifying_key.pk_seed)) :=
  raw_sign_of_xmss_auth k m opt fun s hs => Ht.auth_path s k.sk_seed _ hs

/-- FIPS 205 Algorithm 22, including context framing, rejection of contexts
    longer than 255 bytes and both choices of optional randomness. -/
theorem sign_refines_fips205 (k : Key) (m ctx : Slice U8) (opt : Option Node) :
    Std.bind (slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice)) (fun v => ok (observed v)) =
      ok (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
        (Split.bytes (opt.getD k.verifying_key.pk_seed))) :=
  sign_of_xmss_auth k m ctx opt fun s hs => Ht.auth_path s k.sk_seed _ hs

end SlhSignRelease
