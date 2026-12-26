import Slhdsa.Proofs.Adapter
import Slhdsa.Proofs.Sets

/-!
# The adapter's decisions (`rust/src/adapter.rs`), headline statements

What the RustCrypto-style adapter `compat/` decides is computed by the functions of
`rust/src/adapter.rs`, which it calls at each set's `PARAMS` and `N` (for which `PN` holds:
`slhdsa.sha2_<set>.pn`). Proved in `Proofs/Adapter.lean`, for every valid parameter set, and
listed here with their axioms:

* `adapter_join_spec`: appending a part of a multi-part message is list append;
* `adapter_sk_ok_spec`, `adapter_pk_ok_spec`, `adapter_addrnd_ok_spec`: the length checks
  every function makes first;
* `adapter_randomizer_spec`: the randomizer is the caller's `addrnd` or `PK.seed` (`randS`);
* `adapter_sign_into_spec`, `adapter_sign_into_long_ctx`, `adapter_sign_into_bad_len`: signing
  writes the signature of Algorithm 22 with that randomness into the caller's buffer and
  reports success exactly when the context has at most 255 bytes; a longer context is refused
  first, whatever the other arguments, and a private key or randomizer of the wrong length is
  refused with the buffer untouched;
* `adapter_sign_internal_into_spec`: the same for Algorithm 19;
* `adapter_keygen_seeds_spec`, `adapter_keygen_seeds_bad_len`: Algorithm 18 on three separate
  `n`-byte seeds; seeds or buffers of another length are refused with the buffers untouched;
* `adapter_keygen_into_spec`: Algorithm 18 on the three blocks of `3n` bytes of seeds;
* `adapter_verify_spec`, `adapter_verify_internal_spec`: Algorithms 24 and 20 on a public key
  of the right length, `false` on any other;
* `adapter_signing_key_from_spec`: exactly the `4n`-byte strings are private keys, and the
  public key is `Spec.skPk` of the private key;
* `adapter_signing_key_from_checked_spec`: exactly the well-formed (`Spec.KeyOk`) `4n`-byte
  strings are private keys;
* `adapter_public_key_from_spec`, `adapter_signature_from_spec`: exactly the strings of the
  public key and signature lengths;
* `adapter_der_encode_into_spec`: `prefix ‖ key` into a buffer of exactly that length;
* `adapter_bytes_equal_spec`: the comparison of byte strings is equality, for strings of any
  lengths.
-/

#print axioms slhdsa.adapter_join_spec
#print axioms slhdsa.adapter_sk_ok_spec
#print axioms slhdsa.adapter_pk_ok_spec
#print axioms slhdsa.adapter_addrnd_ok_spec
#print axioms slhdsa.adapter_randomizer_spec
#print axioms slhdsa.adapter_sign_into_spec
#print axioms slhdsa.adapter_sign_into_long_ctx
#print axioms slhdsa.adapter_sign_into_bad_len
#print axioms slhdsa.adapter_sign_internal_into_spec
#print axioms slhdsa.adapter_keygen_seeds_spec
#print axioms slhdsa.adapter_keygen_seeds_bad_len
#print axioms slhdsa.adapter_keygen_into_spec
#print axioms slhdsa.adapter_verify_spec
#print axioms slhdsa.adapter_verify_internal_spec
#print axioms slhdsa.adapter_signing_key_from_spec
#print axioms slhdsa.adapter_signing_key_from_checked_spec
#print axioms slhdsa.adapter_public_key_from_spec
#print axioms slhdsa.adapter_signature_from_spec
#print axioms slhdsa.adapter_der_encode_into_spec
#print axioms slhdsa.adapter_bytes_equal_spec
