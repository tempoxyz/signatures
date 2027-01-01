# Gate A: ML-DSA wire decoding

After the repository's Charon/Aeneas setup, run
`../extract-gate-a/extract.sh --check` and `lake build`. The decoder harness uses Cargo's release
profile, the production non-allocating scalar backend and soft Keccak. Its six public
calls reach `Signature::decode`, `Hint::bit_unpack`, and
`VerifyingKey::decode` for ML-DSA-44, -65 and -87. The proofs use the emitted
functions directly; they do not assume a relation to another Rust decoder.

## Scope

- `Hints`: for every fixed-size encoding, acceptance and every row agree with
  FIPS 204 Algorithm 21. Equal successful decodes imply equal encodings.
- `DecodeStrict`: for every fixed-size signature, the challenge, signed z
  coefficients and hint agree with `Spec.Fips204.decodeSig` filtered by
  `checkZBound`. Rust checks this norm at decode time. Equal successful decodes
  imply equal encodings. The proof covers both packing widths, the delayed
  sign correction, and the strict norm test. `DecodeStrict.decode_strict`
  characterizes acceptance with given signature fields in both directions:
  the norm must pass and the input must be the unique byte string decoded by
  `Spec.Fips204.decodeSig` to those fields. The competing encoding is an
  arbitrary list, not just another array of the correct length.
- `VerifyDecode`: for each parameter set, if `Spec.Fips204.verify` accepts
  a signature, the extracted scalar decoder returns the signature fields
  computed by `Spec.Fips204.decodeSig` and the norm bound holds. This checks
  the early rejection step, not the rest of the Rust verifier.
- `Keys`: the t1 decoder returns all 256 coefficients of every polynomial on
  every fixed-size input. Every normal return of the complete key constructor
  agrees with `Spec.Fips204.decodePk` on both rho and t1. This is partial
  correctness of the constructor. `KeyReturn` also proves that the entire
  constructor returns the specified key if expansion returns on that input
  and precomputation returns on the resulting matrix, hash and t1. Neither
  premise quantifies over unrelated calls. Expansion, hashing, and cache
  construction themselves are not proved to terminate or compute correct
  caches.

## Translation boundary

Release MIR uses wrapping arithmetic for the byte offsets and shifts.
The loop proofs bound the offsets before removing the modulus. Rustc
remaps the repository path before extraction, and Charon remaps Cargo
home. Both Lean files are checked byte-for-byte against Aeneas output.

Patch 0042 (`-lean-mono`) supplies the U32 operands required by Aeneas's
wrapping shifts. It emits `IScalar.hcast` for eleven nonnegative I32
literals and `UScalar.cast` for four type-level widths and five Usize
offsets. The widths are 18 and 20 and the dynamic shift proofs establish
that each count is below 64. Unexpected site counts fail extraction.

Patch 0036 adds an opt-in Lean header binder
(`-lean-call-class`) for the `Calls` class in `FunsExternal.lean`. Lean includes the
binder only in declarations that use those operations. The proofs quantify
over arbitrary implementations. The scalar target rules out the AVX-512 and
raw pointer operations; the concrete widths and bounds rule out the generic
bounded decoder. No result is assumed for any of these calls. Matrix/hash
expansion and cache construction can affect whether the key constructor
returns but cannot change its two wire fields.

In addition to the compiler and Aeneas library semantics, trust the bindings
for hybrid-array splits, fixed array conversion, Option control flow,
identity views and black_box, and the core iterator dictionaries in
`FunsExternal.lean`. Missing library bindings fail elaboration. These are
source-level decoder statements, not binary, SIMD, or verifier claims. The separate dispatch and batch theorems
are mathematical models. The optional batch probe is not a decoder root.

## Full release probes

`extract.sh --probe scalar`, `--probe avx2`, and `--probe auto` each select
the three `VerifyingKey::verify_encoded_with_context` specializations.
`--probe batch` selects the three `VerifyingKey::verify_encoded_batch`
specializations under automatic dispatch. The shared `release.sh` uses the
locked release harness with no ML-DSA opacity filters or Keccak override,
and does not alter the LLBC. The probes run in temporary directories, stop
on translation errors, and never replace checked Lean files.

The release MIR contains the AVX-512 branch even when the
backend override makes `has_avx512()` return false. The verifier now
transforms into aligned, initialized arrays and absorbs the encoded
rows in one update. The inverse twiddles are stored as aligned integer words and
viewed as registers at the point of use. This avoids constructing SIMD
constants whose fields are unavailable to the translator.

These probes require translation of indirect permutation calls, including
`SpongeCursor::absorb_u64_le`. Successful translation does not by itself
produce a self-contained Lean module. For example, the scalar verification
graph imports `TypesExternal` and `FunsExternal` for array iterators, raw
pointer operations and x86 intrinsics. The generated templates are not
implementations and are not imported by the decoder proofs.

The batch verifier indexes input and output slices by the same range,
then selects the first active lane for single-item verification or as
the reference for equal-length message hashing. In `expand_a_multi_rho_rows`,
each permutation batch tracks row slots, key indices and columns rather
than borrowed seeds or pointers into the two-row buffer. The row consumer
borrows the output buffer only while reducing a completed row.
`ParShake256` obtains its permutation from the selected backend at the
point of use and shares the lane serializer with the sampling code.

Each probe selects 44, 65 and 87 together and reports the first error
in the combined graph, not one error per parameter set.
The release probes do not establish verifier or batch agreement.
