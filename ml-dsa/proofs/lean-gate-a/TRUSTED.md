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
The loop proofs bound the offsets before removing the modulus. In addition
to normalizing paths in comments, `normalize.py` supplies the U32 right
operand required by Aeneas's wrapping shift primitives: eleven nonnegative
I32 literals, four type-level widths and five Usize offsets. The latter
two groups use `UScalar.cast`; the widths are 18 and 20 and the dynamic
shift proofs establish that each count is below 64. Unexpected site counts
fail extraction. Patch 0036 adds an opt-in Lean header binder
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

All three single-verifier selections now pass the indexed vector transform
and stop at the same operation. The release MIR still contains the runtime
branch for the streaming AVX-512 verifier,
even when `has_avx512()` is compiled to return false. Aeneas translates the
callee independently and reports:

```text
[Error] Unsupported operation: &raw mut (*_14)._0
Source: '/rustc/library/core/src/ptr/mod.rs', lines 2855:4-2855:19; this code is generated from a macro invocation at: '<repo>/ml-dsa/src/verifying.rs', lines 303:32-303:80
Compiler source: interp/InterpExpressions.ml, line 1549
```

The batch probe now passes control-flow reconstruction for `next_job`.
It stops when joining the outer loop over input and output chunks:

```text
[Error] Internal error, please file an issue
Source: '<repo>/ml-dsa/src/verifying/batch.rs', lines 605:12-607:13
Compiler source: interp/InterpReduceCollapse.ml, line 1151
```

The release probes do not establish verifier or batch agreement.
