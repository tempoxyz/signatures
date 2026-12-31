# Gate A: ML-DSA wire decoding

After the repository's Charon/Aeneas setup, run
`../extract-gate-a/extract.sh --check` and `lake build`. The harness selects
the production non-allocating scalar backend and soft Keccak. Its six public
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
  sign correction, and the strict norm test.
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

The only postprocessing is source-path normalization in comments. Patch 0036
adds an opt-in Lean header binder (`-lean-call-class`) for the `Calls` class
in `FunsExternal.lean`. No declaration body is changed. Lean includes the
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
An earlier probe reached a borrow error in verifying/batch.rs:259–271;
the separate release run below fails at a different stage.

## Release verifier probe (no patch 0035)

The [release probes](../../../proofs/REFINEMENT_AUDIT.md#reproduce-the-release-extraction-probes)
add `verify44`, `verify65` and `verify87` as optional roots, each calling
`VerifyingKey::verify_encoded_with_context`. With scalar, AVX2-capped and
automatic (including AVX-512) dispatch, selecting all three roots and
passing the resulting LLBC to Aeneas yielded the same first error:

```text
[Error] Internal error, please file an issue
Source: '/cargo/git/checkouts/kems-debe45a3c40a78d3/59982ef/module-lattice/src/ntt.rs', lines 96:8-98:9
Compiler source: interp/InterpReduceCollapse.ml, line 1151
```

The vector NTT writes through `out.0.iter_mut().zip(&self.0)`. The
translator's check for remaining context markers fails during loop
joining. No root here supplies a Lean backend, and `BackendSuite.Refines`
remains an assumption. This is a translation failure, not a disagreement
observed between backends.

The separate ML-DSA-44 `verify_encoded_batch` root stops at the
`next_job` closure (checkout prefix shortened):

```text
[Error] Breaks to outer loops are not supported yet
Source: '<repo>/ml-dsa/src/sampling/parallel.rs', lines 912:8-912:97
Compiler source: PrePasses.ml, line 638
```
