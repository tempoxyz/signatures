# ML-DSA-44 scalar release verifier

This standalone Lean package checks the scalar verifier from the extracted
`ml_dsa_gate_a.verify44` entry point to `Spec.Fips204.verify` for ML-DSA-44.
It is not a registered suite. Agreement is conditional on reference sampler
completion, not established for all inputs.

## Reproduction

Use x86-64 Linux, Lean 4.36.0, Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df` and Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patch series
through 0043, including its Lean backend at `../.tools/aeneas/backends/lean`.
The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`. From this directory:

```sh
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build Release
lake env lean Audit.lean
```

The script copies the Gate A harness to a temporary workspace and changes
only the copied manifest’s local ML-DSA path. Charon starts at
`crate::verify44`, with feature `verify`, release MIR, monomorphization and
`ml_dsa_backend="scalar"`. Rust source spans use remapped paths. Aeneas runs
with `-lean-mono -core-arch -feature-gates`; no declarations are filtered
and no generated text is rewritten. Without `--check`, the script replaces
only `Release/Types.lean` and `Release/Funs.lean`. The Git whitespace rule
for that one function file preserves nine spaces before line breaks
emitted by Aeneas. Lake allows generated double underscores in SIMD names
and concrete instances. The audit checks the verifier root and every
theorem in `MlRelease`, including private lemmas, against the standard
Lean dependency allowlist.

The concrete signing example reuses the pure Lean definitions and proofs
listed in `lakefile.toml` from `../lean-gate-b/MlDsaGateB`. They are compiled
into this package's build directory. They do not enter the proofs of
`verify_of_samples` or `verify_accepts`.

## Library boundary

The byte comparison excludes the two handwritten external modules.
Their definitions interpret the 10 types and 144 functions requested by
the generated templates, not arbitrary monomorphizations of those APIs.

- Array iterators carry their remaining elements. The specialized matrix
  iterator enumerates four columns per row in column-byte, row-byte order.
  In the one-lane hash-and-expand call, lane zero starts reserved for the
  transcript, so the initial active entry is absent and neither captured
  value changes. The other captured operations include the range fold
  during unpacking, modular subtraction, signed-lane correction, and
  the transposes for the one-column Keccak permutation.
- The feature caches are already initialized with portable value zero.
  Loads respect the ordering restrictions; stores must preserve zero.
  This does not describe first-use CPU detection or concurrency.
  The two ML-DSA feature tests are separately extracted constants.
- All 47 external x86 intrinsics, the raw-pointer and uninitialized
  storage helpers, and the four- and eight-lane scheduling initializers
  return a panic result. Successful execution proofs exclude reaching
  those calls along the paths they cover. There is no general execution
  theorem for all verifier inputs.

## Statements and limits

- `verify_of_samples` proves equality at the extracted root for every
  fixed-size key and signature and arbitrary message and context slices
  under `SamplesComplete`. This premise refers only to the shared spec:
  whenever the key and checked signature decode, both `expandA` and
  `sampleInBall` return values. No successful MIR call is assumed.
- `verify_accepts` proves that every input accepted by the shared spec
  returns `ok true` at the extracted root. It has no sampler premise.
- `verify_overlong` and `verify_rejected_signature` give equality with
  `Spec.Fips204.verify` for every overlong context and for every signature
  rejected by the shared decoder or norm check. `DecodeStrict.sig44_refines`
  covers every 2420-byte encoding, including all signed coefficients,
  hint rows and padding. Rust applies the norm bound during decoding.
- `keccak_soft_refines` and `par_lanes_refines` cover the scalar permutation
  and its single-column adapter. `shake128_refines` and `shake256_refines`
  cover initialization, arbitrary input slices, padding and an arbitrary
  first output read. `mu_refines` proves the two message-builder calls,
  including the length byte, empty-context branch and multipart input.
- `forward_portable` and `row_portable` reduce the transform dispatches
  to the extracted scalar calls. `Montgomery.signed_input`,
  `Montgomery.fqmul_lane_spec`, `Montgomery.basefield_reduce_spec`,
  `Montgomery.inverse_scale` and `Montgomery.canonicalize_refines`
  establish the input conversion, bounded lane operations and final
  array conversion. `Twiddle.powers_refines` proves
  bit-reversed generation against all 256 shared table entries, including
  the final order check. `Twiddle.zetas_refines` proves the extracted
  Montgomery table, its companion multipliers and the inverse scale.
  `Transform.forward_refines` and `Transform.inverse_refines` cover the
  complete eight-layer schedules, mutable zip and chunk callbacks,
  final reduction or scaling, and canonical output. `forward_into_refines`,
  `vector_refines` and `row_refines` use the generated tables.
  `multiplyNTTs_refines` relates a complete 256-coefficient inner product
  loop with zero initial sums, reduced mathematically modulo q, to
  `Spec.Ntt.multiplyNTTs`. `accumulate_refines` handles general initial
  sums with a no-wrap bound. `Wide.dot_minus_refines` proves the entire
  four-column NTT-domain row on canonical inputs, including the q² offset,
  subtraction and both passes of wide reduction.
- `DecodeStrict.pk44_refines` connects the public key and each 320-byte
  row slice to the shifted coefficients from the shared decoder.
- `Rejection.rej_ntt_poly_refines` proves the initial 840-byte read and
  subsequent three-byte draws. `Matrix.expand_refines` covers all sixteen
  matrix entries and the separate SHAKE256 hash of the key.
  `Ball.sample_in_ball_refines` covers the sign word, byte rejection,
  block refills and coefficient moves. Both sampler results require the
  corresponding bounded specification to return a value.
- `hint_encode_refines` proves the combined extracted UseHint and
  six-bit encoding call for every canonical row, every hint row and
  every initial 192-byte destination.
- `finish_refines` proves SHAKE256 finalization and the 32-byte comparison.
  `challenge_hash_refines` includes the preceding updates given a sequence
  of slices whose concatenation is the specified encoding.
  `VerifyRow.check` proves the updates and comparison directly through
  the extracted loop over four 320-byte public-key rows.
- `samples_witness` and `accept_example` use a deterministic, kernel-checked
  vector: zero seed, zero signing randomness, message byte 05 and empty
  context. `TestVector.computed` checks the first signing attempt with the
  list/number evaluator; `TestVector.accepts` transfers its result through
  the shared signing correctness proof. `reject_example` checks a concrete
  256-byte context at the same extracted root.

The remaining gap is exhaustion: `Spec.Fips204` limits each matrix
polynomial to 65536 triples and each individual challenge draw to 65536
bytes. If either sampler runs out, the spec returns false. The extracted
loops instead continue drawing. Full agreement would require ruling out
those inputs or proving that the extracted entry point returns `ok false`
on every such input that reaches sampling. Neither conclusion follows
from a small probability of exhaustion.
