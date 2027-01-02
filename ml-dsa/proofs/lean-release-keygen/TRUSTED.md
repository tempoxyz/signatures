# ML-DSA-44 scalar release key generation

This standalone Lean 4.36.0 package relates the unfiltered release-MIR
`ml_dsa_gate_a.keygen44` to `Spec.Fips204.keyGenInternal mlDsa44` (Algorithm 6).
The input is a 32-byte seed. The outputs are the 1312-byte public key and the
2560-byte **expanded** signing key, not a second copy of the input seed.
There is no suite registration or change to the workspace dependencies.

## Result and limits

- `MlRelease.keygen_of_samples` proves that the extracted root returns
  `ok (pk, sk)` and the reference returns exactly `some (wire pk, wire sk)`
  if both reference samplers complete. `SamplesComplete` mentions only the
  SHAKE256 seed expansion and the shared spec's `expandA` and `expandS`.
  No extracted success or equality is assumed.
- `keygen_refines_fips204` transfers **every** successful reference result
  to the extracted root without a separate sampler premise.
  `samples_iff` characterizes reference success. For every seed and
  candidate pair of byte strings, `keygen_iff` proves that the reference
  returns that pair exactly when sampling completes and the root returns
  the same bytes.
- This does **not** prove termination on every seed or equality on
  exhaustion. The shared spec gives each of the 16 matrix polynomials
  65536 three-byte draws and each of the 8 secret polynomials 65536
  one-byte draws. It returns `none` on exhaustion. The Rust loops keep
  squeezing; the proof does not rule out such seeds or describe the
  subsequent result.
- `zero_example` checks the all-zero seed. `kat_example` checks the entire
  pair from `../../tests/key-gen.json` (vsId 42, tgId 1, tcId 1).
  `Release/Kat.lean` stores the bytes as little-endian integers.
  `decide +kernel` evaluates the numeric witness definitions, and the
  shared Gate B proof `MlDsaGateB.WitnessFast.keyGen_eq` transfers the
  result to the reference. The root proofs then give exact agreement.
  The examples are not premises of the general theorems.

## Proof path

`Seeds.derive` connects three consecutive 32/64/32-byte reads to a single
128-byte SHAKE256 output on the seed followed by 04 04. The sponge proofs
include Keccak-f[1600], absorb, padding, the cursor at a block boundary,
and subsequent reads. `Matrix.expand_refines` covers every row and column,
including the 840-byte initial read and extra triples. The η = 2 path in
`Bounded.rej_bounded_poly_refines` proves the two-nibble loop, priority of
the low nibble in the last slot, the initial 272 bytes and subsequent
single-byte reads. `Secret.expand_s_refines` checks the serialized nonces
0 through 7 and the switch between the two vectors.

`vector_refines` and `KeyMath.mat_vec_refines` use the extracted twiddle
tables, Montgomery transforms, four-column wide dot product with no
subtraction, and inverse transform. `KeyMath.add_refines` proves canonical
addition; `Power.power2round_refines` covers both output vectors and their
ranges. `Codec.encode_pk_refines` covers the actual four-value, five-byte
packing loop. `Matrix.tr_refines` hashes the encoded public key.
`Codec.encode_sk_refines` covers the signed row adapters below, flattening
and all concatenations. `Build.root` also checks the cached transforms of
the second secret vector and low rows, public-key recovery, and the shifted
high-row transform performed by the no-allocation API.

## Extraction and library boundary

The harness in `extract.sh` uses the no-default-features Gate A manifest.
It calls `SigningKey::<MlDsa44>::from_seed`, borrows the expanded key, calls
the concrete `Keypair` implementation on it, and serializes both outputs.
The scalar configuration, temporary harness and Keccak patch apply only to
that extraction. This is not a theorem about other features, the normal
workspace lockfile, machine code or the compiler pipeline.

`Release/Types.lean` and `Release/Funs.lean` are unedited Aeneas output.
There is no declaration filter or generated text rewrite. A local whitespace
attribute preserves the generator's trailing spaces in the latter file.
The trusted translation boundary includes Charon, the patched Aeneas
translator and Lean library, and the following handwritten interpretations
of the 11 external types and 145 external functions. These are concrete
definitions, not proofs of the corresponding general Rust library APIs.

- The Keccak and rejection feature caches start at portable value zero.
  Loads model that value; stores must preserve it. First-use CPU probing
  and concurrency are outside this model. The extracted ML-DSA feature
  checks themselves return false. All 39 external x86 intrinsics, all
  raw-pointer operations, the uninitialized-storage helpers, and unused
  batch-only adapters return a panic result. The safe single-reference
  slice conversion returns a singleton. The unreachable hint returns the
  backend's undefined-operation error. The successful root theorem excludes
  reaching these error results on its domain.
- Array iterators carry the remaining elements; zip and slice callbacks
  restore mutable outputs. The matrix nonce iterator enumerates four
  columns per row in column-byte, row-byte order. Other specializations
  include zero-filled boxed rows, copying a no-allocation row on clone,
  signed-lane correction, one-column Keccak transposition and conditional
  selection. The root uses the backend's concrete unsigned 32-bit clone
  for field elements.
- The two secret-key vector `map(...).collect()` specializations expose
  only a unit capture, not a callable Lean function. Their external
  adapters implement the centered range check and little-endian bit
  accumulation directly, independently of the spec. `Codec.collect_refines`
  proves those definitions agree with the spec on in-range rows. This
  result relies on that callback interpretation; it does **not** prove
  equivalence to the separately emitted per-polynomial Rust packing bodies.
- The monomorphic concatenation calls omit intermediate result lengths.
  A namespace-local abbreviation supplies only those indices using six
  checked addition instances, then calls the existing
  `_root_.Aeneas.Std.Mono.ha_concat` unchanged. The backend checks the list
  length, and `Codec.concat` proves the exact byte concatenation.

## Reproduction

Use x86-64 Linux, Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`
(nightly-2026-09-17), and Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patch series
through 0043, including its Lean backend. The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`.

From this directory, with the patched tools installed:

```sh
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build
lake env lean Audit.lean
```

The script copies the manifest and lockfile into a temporary directory,
remaps source paths, runs Charon with `--monomorphize` and Cargo
`--release`, then runs Aeneas with `-lean-mono -abort-on-error`.
It removes the scratch directory and target on exit. Without `--check`
it replaces only the two generated files. Lake compiles the six listed
Gate B witness modules from their existing sources. The axiom audit prints
the root and named proof dependencies and also checks private and internal
theorems in `MlRelease` against `propext`, `Classical.choice` and `Quot.sound`.
