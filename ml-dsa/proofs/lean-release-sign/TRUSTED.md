# ML-DSA-44 scalar release signing

This standalone Lean 4.36.0 package compares the generated
`ml_dsa_gate_a.sign44` with the shared `Spec.Fips204` specification. It is
not registered as a CI suite. The harness takes an **expanded key**, a
single message slice and 32 bytes of randomness. It calls the same
`sk.sign_internal(&[m], rnd)` as the ML-DSA-44 Gate B entry, then calls
`.encode()`. The returned array contains all 2420 signature bytes.

## Statements and domain

- `MlRelease.Signing.sign_of_samples` (Algorithm 7) proves that if
  `signInternal mlDsa44 raw (bytes m) (wire rnd) fuel = some sig` on the
  domain below, the extracted root returns `ok out` with `wire out = sig`.
  No success, termination or output agreement of a Rust subroutine is
  assumed.
- `MlRelease.Signing.sign_refines_fips204` (Algorithm 2) transfers a
  successful `sign mlDsa44 raw msg ctx (wire rnd) fuel` to the same root
  for a slice containing `00 || byte(ctx.length) || ctx || msg`. Framing
  is a caller premise, not a claim about the randomized wrapper, its
  randomness source or context validation. The reference rejects contexts
  longer than 255 bytes. A zero randomness input gives deterministic signing.
- `KeyMatches` relates `decodeSk` to the key fields, `expandA` to the
  cached matrix, and all three cached vectors to reference NTTs.
  `ValidKey` requires canonical matrix and transform residues, the
  second secret's eta bound and its NTT correspondence. These are input
  representation conditions, not a proof about a Rust key constructor
  or deserializer. `generated_key` constructs such a representation for
  every successful Algorithm 6 key pair in the shared specification.
- `fuel ≤ 16384`: the step-by-four inclusive nonce range ends at 65532.
  `nonces_start`, `nonces_next`, `nonces_end` and `rejection_limit`
  check the iterator and its exhausted branch. The eight-row mask refill
  wraps its next nonce only after sampling through 65535, leaving the
  final four rows to be consumed. The spec's fuel is an attempt count;
  exhaustion of a smaller budget says nothing about later attempts.
- `SamplesComplete` requires successful reference `sampleInBall` draws
  for each rejected attempt preceding the first accepted one. The spec
  allows 65536 one-byte draws **per selected position**, after eight
  sign bytes. It treats a failed draw as a rejected attempt, but the
  Rust sampler keeps squeezing. Thus success at a later attempt does
  not by itself discharge this condition. The winning attempt always
  supplies its own draw; `first_attempt` needs no extra draw premise.
  Reference `expandA` also allows 65536 three-byte draws per matrix
  polynomial. Its success is part of `KeyMatches`; the root consumes the
  cached matrix rather than sampling it. No equivalence on exhaustion,
  unconditional totality or probability claim is made.

## Proof path

`sign44_setup` reduces the generated root to its actual rejection loop
and encoder. It connects the two SHAKE256 inputs to `tr || M'` and
`K || rnd || mu`, including portable Keccak, padding and streaming reads.
`Mask.next_refines` proves the lookahead pool invariant over both halves of
each refill, the two-byte nonce, the 576-byte XOF read and the 18-bit
unpacking identity with Algorithm 34. `attempt_refines` composes the
generated NTT, wide dot product, inverse transform, Decompose, w1Encode,
challenge hash, SampleInBall and response computations. It covers the
early norm exits, the low-part subtraction, the hint carry rule and the
weight limit. The proof uses the shared Gate B challenge-product bound
and rounding identities to relate the optimized low-part checks to
LowBits and MakeHint. `encode_sig_refines` proves Algorithm 26, including
the response packing adapter and both extracted HintBitPack loops.
`signLoop_iff` characterizes the first successful specification attempt;
the root proof inducts through the corresponding generated continuations.

`MlRelease.Signing.sign_example` uses the all-zero 32-byte key generation
seed and randomness, empty context, message 05 and internal message
00 00 05. The kernel checks first-attempt success with `decide +kernel`
and the shared Gate B witness evaluator's correctness proofs. The theorem
then obtains a matching key, success of the extracted root, the same bytes
from both specification APIs and acceptance by `verifyInternal`. This is a
concrete input witness, not a claim that an external test-vector file was
replayed or that the kernel directly evaluated the generated loop.

## Translation and library assumptions

The result concerns Charon's release MIR and the patched Aeneas
interpretation on x86-64 Linux with the scalar ML-DSA configuration and
no default crate features. It does not certify the translators, compiler,
machine code, alternative features or CPU backends. The release extraction
uses the locked Gate A dependency versions. `Release/Types.lean` and `Release/Funs.lean` are copied without
editing, declaration filtering or text normalization. The local Git
whitespace rule is restricted to the latter file.

`TypesExternal` and `FunsExternal` provide concrete definitions for all
7 external types and 113 external functions. These definitions and the
Aeneas Lean backend are part of the library interpretation, not proofs of
general Rust library semantics.

- Atomic feature loads model the already initialized portable cache (zero);
  stores must preserve zero. First-use probing and concurrency are not
  modeled. The emitted ML-DSA feature checks return false. All 35 external
  x86 intrinsics, all raw-pointer operations and the unreachable helper
  return a panic result. This graph has no external MaybeUninit helper.
  `slice::from_ref` is a singleton slice, not a pointer conversion.
- Array iterators retain their remaining elements. The zip and chunk
  callbacks restore mutable slices. The inclusive U16 iterator advances
  by its positive stride; its constructor uses the backend's default
  step-by operation after trait erasure. A local zip adapter supplies the
  two different restoration shapes emitted for NTT and Decompose. Two
  checked type-level sums supply missing intermediate lengths to the
  backend's unchanged hybrid-array concatenation.
- Several higher-order calls retain captures but no callable function.
  Concrete specializations interpret row packing, hint generation,
  filtering/counting, norm/range folds, polynomial subtraction, lane
  correction, nonce batches and one-column Keccak transposition. In
  particular the response adapter range-checks centered coefficients
  and packs least-significant fields first; the hint adapter evaluates
  the two high-bit masks. The proof checks these definitions against
  the spec. It does not show that a general library invokes the separately
  emitted callback bodies in the same way.

## Reproduction

Use Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`
(nightly-2026-09-17) and Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patches
through 0043, including their Lean backend. The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`. From this directory:

```sh
./extract.sh --check
export LEAN_NUM_THREADS=2
lake --wfail build
lake env lean Audit.lean
```

The script copies the harness manifest and lockfile to a temporary
directory, patches paths only there, runs Charon with `--monomorphize`
and Cargo `--release`, then Aeneas with `-lean-mono -abort-on-error`.
It removes the target and scratch files on exit. Without `--check` it
refreshes just the two generated files. Lake builds the named pure Gate B
modules from their existing sources. The audit prints dependencies of the
root and named proof theorems, and checks all theorems under `MlRelease`,
including private and internal lemmas, against the allowlist
`propext`, `Classical.choice`, `Quot.sound`.
