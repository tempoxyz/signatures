# ML-DSA-87 scalar batch verification

This standalone Lean package checks the two Gate A entry points
`ml_dsa_gate_a.batch87` and `ml_dsa_gate_a.verify87` against the shared
`Spec.Fips204.verify mlDsa87`. It is not registered as a suite.

## Reproduce

Use x86-64 Linux and Lean 4.36.0. Use Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patches
through 0043 and its matching Lean backend. The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`.

```sh
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build
lake env lean Audit.lean
```

The script copies the existing Gate A harness into a fresh temporary
workspace, adjusting only the local ML-DSA dependency path.
It selects the batch and verify features, monomorphized release MIR and
`ml_dsa_backend="scalar"`, with remapped source paths. Keccak backend
selection remains in the extraction. No reachable ML-DSA functions are
filtered. Without `--check` the script installs only the two unmodified
generated files, `Release/Types.lean` and `Release/Funs.lean`. Git's
whitespace exception only applies to the latter. The shared specification
is compiled from the repository source into the local build directory.
Relative symlinks share identical proof sources between standalone
packages. Lake checks them against the generated declarations here;
no compiled results from another parameter set are imported.

## Model boundary

The handwritten external modules are not part of the byte comparison.
Their definitions interpret the particular monomorphizations used here.
The portable Keccak feature caches are initialized to zero and stores
must preserve it. This excludes CPU detection at first use and concurrent
changes. The two ML-DSA feature tests are separately extracted constants.

The array and slice iterator adapters track the remaining elements or
positions and mutable writebacks. The matrix nonce iterators use column
then row bytes. The cached-key matrix starts with 8 rows of 7 zero
polynomials. The monomorphic default adapter uses the standard Aeneas
array default, supplying the otherwise lost ML-DSA-87 commitment length
(8 × 128 = 1024 bytes) and the ring's NTT-vector element type. The three-index
scheduling record has the Rust all-zero default.

Dormant SIMD intrinsics, pointer and uninitialized-storage operations and
unsupported multi-lane callbacks return a panic result. This includes
the captured predicate of Option::is_some_and in the multi-item branch.
The scalar dispatch proof establishes that each chunk contains exactly
one item and does not run that branch. Failure in the outer execution
monad is never interpreted as a negative signature decision.

## Scope of agreement

`MlRelease.batch_eq_single` equates the extracted batch output with
a monadic traversal of the separate `verify87` root. The items contain
2592-byte keys and 4627-byte signatures, with individual message slices.
`MlRelease.batch_refines_fips204` specifies the entire buffer;
`MlRelease.batch_item_refines_fips204` projects any in-bounds position.
`MlRelease.cached_verify_of_samples` proves the scalar batch helper via
the separate key decoder, boxed matrix, cached shifted transforms,
mutable row chunks and final challenge hash.
`MlRelease.batch_accepts` covers batches where the specification accepts
each item, without a sampler hypothesis.

The input and output lengths must match; `MlRelease.Batch.length_mismatch`
shows that a mismatch triggers the API's assertion. There is one shared
context. For contexts longer than 255 bytes the implementation writes
false to every position without decoding any item. Otherwise the result
is in input order and independent of the initial output values.

The bounded reference samplers need not be total. The specification-only
condition `Batch.Complete` asks that whenever key and checked signature
decoding succeed, both ExpandA and SampleInBall return values. It does
not assume success of any extracted call and is vacuous for rejected
encodings or overlong contexts. Reference acceptance implies this
condition. No claim is made about execution when a required reference
sampler exhausts its bound, about vector backends, or about the machine
code produced after release MIR.

The audit checks both roots and all theorems in the proof namespace,
including private lemmas, against the Lean allowlist of `propext`,
`Classical.choice` and `Quot.sound`.
