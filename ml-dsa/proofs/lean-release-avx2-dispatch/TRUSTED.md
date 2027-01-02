# ML-DSA-44 on an AVX2 compilation target

This package extracts the production `verify44` call graph. It checks **which
operations are selected**, several shared inline operations, and the complete
four-state Keccak permutation including its output array. It does **not** prove
`verify_agrees` or `avx2_backend_refines` for the entire backend.

## What the two dispatch controls do

[Gate A](../extract-gate-a/release.sh) probes verification for all three
parameter sets. Both `--probe avx2` and `--probe auto` produced Lean for
`verify44`, `verify65` and `verify87` on the pinned dependencies; the probes
do not check elaboration. The `avx2`
mode supplies only `--cfg ml_dsa_backend="avx2"`, *not* a CPU target feature.
That cfg makes `has_avx512` return false but leaves `has_avx2` calling
`avx2_cpuid::get`. In the `auto` probe both functions call their corresponding
CPUID getters. On the baseline x86-64 target, the generated getters read a
feature-specific atomic cache: 1 means present; 255 runs the detector. A
uniform initialized-zero cache does not exercise AVX2, while a uniform
initialized-one cache is not a model of AVX2 without AVX-512.

[The pinned extraction](../extract-gate-a/verify44.sh) instead builds for an
x86-64 target with `-Ctarget-feature=+avx2,+bmi1,+bmi2,+popcnt` and the
ML-DSA AVX2 cfg. The gates differ: ML transforms require AVX2, Keccak tests
AVX2+BMI1+BMI2, and rejection sampling tests AVX2+POPCNT. Using just
`+avx2` eliminates the ML transform cache read but not the latter two.
This is a target-specific release, **not** a theorem about the runtime
detector on arbitrary x86-64 machines. The remaining Keccak AVX-512 cache
is modeled as already initialized to zero, not as a cold CPUID probe.

- `Avx2Dispatch.ml_features` proves the two ML decisions without a hypothesis.
  `forward_selects` and `inverse_row_selects` reduce the extracted dispatcher
  to the actual AVX2 routine; the latter retains the row-bound check.
- `norm_agrees`, `sub_agrees`, `unpack_z_agrees`, `decode_t1_agrees` and
  `use_hint_agrees` prove equality with the extracted inline bodies, including
  failure behavior, given the AVX2 instruction guard. These Rust wrappers are
  inlined by the machine compiler; the proof is about release MIR, not assembly.
- `rejection_feature`, `sponge_features` and `matrix_selects_four_way` check the
  other decisions and selection of the four-way matrix callback. Selection
  alone does not prove the callback's output.
- `verify_overlong` agrees with FIPS 204 for all keys, signatures and messages
  when the context exceeds 255 bytes. This branch does not exercise a transform.

## Recovering the Keccak output

In the unmodified release LLBC, a row is borrowed as a mutable four-word
array and unsized to a slice. Charon retains the `as_mut_ptr` call, a pointer
cast, a copy from the permuted register array, and `_mm256_storeu_si256`.
Without store recovery, Aeneas returns `(pointer, slice)` from `as_mut_ptr`,
then the store returns only unit. The backwards array update consumes the
*pre-store* slice. Supplying a successful no-op for the external intrinsic
would discard exactly the effect we need.

In Aeneas, `src/symbolic/SymbolicToPureTypes.ml` maps a mutable raw-pointer
type to the `MutRawPtr` builtin, not a region-indexed mutable borrow.
`Aeneas/Std/RawPtr.lean` stores a value, not an address in a mutable heap.
The `-core-arch` mappings handle SIMD value types and registered intrinsics;
the unresolved raw store here is an external with type
`MutRawPtr __m256i → __m256i → Result Unit`. Even a correct little-endian
list-store specification cannot return changed caller memory through that
type. The change therefore belongs before borrow translation, not in a
replacement Lean body for the old external.

[Patch 0044](../aeneas-patches/0044-lean-borrowed-slice-stores.patch) adds
an opt-in monomorphic LLBC normalization before symbolic execution. It folds
a nonescaping pointer-to-first-word, cast, and one AVX store into a call
taking the **original mutable slice** and the vector. The normal Aeneas
borrow translation then returns an updated slice to the existing array
writeback. The recognizer is restricted to little-endian targets, the exact
core operations, single-use pointer locals and a straight-line sequence.
It does not cross unrelated calls, dereferences, pointer copies or offsets;
unmatched paths keep their original translation. The Lean primitive requires
AVX, checks that four words fit, writes low to high qword, and preserves the
tail. This intrinsic interpretation and the prepass are trusted; neither is
a proof against the processor or a general model of pointer aliasing.
[The regression](../aeneas-patches/test-borrowed-stores.sh) covers one nested
array write, an offset near miss, an unchanged suffix, short slices and
feature failure.

`p1600_avx2_lanes_refines` proves all four inputs are loaded, permuted through
24 rounds and written back, for arbitrary initial states, given the AVX,
AVX2 and SSE2 instruction guards. `output_word` identifies each of the
25 × 4 returned words with the corresponding state lane.
`p1600_avx2_lanes_agrees` compares its four returned columns directly with
four calls to the extracted scalar `keccak_p`. Shared register
proofs are elaborated anew against this extraction. The [scalar-dispatch
kernel package](../lean-release-avx2/TRUSTED.md) deliberately keeps the
old memory interface as a negative control.

## Still open

A full transform still needs short-layer table and butterfly composition,
whole-array layout, loop invariants, coefficient writes and inverse scaling
composition. The inverse row and the four-way SHAKE scheduler must also
be connected to verifier processing, including rejection sampling. Some
other adapters still return a failure. In particular the AVX2 matrix caller
constructs `active` with `Array_23OptionArrayU82UInt_20UInt_9UInt_10UTermB1B0B0.from_fn`.
Its external adapter fails rather than threading the four nonce/lanes
initializations back. The parallel permutation callback itself is checked
by `four_way_callback_refines`. Selecting a
backend does not imply success, mathematical correctness, scalar equality,
or signature acceptance.

## Reproducibility

Use x86-64 Linux, Lean 4.36.0, Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` plus numbered ML patches through
0044, and the Gate A lockfile (Keccak
`ff08932283cecfb1a9639ac307ca1691acea15e1`). From the repository root:

```sh
python3 -I -B proofs/gate.py --suite ml-dsa-release-avx2-dispatch
```

The gate regenerates both generated files byte for byte, compiles with
warnings as errors, audits theorem dependencies and checks pinned statements
and their transitive definition hashes. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. The CPU feature environment
and the external adapters are model boundaries, not additional proof
assumptions about the output of a transform.
