# ML-DSA-44 AVX2 release kernels

This standalone package checks **direct calls to extracted AVX2 kernels**.
It does not claim that the extracted verifier dispatches to those kernels.

## Why there is no AVX2 verifier theorem here

This package retains the scalar dispatch override as a control for direct
kernel calls. Its `dispatch_fixed` theorem proves that both ML feature
decisions are false. Keccak feature caches here are interpreted as
already initialized to zero. The [AVX2 dispatch package](../lean-release-avx2-dispatch/TRUSTED.md)
uses a different extraction of the same verifier and a borrowed slice store.
Do not import compiled modules across the two packages.

## Checked results

All theorem names below are under `MlReleaseAvx2`. Direct vector calls
take `Features` (the Aeneas AVX and AVX2 feature guards); Keccak's shift
count construction also requires SSE2. These are explicit target
preconditions, not conclusions about the host or CPUID.

- `multiply_agrees`, `widening_agrees` and `reduce_agrees` compare the
  extracted vector routines with the extracted scalar Montgomery lane
  calls, including ordering of all eight words. `coefficients_refines`
  checks the generated array callback, indexing, signed reinterpretation
  and unaligned read for every valid eight-coefficient block.
- `splats_refines`, `zeta_refines` and `inverse_zeta_refines` check
  generation and lookup of the 32 broadcast factors against the shared
  bit-reversed table, including the inverse sign. `ntt_layer_refines`,
  `ntt_layer_1_refines`, `ntt_layer_2_refines` and their
  `ntt_inverse_layer` counterparts cover the six extracted routines
  for widths 1, 2 and 4 registers. Each theorem checks all 32 pairs
  in a 64-coefficient tile against the corresponding `Spec.Ntt`
  butterfly and propagates a signed bound. `pair_agrees` connects
  this pair relation to the scalar proof's lane operation modulo q.
  `forward_adjacent_refines` and `inverse_adjacent_refines` check
  neighboring lanes given correctly encoded factors.
  `finish_forward_refines` proves the final reduction and unsigned
  canonicalization. The full forward and inverse schedules are **not**
  proved: remaining work includes short-layer factor tables and butterfly/shuffle composition,
  whole-array reassembly, writes and composition.
  `swap_middle_refines`, `interleave_64_refines` and `swap_halves_refines`
  specify every 32-bit lane of the three extracted shuffle routines.
  `inverse_scaling_refines` evaluates the two plain inverse factors;
  `row_scaling_refines` evaluates the Montgomery-compensated `SCALING_R`
  pair used by the fused row. `row_finish_pair_refines` applies this pair
  through the last inverse butterfly, sum multiplication and canonicalization.
  It assumes signed inputs whose sums fit in 32 bits; it does not prove the
  preceding layers meet that bound or that the resulting registers are written.
- `Row.pointwise_refines` proves the exact widening products on canonical
  inputs and their residues against `Spec.Ntt.multiplyNTTs`.
  `Row.dot_minus_montgomery_refines` covers any of the 32 blocks of a
  four-column row, from zero accumulators through the zipped loop,
  product subtraction and reduction. `row_agrees` relates every block
  to the extracted scalar wide row: multiply the signed vector result
  by 2^32 modulo q to recover the scalar output. This is before the
  inverse transform, not the fused transform-and-hint operation.
- `Keccak.load_refines` proves the 25 four-word loads.
  `Keccak.round_refines` and `Keccak.permute_refines` prove the extracted
  register permutation on four independent states, including the round
  constants, paired loop and empty tail, against four applications of
  `Spec.Keccak.keccakF1600`. `keccak_agrees` relates it to four extracted
  scalar calls. The proof-producing tactic in `Steps.lean` builds ordinary
  equality proofs using bind, index and loop lemmas. Its fuel is only a
  limit on proof search. No round count is assumed by the theorem.

## Intel ISA and memory boundary

The Intel instruction semantics in the Aeneas Lean backend and
[the external adapters](Release/FunsExternal.lean) are trusted
interpretations, not proofs against silicon or machine code.
`__m256i` has 256 bits with lane zero least significant. The 32-bit,
64-bit and byte views use little-endian extraction. The floating-point
casts and duplicate operations preserve bit patterns. Signed even-word
multiplication widens to 64 bits; lane additions and subtractions wrap.
Specialized immediates are 0xaa for the dword blend, 0xd8 and 0x94 for
the two qword permutations, 0x20 and 0x31 for the half permutations,
and 23 for arithmetic right shift. AVX-512 external intrinsics return
`fail .panic`.

The read-only I32, U64 and Boolean pointer adapters carry the remaining
elements as lists, not just the first element. Vector casts check the
available length and materialize one register for the unaligned load.
These specializations interpret only the monomorphic calls here. They
do not model general pointer arithmetic or aliasing. Other external
library operations follow the scalar adapters in [FunsExternal.lean](Release/FunsExternal.lean).
Unsupported byte-pointer paths, mutable raw-pointer operations, stores
and the multi-lane sampling initializers fail closed.

In particular, [the Keccak write loop](Release/Funs.lean#L4581) gets
its returned slice from `as_mut_ptr` **before** the vector store. The
store returns only `Result Unit`; there is no memory state or updated
slice to thread back. Treating a store as a successful no-op would
not implement its effect. `Keccak.output_boundary` proves that the
current adapters stop the extracted `p1600_avx2_lanes` wrapper at
the first mutable pointer creation, even with the features available.
This is a limitation of the Lean interface, not a claim about the Rust
execution. This extraction intentionally keeps the original pointer interface. The
dispatch package checks the separately translated store; it does not infer
anything about stores from this negative control.

## Reproduction

Use x86-64 Linux and Lean 4.36.0. Use Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patches
through 0043 (0044 is opt-in), and sponges `ff08932283cecfb1a9639ac307ca1691acea15e1`.
With the Gate A Cargo dependencies cached, run from this directory:

```sh
mkdir -p .lake
ln -s /path/to/patched-aeneas/backends/lean .lake/aeneas
export CHARON=/path/to/charon AENEAS=/path/to/patched-aeneas/bin/aeneas
export SPONGES_DIR=/path/to/pinned/sponges # optional; defaults to Cargo’s pinned checkout
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build
lake env lean Audit.lean
```

The script builds a temporary copy of the harness, extracts from
`crate::verify44` with release MIR and `-lean-mono -core-arch -feature-gates`,
and byte-compares both generated files with this package. There is
no filtering or rewriting of Lean output. Only the generated function
file has a local Git exception for generator-emitted trailing spaces.
Lake compiles the selected existing scalar sources and shared specs
into this package's build directory. The audit checks the verifier root
and all theorems in the AVX2, scalar, extracted, adapter and spec
namespaces, including private lemmas, against the allowlist
`propext`, `Classical.choice`, `Quot.sound`.
