# SHAKE-128s batch verification from release MIR

This Lean 4.36.0 package uses Gate A's `batch_with_context` and `verify`
roots in the same extraction. The former calls
`VerifyingKey::verify_batch_each_with_context`, which writes a Boolean
for each item. It is not the separate all-or-error Rust API.

- `SlhRelease.batch_eq_single` compares the extracted result with running
  the extracted single verifier on each tuple, in order.
- `SlhRelease.batch_refines_fips205` gives the complete resulting slice
  using `Spec.Fips205.verify` at SHAKE-128s. The old output bits are
  arbitrary; the output slice must have the same length as the inputs,
  as required by the Rust API. Messages and contexts are independent
  slices, and oversized contexts give false for that item.
  `batch_item_refines_fips205` gives the decision at any in-bounds index.
  `batch_length_mismatch` proves the assertion failure on a wrong-sized
  output slice.
- `SlhRelease.verify_refines_fips205` proves the single-item step from
  the same generated functions, including message framing, SHAKE256,
  FORS, WOTS+, XMSS and the hypertree. Keys and signatures are typed;
  their byte encodings are Lean observations, not a claim about parsing.

## Reproduction

Use Charon `9e193f0317dacc822cc864c1798b117c70dcf7df` and Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the patch series through
0043. Use the matching Lean backend. Cache the Gate A dependencies and
check out sponges at `af5e998942768da49ab1abc1f825842e049946a7`.

From this directory on x86-64 Linux:

```sh
export CHARON=/path/to/charon
export AENEAS=/path/to/phase10-stdlib-aeneas
export SPONGES_DIR=/path/to/sponges
export LEAN_NUM_THREADS=2
./extract.sh --check
mkdir -p .lake
ln -s /path/to/patched/aeneas .lake/aeneas
lake --wfail build
lake env lean Audit.lean
```

Omit `--check` to regenerate only `Release/Types.lean` and
`Release/Funs.lean`. The script copies the harness to a temporary Cargo
workspace, refers to the original crate by path and substitutes the local
Keccak dependency there. No call exclusions or edits to the generated
Lean files are used. The comparison covers both generated files, not
the handwritten external modules.

## Interpretation

The model assumes the Rust compiler, Charon and Aeneas translations,
Aeneas's Lean library models, the concrete definitions in
`TypesExternal` and `FunsExternal`, and the specification in
`../../../proofs/Spec`. This includes the representation of byte order,
array and iterator callbacks and their captured environments. The two
feature caches are read after initialization with the scalar selection.
The proof does not cover probing, concurrent cache access, or execution
on a wider backend. Unsupported SIMD memory operations and raw pointer
helpers return a panic result.

The external modules implement the three type and 61 function requests
from this extraction. The batch digit and chain loops also need two
specializations: taking from a shared byte iterator does not produce a
mutable writeback, and reversing an inclusive range supplies the two
standard iterator dictionaries. Both are scoped to the generated crate.
A local re-export resolves `ok` to the result constructor in the backend
implementation rather than the similarly named field projection.

The scalar backend has one lane. Even for a multi-element batch the
extracted group loop processes at most 16 items at a time, then writes
back the mutable subslice. The proof tracks the prefix already written
across these iterations and the inner scalar loop. It does not assume
that a batch consists of just one group. Group compaction and lockstep
hashing on wider backends are not part of the theorem.

`Audit.lean` checks the dependencies of the two extracted roots and
the theorems in every imported Release module, rejecting anything beyond
`propext`, `Classical.choice` and `Quot.sound`.
