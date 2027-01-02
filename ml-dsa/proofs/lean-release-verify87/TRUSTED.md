# ML-DSA-87 scalar release verifier

This standalone package checks the unfiltered release-MIR root
`ml_dsa_gate_a.verify87` against `Spec.Fips204.verify mlDsa87`.
It does not change the registered suites.

## Reproduce

Use x86-64 Linux, Lean 4.36.0, Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df` and Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA patches
through 0043, including the patched Lean backend. The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`. From this directory:

```sh
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build
lake env lean Audit.lean
```

The script copies the harness into a temporary directory, patches only
that copy, remaps paths, and extracts `crate::verify87` with feature
`verify`, scalar dispatch, monomorphization and release MIR. Aeneas uses
`-lean-mono -abort-on-error`; neither generated file is filtered or edited.
Without `--check` it replaces only `Release/Types.lean` and
`Release/Funs.lean`. Only the latter has an exception for whitespace
emitted by the generator.

The packages are separate Lean environments because the MIR namespaces
coincide. Relative symlinks share source, not compiled theorems: Lake
rechecks those proofs against this package's own generated declarations.
The public results are in `MlRelease87`; `Audit.lean` checks the MIR root
and theorems in this namespace, `MlRelease` and `ReleaseAdapters` (including
private helpers) for dependencies outside `propext`, `Classical.choice`
and `Quot.sound`.

## Coverage

- `verify87_of_samples` gives equality for arbitrary 2592-byte keys,
  4627-byte signatures and message/context slices under `SamplesComplete`.
  This only requires the reference matrix and challenge samplers to
  complete when the public key and norm-checked signature decode.
- `verify87_accepts` requires just reference acceptance, which implies
  sampler completion. Overlong contexts and rejected signatures have
  separate unconditional rejection proofs.
- The decoder checks 7 640-byte, 20-bit response polynomials and a
  75-byte hint index area with 8 row boundaries. Expansion covers
  all 56 entries of the 8 × 7 matrix. Each verification row uses
  7 products and the challenge polynomial of weight 60. The hint
  proof covers the 1025 multiplier, signed one-step adjustment and mask
  modulo 16. The four-bit packer writes exactly 128 bytes into the active
  prefix of a 192-byte buffer. The comparison covers 64 digest bytes.
- `TestVector.computed` checks the first signing attempt in the kernel
  with zero seed and signing randomness, empty context and message byte
  `01`. `accept_example` uses the pure signing correctness theorem from
  Gate B to transfer this vector to the MIR root. `reject_example` uses
  a 256-byte context. The signing proofs are not premises of refinement.

## Boundary

The concrete external definitions model the specialized calls, not a
general-purpose library. The matrix iterator emits 7 column bytes per
row paired with the row byte; the one-lane scheduler reserves lane zero
for the transcript. Portable feature caches are initialized to zero;
stores must preserve that decision. Dormant x86 intrinsics, raw-pointer
operations, uninitialized storage and the wider scheduling initializers
return a panic result. The proofs do not cover other dispatch decisions,
first-use CPU detection, concurrency, or machine code.

The reference limits each matrix polynomial to 65536 triples and each
challenge draw to 65536 bytes. The extracted loops keep drawing. There
is no claim of equality on inputs where the reference exhausts its fuel
and execution reaches those draws.
