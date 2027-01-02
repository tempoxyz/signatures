# ML-DSA-65 scalar release key generation

This standalone package relates the unfiltered release-MIR root
`ml_dsa_gate_a.keygen65` to `Spec.Fips204.keyGenInternal mlDsa65`
(Algorithm 6). The outputs are the 1952-byte public key and the
4032-byte **expanded** signing key. The input is a 32-byte seed.

## Results

- `MlRelease65.keygen65_of_samples` proves that the root returns
  `ok (pk, sk)` and the reference returns `some (wire pk, wire sk)`
  whenever both reference samplers complete. The premise mentions only
  the reference seed expansion, `expandA` and `expandS`.
- `keygen65_refines_fips204` transfers every successful reference
  result to the root, with no additional premises. `samples_iff` equates
  sampler completion with reference success. `keygen65_iff` characterizes
  the reference graph by completion and the extracted result together.
- The specification allows 65536 draws for each polynomial: three bytes
  per draw for the 30 matrix entries, one byte for each draw for the
  11 secret polynomials. On exhaustion it returns `none`; the Rust loops
  continue. This proof does not assert completion for all seeds or
  characterize what happens after exhaustion.
- `zero_example` proves agreement on the all-zero seed. `kat_example`
  checks both entire encodings for the first ML-DSA-65 case in
  [key-gen.json](../../tests/key-gen.json) (vsId 42, tgId 2, tcId 26).
  `Release/Kat.lean` stores the seed and keys as little-endian integers.
  Both checks use `decide +kernel` and the existing
  `MlDsaGateB.WitnessFast.keyGen_eq` proof to evaluate the shared spec;
  neither example is an assumption of the general result.

## Proof and interpretation boundary

The SHAKE256 input ends in 06 05. Matrix expansion visits all 6 × 5
entries, column byte first. The η = 4 sampler checks the two nibbles,
including the last-slot rule, the 272-byte initial read and refills.
Nonces 0 through 4 fill the first vector; 5 through 10 fill the
second. Distinct extracted transforms cover the two vector sizes.
The proof checks the 5-term wide dot product with no subtraction, inverse
transform, addition, rounding, 6 public rows, public-key hash, signing-key
serialization, cached transforms and verifying-key recovery.

As in [ML-DSA-44](../lean-release-keygen/TRUSTED.md), the trusted
translation boundary includes Charon, patched Aeneas and its Lean library.
`TypesExternal` and `FunsExternal` give concrete interpretations for the
11 external types and 146 external functions, not general Rust library
correctness proofs. The same iterator, clone, byte conversion and fixed
portable-cache interpretations apply. Cache loads return zero and stores
must preserve zero; first-use detection and concurrency are out of scope.
Dormant x86 intrinsics, raw-pointer operations, uninitialized-storage
helpers and unused batch adapters return panic errors. The unreachable
hint returns an undefined-operation error.

In particular, the three monomorphic signed-row collection calls carry
unit captures, not executable callbacks. The adapters check the centered
range and pack the remaining rows directly (5 and 6 rows of 128 bytes
at 4 bits, 6 rows of 416 bytes at 13 bits). `Codec.collect_refines`
proves agreement with the spec for in-range rows, not equivalence with
the separately emitted per-polynomial callback bodies. Six checked
length instances supply erased indices to the backend concatenation.
The theorem is for scalar, no-default-features release MIR, not other
features, the normal workspace lockfile, machine code or the compiler.

## Reproduce

Use x86-64 Linux, Lean 4.36.0, Charon
`9e193f0317dacc822cc864c1798b117c70dcf7df` (nightly-2026-09-17),
and Aeneas `2e3d4488280bb8a95411db81019a7854a784861f` with the ML-DSA
patch series through 0043, including its Lean backend. The Gate A lockfile pins Keccak to
`ff08932283cecfb1a9639ac307ca1691acea15e1`.

```sh
export LEAN_NUM_THREADS=2
./extract.sh --check
lake --wfail build
lake env lean Audit.lean
```

The script uses a temporary Gate A harness and Keccak patch, Charon
`--monomorphize`, Cargo `--release` and Aeneas `-lean-mono -abort-on-error`.
It removes its scratch directory and target on exit. Without `--check`
it replaces only `Release/Types.lean` and `Release/Funs.lean`. Both
files are unedited. Only the latter has a local whitespace exception.
The packages use separate Lean environments because the generated names
overlap. Relative links share sources, not compiled proofs: Lake checks
them against this extraction. The audit checks the root and all theorems
in `MlRelease65`, `MlRelease` and `ReleaseAdapters`, including private
helpers, against `propext`, `Classical.choice` and `Quot.sound`.
