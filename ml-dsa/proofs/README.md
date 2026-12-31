# ML-DSA (FIPS 204) Formal Proof Suite

Formal verification and security proof stack for `ml-dsa` (FIPS 204: ML-DSA-44, ML-DSA-65,
ML-DSA-87), built on [VCVio](https://github.com/tempoxyz/VCVio) (pinned in `vcvio.rev`
at `836385b6452c73270942f435f0493415214b3cc7`, branch `integration/signatures`),
[Janus](https://github.com/Giulio2002/Janus)
(pinned at `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`),
[shina-lab/sail-x86](https://github.com/shina-lab/sail-x86)
(pinned in `sail-x86-crosscheck/sail-x86.rev` at `518a8d48c2e6b5d776c0c260022957a08e38ae05`),
and [Aeneas](https://github.com/AeneasVerif/aeneas) (base `2e3d4488280bb8a95411db81019a7854a784861f`
plus `aeneas-patches/0001..0032`).

## Proof Suites & Exact Trust Boundaries

Each directory verifies a distinct artifact; none claims more than its stated artifact and model:

| Directory | Lean Toolchain | Artifact Verified | What Is Proven |
| --- | --- | --- | --- |
| `lean-extracted/` | `v4.36.0` | `ml-dsa-extracted-snapshot` — **pre-C12 snapshot (historical, NOT a claim about shipping code)** (via `extract-harness/` + Charon/Aeneas with `keccak_backend = "soft"`, 390/390 transparent + 239/239 opaque functions) | **95** audited theorems directly on the Lean 4 translation of historical `ml-dsa` Rust code: end-to-end `ml_dsa_65_verify_internal_bytes` refinement and panic freedom against `MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65` (covering `pkDecodeChecked`, `sigDecode`, Keccak/SHAKE128/SHAKE256, `sample_in_ball`, portable `expand_a`, both portable and AVX2 `ntt`/`ntt_inverse`/`dot_minus`, `use_hint`, and `w1` encoding), plus `SigningKey::to_seed`, `ct_eq`, `PartialEq`, and ML-DSA-44/65/87 accessors. Extraction uses `keccak_backend = "soft"` (portable Keccak / `expand_a`), and top-level `verify_internal` assumes x86 `avx2 → avx` plus VCVio's 4096-byte rejection-sampling stream-sufficiency predicates (`expandAWithin4096`, `sampleInBallWithin4096`). All external models are listed in `lean-extracted/TRUSTED.md`. |
| `lean-bin-x86/` | `v4.34.1` | **Compiled live RustCrypto `ml-dsa` x86-64 ELF binary** (pinned by SHA-256 in `fixture.json`) | Functional correctness, non-vacuity, and machine-code constant-time trace independence for 6 exported x86-64 kernels (`mldsa_butterfly`, `mldsa_high_bits_44`, `mldsa_high_bits_6587`, `mldsa_use_hint_44`, `mldsa_use_hint_6587`, `mldsa_mod_plus_minus`) under Janus AMD64 semantics |
| `sail-x86-crosscheck/` | `v4.34.1` | **Janus AMD64 semantics vs `shina-lab/sail-x86`** (Lean transcription of pinned Sail model) | Equivalence theorems between `Janus.Amd64.exec` and Sail x86-64 semantics across every `(mnemonic, width, operand-form)` executed by the 109 instructions in `MldsaX86/Code.lean` |
| `lean/` (`Spec`, `MlDsa`, `Ct`) | `v4.36.0` | **FIPS 204 specification & monadic `CtM` trace model** (hand-transcribed Rust models in `MlDsa/Proofs/` have been retired in favor of `lean-extracted/`) | Pure FIPS 204 Sign/Verify correctness for ML-DSA-44/65/87 (`mldsa44_correctness`, `mldsa65_correctness`, `mldsa87_correctness`) and `CtM` constant-time trace independence (not Rust MIR or binary CT — see `lean-bin-x86/`) |
| `security/` | `v4.36.0` | **VCVio mathematical model** of FIPS 204 ML-DSA | Classical ROM reductions: `Primitives.Laws`, non-vacuity, completeness, perfect HVZK, EUF-CMA, ExpandA-ROM NMA, context-guarded SUF-CMA, BUFF (MBS/S-CEO/S-DEO), multi-user & adaptive-corruption reductions |
| `quantum/` | `v4.36.0` | **VCVio mathematical & QROM model** (`VCVio.Quantum.*`) | Classical-in-quantum ROM embedding, genuine quantum-query QROM parallel preimage bounds for `H` / `H_μ` / `ExpandA`, Fiat-Shamir-with-Abort quantum reprogramming bound, and classical EUF-CMA bounds lifted onto the QROM-embedded classical adversary surface |

## Setup & Verification

```bash
# 1. Setup pinned dependencies under .tools/ (verifies pinned HEAD commits)
./scripts/setup-vcvio.sh
./scripts/setup-janus.sh
./scripts/setup-sail-x86.sh
./scripts/setup-aeneas-lean.sh

# 2. Run fail-closed checks (forbidden-token scan + lake build + #print axioms audit)
./scripts/check-ml-dsa-lean.sh
(cd ../.. && python3 -I -B proofs/gate.py --suite ml-dsa-extracted-snapshot)
./security/scripts/check.sh
./quantum/scripts/check.sh
python3 -I -B lean-bin-x86/mldsa-ntt-x86/check.py
python3 -I -B sail-x86-crosscheck/check_coverage.py
```

The snapshot checks the committed Lean translation, not extraction drift. For the
separate live comparison use `bash scripts/extract.sh --check` with pinned binaries.
See the [itemized TCB audit](../../proofs/TCB.md) for assumptions and cross-checks.

## Trust Base

Every audited headline theorem across `lean/`, `lean-extracted/`, `security/`, `quantum/`,
`lean-bin-x86/`, and `sail-x86-crosscheck/` depends only on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]` (or a subset), with zero `sorry`, `admit`,
custom `axiom`, `opaque`, `native_decide`, or `bv_decide`.
