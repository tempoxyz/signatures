# ML-DSA Proof Soundness & TCB Ledger

This ledger classifies every ML-DSA verification claim in `ml-dsa/proofs/` and `tempoxyz/VCVio`
using explicit categories so reviewers can distinguish kernel-checked theorems from models,
tests, and assumptions.

## Categories

| Term | Meaning |
|---|---|
| **proved** | Accepted by Lean 4's kernel from only `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom axioms, no `native_decide`/`bv_decide`). |
| **modeled** | Proved in Lean 4 over a hand-written functional/trace model rather than extracted Rust MIR or compiled machine code. |
| **checked** | Verified by an automated script/gate without a Lean theorem (e.g., forbidden-token ban, double-build ELF hash check). |
| **tested** | Exercised on finite test vectors / ACVP / differential test cases. |
| **assumed** | Unproved hypothesis or trusted external component. |

## Claim Inventory

| Component / Claim | Status | Location | Scope & Limitations |
|---|---|---|---|
| FIPS 204 ML-DSA-44/65/87 functional correctness | **proved** | `ml-dsa/proofs/lean/MlDsa/Proofs/Theorems.lean` | Pure Lean spec (`Spec/`); all 3 parameter sets. |
| Extracted Rust MIR refinement (`ml-dsa`, incl. `verify_internal` ↔ `VCVio` byte-level FIPS 204) | **proved** | `ml-dsa/proofs/lean-extracted/` (95 theorems) + `aeneas-patches/0034` | Charon + Aeneas extraction (`-feature-gates`) of `ml-dsa` Rust code (`VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio`) against `VCVio` `MLDSA.Concrete.pureShake.verifyInternalBytes` under `--cfg keccak_backend="soft"`, with explicit `TargetFeature.require ["avx2"]` / `["xsave"]` gates; trusts Charon/Aeneas translation. Refactoring `sampling/parallel.rs` unblocked post-C12 full-crate Aeneas extraction (480/481 transparent functions); only `MaybeUninit` remains untranslated. |
| Extracted AVX-512F full 256-coeff NTT & 8-way parallel sampling MIR equivalence (58 live functions) | **proved** | `ml-dsa/proofs/lean-avx512/` + `ml-dsa/proofs/extract-avx512/` + `aeneas-patches/0033` | Live Charon (`--preset=aeneas`) + Aeneas (`-core-arch -feature-gates`) MIR extraction of 58 transparent functions with zero `FunsExternal` and 18 audited standard-axiom theorems (`check.py` 3/3 PASS): 10 kernel specs (`Specs.lean`), full 8-layer 256-coeff forward & inverse AVX-512F NTT + short-pair scalar equivalence (`NttEquiv.lean`: `fwd_short_pair_equiv_scalar`, `inv_short_pair_equiv_scalar`, `avx512_ntt_256_equiv_scalar`, `avx512_ntt_inverse_256_equiv_scalar`), and 8-way parallel vs serial SHAKE128 absorb + AVX-512F 8×8 `u64` lane-slice transpose equivalence (`ParallelSamplingEquiv.lean`: `transpose_8x8_regs_equiv_serial`, `shake128_init_8_lanes_spec`, `shake128_init_1_serial_spec`, `parallel_expand_a_8_equiv_serial`). |
| Stack optimization equivalences (C0–C12, `#1615` state setup, `#1611` early-abort declassification, canonical encoding injectivity) | **modeled** | `ml-dsa/proofs/lean/MlDsa/Proofs/StackEquiv.lean` | Proved in Lean over models of the Rust optimizations (including C12 Shoup/ring-buffer batching); full-crate MIR re-extraction awaits Aeneas ADT-nested-mut-borrow support. |
| Constant-time trace non-interference (`CtM`) | **modeled** | `ml-dsa/proofs/lean/Ct/Model.lean`, `Ct/Theorems.lean` | Hand-written monadic trace model; does **not** prove MIR or LLVM machine-code CT. |
| Compiled x86-64 ELF correctness & CT trace (8 scalar GPR kernels) | **proved** | `ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/` | 8 compiled Rust x86-64 ELF kernels via Janus (Lean `v4.34.1`): `mldsa_butterfly`, `mldsa_high_bits_{44,6587}`, `mldsa_use_hint_{44,6587}`, `mldsa_mod_plus_minus`, `mldsa_power2round`, `mldsa_norm_reaches` (last two proved mechanically via `janus64_run`); 24 audited theorems, 227,484 native cases. |
| Compiled x86-64 AVX-512 EVEX ZMM ELF correctness & CT trace (4 live-linked kernels) | **proved** | `ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/` + `x86-oracle/` | 4 live-linked `ml-dsa` (`features = ["proof-harness"]`) AVX-512 EVEX ZMM ELF kernels (307B `.text` + 24B `.rodata` verified byte-for-byte against ELF): `mldsa_shoup_butterfly_avx512` (111B @ `0x201340`), `mldsa_inv_butterfly_avx512` (111B @ `0x201290`), `mldsa_reduce_avx512` (49B @ `0x201300`), `mldsa_canonical_centered_avx512` (36B @ `0x201260`, masked `vmovdqu32 (%rdi){%k1}`). 51 kernel-checked decodes + 10 audited headline theorems (`check.py` 4/4 PASS) + Zen 4 silicon differential oracle (`x86-oracle/check.py` 5/5 PASS: 1,500 512-bit vectors + 128 EVEX probes bit-exact vs AMD EPYC 9554). Does not yet cover full `sign_internal`/`verify_internal` ELF. |
| EUF-CMA / multi-user / QROM-native signing-query reductions | **proved** (with hypotheses) | `Verified-zkEVM/VCVio` PRs `#1635`, `#1636`, `#1638`, `#1639` | Byte-level FIPS 204 verifier (`#1635`), concrete laws (`#1636`), key-recovery (`#1638`), and multi-user reductions (`#1639`); all 4 PRs green on upstream `main`. |
| Cross-implementation equivalence vs AWS-LC & `verified-garbage` | **proved** (AWS-LC kernels) / **tested** (full sign & verify) | `mldsa-awslc-equiv/`, `mldsa-vg-equiv/` | Formal Janus x86-64 ELF-to-ELF kernel theorems vs AWS-LC (`butterfly`, `high_bits_{44,6587}`); byte-exact keygen, deterministic sign, bidirectional verify, batch verify, and negative controls against both AWS-LC and `pyca/verified-garbage` (`f1694e00`). `verified-garbage` emits monolithic AVX-512 `naked_asm!` rather than standalone scalar GPR symbols, so its full-algorithm equivalence is validated via live cross-ELF differential testing rather than Janus scalar kernel proofs. |
| ACVP / Wycheproof / canonical & panic-free tests | **tested** | `ml-dsa/tests/` | Finite corpus + differential tests across `scalar`, `avx2` (4-lane Keccak + AVX2 NTT), and `avx512`. |

## Trusted Computing Base (TCB)

1. Lean 4 kernel (`v4.36.0` for `lean/` & `lean-extracted/`; `v4.34.1` for `lean-bin-x86/`).
2. Charon + Aeneas Rust-to-Lean extractor (for `lean-extracted/`).
3. Janus x86-64 ISA semantics (for `lean-bin-x86/`).
4. `rustc` / LLVM codegen (outside the 8 Janus-verified x86-64 ELF kernels).
5. Hardware microarchitecture (speculation, DMP/GoFetch, reload timing not modeled).
