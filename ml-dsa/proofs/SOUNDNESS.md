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
<<<<<<< 3fd2660e4450309547c0ca5804b41bd8c7748a66
| Extracted Rust MIR refinement (`ml-dsa`, incl. `verify_internal` ↔ `VCVio` byte-level FIPS 204) | **proved** | `ml-dsa/proofs/lean-extracted/` (95 theorems) | Charon + Aeneas extraction of `ml-dsa` Rust code (`VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio`) against `VCVio` `MLDSA.Concrete.pureShake.verifyInternalBytes` under `--cfg keccak_backend="soft"`; trusts Charon/Aeneas translation. Full-crate re-extraction of post-C8/C12 `sampling/parallel.rs` and `verifying/batch.rs` is currently blocked in Aeneas (`SymbolicToPureTypes.ml:334`) on nested mutable borrows inside ADTs (`[Option<&mut [Elem; 256]>; 8]`) and `MaybeUninit`. |
| Extracted AVX-512F NTT / Shoup / Barrett / Montgomery MIR kernels (8 live kernels) | **proved** | `ml-dsa/proofs/lean-avx512/` + `ml-dsa/proofs/extract-avx512/` + `aeneas-patches/0033` | Live Charon (`--preset=aeneas`) + Aeneas (`-core-arch -feature-gates`) MIR extraction of 8 `ml-dsa/src/ntt/avx512.rs` kernels (`canonical_centered`, `canonical`, `reduce`, `pack_montgomery_halves`, `montgomery_reduce`, `mul_splat`, `butterfly_splat`, `inv_butterfly_splat`); zero `FunsExternal`, 10 audited theorems in `MlDsaAvx512/Specs.lean` (`check.py` PASS). |
| Stack optimization equivalences (C0–C12, `#1615` state setup, `#1611` early-abort declassification, canonical encoding injectivity) | **modeled** | `ml-dsa/proofs/lean/MlDsa/Proofs/StackEquiv.lean` | Proved in Lean over models of the Rust optimizations (including C12 Shoup/ring-buffer batching); full-crate MIR re-extraction awaits Aeneas ADT-nested-mut-borrow support. |
| Constant-time trace non-interference (`CtM`) | **modeled** | `ml-dsa/proofs/lean/Ct/Model.lean`, `Ct/Theorems.lean` | Hand-written monadic trace model; does **not** prove MIR or LLVM machine-code CT. |
| Compiled x86-64 ELF correctness & CT trace (8 scalar GPR kernels) | **proved** | `ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/` | 8 compiled Rust x86-64 ELF kernels via Janus (Lean `v4.34.1`): `mldsa_butterfly`, `mldsa_high_bits_{44,6587}`, `mldsa_use_hint_{44,6587}`, `mldsa_mod_plus_minus`, `mldsa_power2round`, `mldsa_norm_reaches` (last two proved mechanically via `janus64_run`); 24 audited theorems, 227,484 native cases. |
| Compiled x86-64 AVX-512 EVEX ZMM ELF correctness & CT trace (`mldsa_shoup_butterfly_avx512`) | **proved** | `ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/` | Compiled Rust x86-64 EVEX ZMM Shoup butterfly ELF (111 bytes, 18 EVEX/x86-64 instructions at `0x201250..0x2012be`, `vpmuldq`/`vpmulld`/`vpternlogd 0xF8`/`vpsrlq`/`vpaddd`/`vpsubd`) proved directly under Janus AMD64 EVEX semantics: 18 kernel-checked decode theorems + `shoupMul_int_eq` + `mldsa_shoup_butterfly_avx512_correct` + `mldsa_shoup_butterfly_avx512_ct_trace` (`check.py` 4/4 PASS). Does not yet cover full `sign_internal`/`verify_internal` ELF. |
=======
| Extracted Rust MIR refinement (`ml-dsa`, incl. `verify_internal` ↔ `VCVio` byte-level FIPS 204) | **proved** | `ml-dsa/proofs/lean-extracted/` (95 theorems) | Charon + Aeneas extraction of `ml-dsa` Rust code (`VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio`) against `VCVio` `MLDSA.Concrete.pureShake.verifyInternalBytes`; trusts Charon/Aeneas translation. Post-C8/C10 `CoSched`/`avx512` paths await Aeneas closure/chunk support. |
| Stack optimization equivalences (C0–C9, `#1615` state setup, `#1611` early-abort declassification, canonical encoding injectivity) | **modeled** | `ml-dsa/proofs/lean/MlDsa/Proofs/StackEquiv.lean` | Proved in Lean over models of the Rust optimizations; not yet re-extracted from post-C8 MIR. |
| Constant-time trace non-interference (`CtM`) | **modeled** | `ml-dsa/proofs/lean/Ct/Model.lean`, `Ct/Theorems.lean` | Hand-written monadic trace model; does **not** prove MIR or LLVM machine-code CT. |
| Compiled x86-64 ELF correctness & CT trace (8 kernels) | **proved** | `ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/` | 8 compiled Rust x86-64 ELF kernels via Janus (Lean `v4.34.1`): `mldsa_butterfly`, `mldsa_high_bits_{44,6587}`, `mldsa_use_hint_{44,6587}`, `mldsa_mod_plus_minus`, `mldsa_power2round`, `mldsa_norm_reaches` (last two proved mechanically via `janus64_run`); 24 audited theorems, 227,484 native cases. Does not yet cover full `sign_internal`/`verify_internal` ELF. |
>>>>>>> ba36e301614c5a7052f27f2b18fc914fc3bdef22
| EUF-CMA / multi-user / QROM-native signing-query reductions | **proved** (with hypotheses) | `Verified-zkEVM/VCVio` PRs `#1635`, `#1636`, `#1638`, `#1639` | Byte-level FIPS 204 verifier (`#1635`), concrete laws (`#1636`), key-recovery (`#1638`), and multi-user reductions (`#1639`); all 4 PRs green on upstream `main`. |
| Cross-implementation equivalence vs AWS-LC & `verified-garbage` | **proved** (AWS-LC kernels) / **tested** (full sign & verify) | `mldsa-awslc-equiv/`, `mldsa-vg-equiv/` | Formal Janus x86-64 ELF-to-ELF kernel theorems vs AWS-LC (`butterfly`, `high_bits_{44,6587}`); byte-exact keygen, deterministic sign, bidirectional verify, batch verify, and negative controls against both AWS-LC and `pyca/verified-garbage` (`f1694e00`). `verified-garbage` emits monolithic AVX-512 `naked_asm!` rather than standalone scalar GPR symbols, so its full-algorithm equivalence is validated via live cross-ELF differential testing rather than Janus scalar kernel proofs. |
| ACVP / Wycheproof / canonical & panic-free tests | **tested** | `ml-dsa/tests/` | Finite corpus + differential tests across `scalar`, `avx2` (4-lane Keccak + AVX2 NTT), and `avx512`. |

## Trusted Computing Base (TCB)

1. Lean 4 kernel (`v4.36.0` for `lean/` & `lean-extracted/`; `v4.34.1` for `lean-bin-x86/`).
2. Charon + Aeneas Rust-to-Lean extractor (for `lean-extracted/`).
3. Janus x86-64 ISA semantics (for `lean-bin-x86/`).
4. `rustc` / LLVM codegen (outside the 8 Janus-verified x86-64 ELF kernels).
5. Hardware microarchitecture (speculation, DMP/GoFetch, reload timing not modeled).
