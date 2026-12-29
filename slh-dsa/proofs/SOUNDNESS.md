# SLH-DSA Proof Soundness & TCB Ledger

This ledger classifies every SLH-DSA verification claim in `slh-dsa/proofs/` and `tempoxyz/VCVio`. All proofs cover `tempoxyz/signatures`'s `slh-dsa` crate or the underlying FIPS 205 / VCVio / QROM specifications, with zero `sorry`, zero custom axioms, and zero `bv_decide` anywhere in `slh-dsa/proofs/`.

## Categories

| Term | Meaning |
|---|---|
| **proved** | Accepted by Lean 4's kernel from only `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom axioms, no `native_decide` / `bv_decide`). |
| **modeled** | Proved in Lean 4 over a hand-written functional/trace model rather than extracted Rust MIR or compiled machine code. |
| **checked** | Verified by an automated script/gate without a Lean theorem. |
| **tested** | Exercised on finite test vectors / ACVP / differential tests. |
| **assumed** | Unproved hypothesis or trusted external component. |

## Claim Inventory

| Component / Claim | Status | Location | Scope & Limitations |
|---|---|---|---|
| Extracted Rust MIR refinement (`tempoxyz/signatures` `slh-dsa` SHAKE128s/SHA2-128s verify, decode, chains, FORS/WOTS+, XMSS/HT, `ct_eq`, serialization) | **proved** (snapshot) | `slh-dsa/proofs/lean-extracted/` (62 audited theorems) | Proved over a pre-`b2/first-block-iter` portable (`keccak_backend = "soft"`) Charon + Aeneas snapshot of `slh-dsa/src/` (containing earlier `run_first_block`/`find_next_chain` helpers). Live re-extraction against current `pq/main` succeeds in Charon but is blocked in Aeneas by 5 issues: `get_par_f1600_first_block` fn-ptr, `shake::{load,store}` chunk-`zip` internal error, `Many::run` & `Chains::run` loop fixed points, and `HInput::children` non-endable abstraction. Trusts Charon/Aeneas translation and transparent external models in `TRUSTED.md`. |
| Stack optimization & safety proofs (B1/B2 `ParLanesSize1600` & `first_block_iter`, D1–D4 batch verify / 7-key sibling / `HypertreeCache` corruption safety / `rayon` schedule invariance, CPUID dispatch, `CtProg` non-interference) | **modeled** | `slh-dsa/proofs/lean-extracted/SlhDsaExtracted/StackEquiv.lean` (18 theorems) | Proved in Lean over hand-written models of the B1/B2 and D1–D4 optimizations, not yet connected to live extracted `pq/main` MIR. |
| Live `slh-dsa` x86-64 ELF + binary CT trace (`SigningKey::<Shake128s>::ct_eq`) | **proved** | `slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/` (8 headline theorems) | 278 B, 82 insns ELF compiled from `tempoxyz/signatures/slh-dsa`, verified via Janus x86-64 semantics + reproducible double-build + 3,029 differential tests + 4 negative controls. |
| AWS-LC vs Rust x86-64 ELF ADRS fixture kernel equivalence & live cross-ELF `sign`/`verify` | **proved** (ADRS fixture kernels) / **tested** (live `sign`/`verify`) | `slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/` | 2 Janus ELF-to-ELF equivalence theorems (`adrs_wots`, `adrs_fors`, axioms `{propext, Quot.sound}`) compare standalone C/Rust fixture kernels (`fixture_c/`, `fixture_rs/`), **not** live `slh-dsa/src/address.rs`; full `sign`/`verify` in `sign_verify_equiv/` differentially tests live compiled `slh-dsa` against AWS-LC `libcrypto.a`. |
| Live `slh-dsa` vs `pyca/verified-garbage` cross-ELF differential equivalence | **tested** | `slh-dsa/proofs/lean-bin-x86/slhdsa-vg-equiv/` | Differential keygen/sign/verify/batch-verify tests across 4 parameter sets. |
| Executable FIPS 205 Lean 4 spec + classical VCVio EUF-CMA/SUF-CMA reductions + QROM security proofs | **proved** | `slh-dsa/proofs/{lean/Spec,security,quantum}/` | Pure specification-level and VCVio security proofs (zero `sorry`, zero `bv_decide`); ACVP vector cross-check in `lean/SpecTest.lean` against `vectors/`. |
| ACVP keygen/sign/verify & canonical/panic-free tests | **tested** | `slh-dsa/tests/` | Covers all 12 FIPS 205 parameter sets + `--features parallel` + `HypertreeCache`. |

## Trusted Computing Base (TCB)

1. Lean 4 kernel (`v4.36.0` for `lean-extracted/`, `lean/`, `security/`, `quantum/`; `v4.34.1` for `lean-bin-x86/`).
2. Charon + Aeneas Rust-to-Lean extractor (with local patches in `aeneas-patches/`) and transparent external models in `lean-extracted/TRUSTED.md`.
3. Janus x86-64 ISA semantics (for `lean-bin-x86/`).
4. `rustc` / LLVM codegen outside the Janus-verified ELF fixtures.
5. Hardware microarchitecture (speculation, cache-line/prefetch side channels not modeled).
