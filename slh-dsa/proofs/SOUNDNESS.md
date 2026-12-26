# SLH-DSA Proof Soundness & TCB Ledger

This ledger classifies every SLH-DSA verification claim in `slh-dsa/proofs/` and `tempoxyz/VCVio`.

## Categories

| Term | Meaning |
|---|---|
| **proved** | Accepted by Lean 4's kernel from only `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero custom axioms, no `native_decide`/`bv_decide`). |
| **modeled** | Proved in Lean 4 over a hand-written functional/trace model rather than extracted Rust MIR or compiled machine code. |
| **checked** | Verified by an automated script/gate without a Lean theorem. |
| **tested** | Exercised on finite test vectors / ACVP / differential tests. |
| **assumed** | Unproved hypothesis or trusted external component. |

## Claim Inventory

| Component / Claim | Status | Location | Scope & Limitations |
|---|---|---|---|
| Extracted Rust MIR refinement (`slh-dsa` SHAKE128s/SHA2-128s verify, decode, chains, FORS/WOTS+, XMSS/HT) | **proved** | `slh-dsa/proofs/lean-extracted/` (62 extracted theorems) | Charon + Aeneas extraction against `VCVio` spec; trusts Charon/Aeneas translation. |
| Stack optimization & safety proofs (B1/B2 `ParLanesSize1600` & `first_block_iter`, D1–D4 batch verify / 7-key sibling / `HypertreeCache` corruption safety / `rayon` schedule invariance, CPUID dispatch, `CtProg` non-interference) | **modeled** | `slh-dsa/proofs/lean-extracted/SlhDsaExtracted/StackEquiv.lean` (18 theorems) | Proved in Lean over models of the B1/B2 and D1–D4 optimizations; extraction drift check skipped until `sponges` B1/B2 lands upstream. |
| Live `slh-dsa` x86-64 ELF + binary CT trace (`sk_ct_eq`) | **proved** | `slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/` | 278 B, 82 insns ELF verified via Janus + reproducible double-build + 3,029 differential tests. |
| Ported `rust-pq` ELF baselines (Keccak scalar/AVX-512, SHA-NI, freestanding SLH-DSA keygen harness) | **proved** | `slh-dsa/proofs/lean-bin-x86/{keccak-permute,keccak-avx512,sha256-shani,slhdsa-harness}/` | Pinned ELF bytes via Janus; reference baselines, not live RustCrypto `slh-dsa` sign/verify ELFs. |
| ACVP keygen/sign/verify & canonical/panic-free tests | **tested** | `slh-dsa/tests/` | Covers all 12 FIPS 205 parameter sets + `--features parallel` + `HypertreeCache`. |

## Trusted Computing Base (TCB)

1. Lean 4 kernel (`v4.36.0` for `lean-extracted/`; `v4.34.1` for `lean-bin-x86/`).
2. Charon + Aeneas Rust-to-Lean extractor (with local patches in `aeneas-patches/`).
3. Janus x86-64 ISA semantics (for `lean-bin-x86/`).
4. `rustc` / LLVM codegen outside the Janus-verified ELF fixtures.
5. Hardware microarchitecture (speculation, cache-line/prefetch side channels not modeled).
