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
| Extracted Rust MIR refinement (SLH-DSA SHAKE-128s verification, decode, chains, FORS/WOTS+, XMSS/HT, key equality and serialization) | **proved** (committed translation) | `slh-dsa/proofs/lean-extracted/` | The committed Lean files use portable Keccak and the scalar `HashSuite.f_chains` loop. Current extraction selects `cfg(aeneas)` branches, not the production parallel implementation. A pre-0035 control reproduced both committed files after normalization; see the [audit](../../proofs/TCB.md) for the exact control and limits. Trusts Charon/Aeneas and the [external models](lean-extracted/TRUSTED.md). |
| Stack optimization & safety proofs (B1/B2 `ParLanesSize1600` & `first_block_iter`, D1–D4 group-by-PK batch verify / 7-key sibling / `HypertreeCache` bottom-up construction, wire-byte identity & corruption safety / `rayon` schedule invariance, multi-backend CPUID dispatch + mismatch witness, expressive `CtInstr` static taint checker + `ct_eq` + non-vacuity witnesses) | **modeled** | `slh-dsa/proofs/lean-extracted/SlhDsaExtracted/StackEquiv.lean` (26 audited theorems) | Proved in Lean over explicit hand-written functional and trace models (with no assumed `hbatch`/`hcache` hypotheses and explicit non-vacuity witnesses), not yet connected to live extracted `pq/main` MIR. |
| Live `slh-dsa` x86-64 ELF + binary CT trace (`SigningKey::<Shake128s>::ct_eq`) | **proved** | `slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/` (8 headline theorems) | 278 B, 82 insns ELF compiled from `tempoxyz/signatures/slh-dsa`, verified via Janus x86-64 semantics + reproducible double-build + 3,029 differential tests + 4 negative controls. |
| AWS-LC vs Rust x86-64 ELF ADRS fixture kernel equivalence & live cross-ELF `sign`/`verify` | **proved** (ADRS fixture kernels) / **tested** (live `sign`/`verify`) | `slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/` | 2 Janus ELF-to-ELF equivalence theorems (`adrs_wots`, `adrs_fors`, axioms `{propext, Quot.sound}`) compare standalone C/Rust fixture kernels (`fixture_c/`, `fixture_rs/`), **not** live `slh-dsa/src/address.rs`; full `sign`/`verify` in `sign_verify_equiv/` differentially tests live compiled `slh-dsa` against AWS-LC `libcrypto.a`. |
| Live `slh-dsa` vs `pyca/verified-garbage` cross-ELF differential equivalence | **tested** | `slh-dsa/proofs/lean-bin-x86/slhdsa-vg-equiv/` | Differential keygen/sign/verify/batch-verify tests across 4 parameter sets. |
| Executable FIPS 205 Lean 4 spec + classical VCVio EUF-CMA/SUF-CMA standard-model reductions & classical ROM / ideal-compression bounds | **proved** (spec / VCVio level; conditional on primitive games or ideal models) | `slh-dsa/proofs/{lean/Spec,security}/` | Pure specification-level and VCVio security proofs (zero `sorry`, zero `bv_decide`); ACVP vector cross-check in `lean/SpecTest.lean` against `vectors/`. Standard-model theorems reduce forgery to 12 component hash games (hardness of fixed SHA-2/SHAKE is **assumed**). Classical ideal-compression closed bounds cover SHA2-128s/128f (`MIdeal`) and SHA2-192s/192f/256s/256f (`SlhDsaCompressionClassicalWide.lean`). The retired `lean-hw/` symlink tree (80 symlinks) is deprecated and excluded from CI (still tracked in git pending local `git rm`). |
| Quantum chosen-message security reductions (all 12 pure FIPS 205 sets) + SHAKE-128s Rust wire-verifier correspondence | **proved** (conditional reduction) | `slh-dsa/proofs/quantum/Integration/{SlhDsaAllGeneral,SlhDsaFixedPrimitiveWitness,SlhDsaRustQuantum,SlhDsaShakeFixedQuantum}.lean` | Reduces quantum EUF-CMA and SUF-CMA forgery (adaptive classical signing queries) to 12 component hash games on fixed SHA-2/SHAKE (factor ≤ 27). `SlhDsaRustQuantum.lean` connects the Aeneas-extracted SHAKE-128s pure & internal wire verifier (`SlhDsaExtracted.VerifySpec`, snapshot) directly to VCVio's `verifyPureWire`/`verifyInternalWire` and the quantum EUF-CMA/SUF-CMA bounds (and pairs all 6 SHA-2 pure byte schemes with `verifyPureWire`/`verifyInternalWire`). Keygen/signing are not yet extracted in `lean-extracted/`, and concrete hardness of fixed SHA-2/SHAKE in the 12 component games remains **assumed**. |
| Idealized QROM / shared-XOF / shared-compression / ideal-permutation numerical bounds | **proved** (partial / budget-bounded; ideal models only) | `slh-dsa/proofs/quantum/` (see `slh-dsa/proofs/quantum/STATUS.md`) | Explicit numerical quantum forgery bounds are proved only under idealized oracles, 64 KiB encoded-message caps, and specific bounded query/signing budgets — **not** an unconditional full-lifetime QROM proof across all sets: (1) **Shared ideal XOF (SHAKE):** at `2^40` public quantum queries, non-trivial adaptive bounds hold up to `2^27` (128s), `2^30` (128f), `2^48` (192s), `2^51` (192f), and full `2^64` lifetime only for 256s/256f (narrower sets' adaptive randomizer-programming term exceeds 1 at `2^64` signatures); (2) **Two-way quantum ideal Keccak permutation (SHAKE):** proved for **1 signing query** at `2^40` public queries (`2^-19+2^-25`, `2^-51+2^-25`, `2^-83+2^-25`); (3) **Shared ideal compression (SHA-2):** proved at `2^40` public queries for 1 signature across all 6 sets (`2^-39` to `2^-79`) and 2–4 signatures only for the tabulated wide-set entries; (4) **4-component independent QROM (SHA-2):** `2^-22` to `2^-149` at `2^40` public queries and `2^20` signatures. Applying idealized oracle bounds to fixed SHA-2 or Keccak-f[1600] is **assumed**. |
| ACVP keygen/sign/verify & canonical/panic-free tests | **tested** | `slh-dsa/tests/` | Covers all 12 FIPS 205 parameter sets + `--features parallel` + `HypertreeCache`. |

## Trusted Computing Base (TCB)

See the [itemized TCB audit](../../proofs/TCB.md) for the SLH `ctutils` and `sponge_cursor` boundaries,
each hand-written declaration, the common VCVio fork, and the distinct Janus pins.
Only `ml-dsa-extracted-snapshot` is the **pre-C12 snapshot (historical, NOT a claim about shipping code)** suite.
`slh-dsa-extracted` retains its live `scripts/extract.sh --check`; it uses the SLH
patch series through `0032`, not ML patch `0035`. A build with `--cfg aeneas`
and soft Keccak does not verify production parallel implementations.

1. Lean 4 kernel (`v4.36.0` for `lean-extracted/`, `lean/`, `security/`, `quantum/`; `v4.34.1` for `lean-bin-x86/`).
2. Charon + Aeneas Rust-to-Lean extractor (with local patches in `aeneas-patches/`) and transparent external models in [TRUSTED.md](lean-extracted/TRUSTED.md).
3. Janus x86-64 ISA semantics (for `lean-bin-x86/`).
4. `rustc` / LLVM codegen outside the Janus-verified ELF fixtures.
5. Hardware microarchitecture (speculation, cache-line/prefetch side channels not modeled).
