# Upstream PR Plan — Tempo RustCrypto Forks

This document lists the single-purpose, upstream-ready branches maintained on Tempo's forks (`tempoxyz/sponges` and `tempoxyz/signatures`), in the order we propose opening them against `RustCrypto/sponges` and `RustCrypto/signatures`.

All measurements below were collected on dedicated x86-64 hardware pinned with `taskset -c 2` (`rustc 1.100.1`):
- **Intel**: `Intel(R) Xeon(R) Platinum 8488C` (Sapphire Rapids, AVX2 + AVX-512, `c7i.12xlarge`)
- **Zen 4**: `AMD EPYC 9R14 96-Core Processor` (Zen 4, AVX2 + AVX-512, `c7a.metal-48xl`)

> **End-state branches (`pq/main`)**: Each fork has a `pq/main` branch constructed reproducibly as `upstream/master` + carried upstream PRs + our `upstream/*` branches + fork-only proof suites and CI.
> **Audit reference tags (immutable)**:
> - `tempoxyz/sponges`: `audit-ref/keccak-first-block` (`9ea7f77`)
> - `tempoxyz/signatures`: `audit-ref/slh-dsa-shake-fused-block` (`179a79a`), `audit-ref/ml-dsa-combined-avx2-full` (`4963b51`)

---

## 1. `keccak` (`RustCrypto/sponges`, base: `master` `049bdb8`, keccak 0.2.4)

| Order | Branch | What it changes | Depends on | Diff size | `unsafe` | Measured effect (Intel / Zen 4) | Overlap with upstream | Lean proof coverage | Status |
|---|---|---|---|---|---|---|---|---|---|
| K1 | [`upstream/keccak/avx512-times8`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/avx512-times8) (`e9a2ac6`) | Add 8-state AVX-512F parallel Keccak-f[1600] backend | `upstream/master` | +265 / -25 (3 files) | **yes** (AVX-512F intrinsics) | `keccak_par_f1600_x8` vs `0.2.4` (4-way AVX-512VL): 472 -> **386 ns** Intel (**1.22x**) / 500 -> **474 ns** Zen 4 (**1.06x**); combined with `0.2.2 -> 0.2.4` bump, SLH-DSA-SHAKE-128s verify drops 676.9 -> **142.2 µs** Intel / 865.3 -> **197.4 µs** (`0.2.4`) / **202.4 µs** (K1) on EPYC 9554 Zen 4 | None (upstream #133 is 4-way AVX-512VL; K1 adds 8-way AVX-512F) | Binary x86-64 AVX-512 baseline (`KeccakAvx`, 10 thms); `soft` backend Aeneas-extracted (`KeccakExtracted`, 10 thms) | **open upstream** (`RustCrypto/sponges#145`) |
| K2 | [`upstream/keccak/par-lanes`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/par-lanes) (`496fd7a`) | Add lane-sliced parallel permutation API (`ParLanes1600` / `get_par_f1600_lanes`) | K1 | +142 / -0 (5 files) | **yes** (AVX2/AVX-512 load/store) | SLH-DSA-SHAKE-128s verify: 142.2 -> **129.4 µs** Intel (-9.0%) / 176.7 -> **164.1 µs** Zen 4 (-7.1%); ML-DSA-65 verify: -5.1 µs Intel / -3.6 µs Zen 4 | None (new public API in `keccak`) | Functional FIPS 202 spec + live ELF `KeccakX86` (13 thms) | **needs maintainer decision** (public API shape for `ParLanes1600`) |
| K3 | [`upstream/keccak/first-block`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/first-block) (`4dbaa8b`) | Add parallel first-block sponge helper (`get_par_f1600_first_block`) | K2 | +206 / -4 (6 files) | **yes** (AVX2/AVX-512 load/store) | SLH-DSA-SHAKE-128s verify: 129.4 -> **117.3 µs** Intel (-9.4%) / 164.1 -> **148.9 µs** Zen 4 (-9.3%) | None (new public API in `keccak`) | Functional FIPS 202 spec (`ShakeFusedBlock`, 7 thms) | **needs maintainer decision** (public API shape for first-block helper) |
| K4 | [`upstream/keccak/two-rounds-unroll`](https://github.com/tempoxyz/sponges/tree/upstream/keccak/two-rounds-unroll) (`b3feb59`) | Unroll x86 parallel Keccak backends two rounds per loop iteration | K3 | +15 / -3 (2 files) | **no** | SLH-DSA-SHAKE-128s verify: 117.3 -> **115.8–118.8 µs** Intel / 148.9 -> **142.6–142.9 µs** Zen 4 (-4.1%) | None | Functional FIPS 202 spec | **ready** (after K1–K3) |

---

## 2. `slh-dsa` (`RustCrypto/signatures`, base: `master` `e63028c` — includes merged #1533)

All 6 remaining branches have **zero `unsafe` code** (workspace `unsafe_code = "forbid"`). Baseline pre-#1533 `master` (`58f1e03`) SLH-DSA-SHAKE-128s verify: **755.3 µs** Intel / **879.4 µs** Zen 4; post-#1533 `master` (`e63028c`): **725.0 µs** Intel / **811.3 µs** Zen 4.

| Order | Branch | What it changes | Depends on | Diff size | `unsafe` | Measured SLH-DSA-SHAKE-128s verify (Intel / Zen 4) | Overlap with upstream | Lean proof coverage | Status |
|---|---|---|---|---|---|---|---|---|---|
| ~~S1~~ | Merged upstream as **#1533** (`e63028c`) | Batch WOTS+ chains through `keccak` parallel backends | — | — | **no** | **725.0 µs** Intel (-4.0%) / **811.3 µs** Zen 4 (-7.7%) | Merged on `master` | Functional Lean model (`slh-dsa/proofs/lean`, 378 thms); VCVio ROM/QROM | **merged** |
| S2 | [`upstream/slh-dsa/batched-fors`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/batched-fors) (`a18ea92`) | Batch FORS leaf and tree hashing through `keccak` parallel backends | `upstream/master` | +248 / -26 (3 files) | **no** | **754.0 µs** Intel / **874.9 µs** Zen 4 (enables AVX-512x8 scaling; minor unseeded sig-weight variance) | Conflicts with **#1551** in `slh-dsa/src/fors.rs` + `wots.rs` | Functional Lean model | **ready** |
| S3 | [`upstream/slh-dsa/words-leaves-refactor`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/words-leaves-refactor) (`3bf3555`) | Build SHAKE inputs as Keccak words; generate WOTS+ keys & XMSS levels in 8-leaf batches | S2 | +209 / -143 (4 files) | **no** | **777.9 µs** Intel / **820.7 µs** Zen 4 (prerequisite for S4–S7; speeds up keygen/sign) | `xmss.rs` auto-merges cleanly with **#1551**; inherits `fors.rs`/`wots.rs` conflict | Functional Lean model | **ready** (after S2) |
| S4 | [`upstream/slh-dsa/longest-first-single-state`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/longest-first-single-state) (`04a8d44`) | Schedule WOTS+ chains longest-first and compute single SHAKE hashes on one Keccak state | S3 | +58 / -35 (1 file) | **no** | **676.9 µs** Intel (-10.4% vs pre-#1533) / **781.7 µs** Zen 4 (-11.1%) | Zero new file overlaps with **#1551** (only `hashes/shake.rs`) | Functional Lean model | **ready** (after S3) |
| S5 | [`upstream/slh-dsa/avx512-eight-state`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/avx512-eight-state) (`4d5ea0e`) | Bump `keccak` from `0.2.2` (scalar) to `0.2.4` + K1 (8-state AVX-512F); no `.rs` changes | S4 + **keccak 0.2.4 / K1** | +7 / -5 (2 files) | **no** | **142.2 µs** Intel / **176.7 µs** Zen 4 (note: ~4.4x of this jump is `keccak 0.2.2 -> 0.2.4` 4-way AVX-512VL; K1 adds 1.22x on `keccak_par_f1600_x8` on Intel and ~1.06x on Zen 4) | Zero new overlaps with **#1551** | Covered once K1 releases (no `slh-dsa` code PR needed) | **blocked on** K1 release |
| S6 | [`upstream/slh-dsa/lane-sliced-chains`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/lane-sliced-chains) (`5cc86d5`) | Keep WOTS+ chain states lane-sliced across permutations via `ParLanes1600` | S5 + **K2** | +52 / -22 (3 files) | **no** | **129.4 µs** Intel (**5.8x**) / **164.1 µs** Zen 4 (**5.4x**) | Zero new overlaps with **#1551** (`hashes/shake.rs` only) | Functional Lean model | **blocked on** K2 release |
| S7 | [`upstream/slh-dsa/first-block`](https://github.com/tempoxyz/signatures/tree/upstream/slh-dsa/first-block) (`25610ce`) | Hash single-block SHAKE inputs via `keccak`'s parallel first-block function | S6 + **K3** | +88 / -78 (3 files) | **no** | **117.3 µs** Intel (**6.4x**) / **148.9 µs** Zen 4 (**5.9x**); **115.8–118.8 µs** Intel / **142.6–142.9 µs** Zen 4 with K4 | Zero new overlaps with **#1551** (`hashes/shake.rs` only) | `ShakeFusedBlock` Lean proof (7 thms) | **blocked on** K3 release |

> **Ordering note**: S3 (`words-leaves-refactor`) precedes S4 (`longest-first-single-state`) because `Shake::direct` in S4 reads `self.pk_seed: [u64; 4]`, `RATE = 17`, and `store(&state[..n], &mut out)` introduced in S3. S5 precedes S6 to match K1 -> K2 -> K3 linearly.
> **Note on Issue #1542 / HBSS (#1547)**: If `slh-dsa` is moved onto the common HBSS core / `Digest`, S2–S4 and S6–S7 should be coordinated with that trait boundary.

---

## 3. `ml-dsa` (`RustCrypto/signatures`, base: `master` `e63028c` — includes merged #1555 & #1556)

All our ML-DSA SIMD/sampling work is offered strictly as **follow-ups** on top of `dignifiedquire`'s PRs (#1555 & #1556 now merged on `master`; #1553 & #1554 carried until merge), not replacements.
Reference ML-DSA-65 verify from bytes:
- Pre-#1555 `master` (`58f1e03`): **110.1 µs** Intel / **128.8 µs** Zen 4 (keygen 181.6 / 201.1 µs; sign 443.4 / 545.5 µs)
- With #1553+#1554+#1555+#1556 by `dignifiedquire`: **56.8 µs** Intel / **67.7 µs** Zen 4 (keygen 91.6 / 99.5 µs; sign 258.4 / 318.0 µs)
- Full `pq/main` (carried #1553/#1554 + M1–M6 + K1–K4, 3 pinned runs): **29.1–29.6 µs** Intel (**3.75x**) / **31.4–31.7 µs** Zen 4 (**4.08x**; 1.12x vs `aws-lc-rs` on 31 interleaved pinned rounds); keygen **72.0–72.5 µs** Intel / **75.8–78.1 µs** Zen 4; sign **171.0–175.5 µs** Intel / **194.1–199.2 µs** Zen 4.

| Order | Branch | What it changes | Depends on | Diff size | `unsafe` | Measured ML-DSA-65 effect vs base (Intel / Zen 4) | Overlap with upstream | Lean proof coverage | Status |
|---|---|---|---|---|---|---|---|---|---|
| M1 | [`upstream/ml-dsa/unpack-z-direct`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/unpack-z-direct) (`bbf1525`) | Direct bit-unpacking for signature `z` without generic decoder | `upstream/master` | +39 / -2 (1 file) | **no** | Verify: 110.1 -> **106.8 µs** Intel (-3.0%) / 128.8 -> **125.1 µs** Zen 4 (-2.9%) | None (independent of all PRs) | `MlDsa.Proofs.Encode` Lean model | **ready** |
| M2 | [`upstream/ml-dsa/t1-shift`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/t1-shift) (`aa355b0`) | Compute `t1 * 2^d` via bit shift instead of modular multiply | `upstream/master` | +13 / -5 (1 file) | **no** | Verify: ~0.0 µs Intel / 128.8 -> **125.8 µs** Zen 4 (-2.3%); removes redundant modular reductions | None (rebased onto merged #1556) | `MlDsa.Proofs.Algebra` Lean model | **ready** |
| M3 | [`upstream/ml-dsa/avx2-row-product`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/avx2-row-product) (`1516a09`) | AVX2 row product `A*z - c*t1` reduced once (`NttMatrix::mul_sub_row`, reusing merged #1555 helpers) | `upstream/master` (builds on merged #1555 by `dignifiedquire`) | +215 / -12 (4 files) | **yes** (AVX2 `dot_minus`) | Combined `#1555 + M3` verify: **86.9 µs** Intel / **91.2 µs** Zen 4 (vs `#1555 + M4` at 99.4 / 111.7 µs — M3 is the largest contributor to the 54–57 -> ~39 µs Intel / 67–68 -> ~41 µs Zen 4 verify drop across M1–M4; also speeds up sign to 281.8 / 291.7 µs) | Clean on `master` (candidate to move into `module-lattice` if centralizing SIMD) | `MlDsa.Proofs.NttAvx2.mldsa_avx2_row_product_refinement` + live ELF `MldsaX86` (6 kernels, 22 thms) | **ready** |
| M4 | [`upstream/ml-dsa/use-hint-dispatch`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/use-hint-dispatch) (`d5c2ca1`) | Dispatch `use_hint_polynomial` under runtime AVX2 target feature | `upstream/master` (builds on merged #1555 by `dignifiedquire`) | +51 / -10 (3 files) | **yes** (AVX2 `target_feature` wrapper) | Combined `#1555 + M4` verify: **99.4 µs** Intel / **111.7 µs** Zen 4 (small incremental verify win on top of #1555; contributes to the 54–57 -> ~39 µs / 67–68 -> ~41 µs M1–M4 total) | Clean on `master`; adapted to **#1560** in-place `use_hint_polynomial` | `MlDsa.Proofs.Hint.mldsa_use_hint_dispatch_refinement` + live ELF `mldsa_use_hint_{44,6587}` | **ready** |
| M5 | [`upstream/ml-dsa/expand-a-sampler`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/expand-a-sampler) (`c3b6b4b`) | AVX2 8-wide `CoeffFromThreeBytes` rejection sampling + branchless tail on #1553's `Sampler` | **builds on #1553 by `dignifiedquire`** | +176 / -19 (3 files) | **yes** (AVX2 8-wide rejection) | Direct vs `#1553` alone: **-16.0% to -23.8%** `VerifyingKey::decode` across MlDsa44/65/87 (no new `keccak` API); combined `#1553 + M5` verify: 64.6 µs Intel / 79.1 µs Zen 4 | Follow-up to **#1553** | `MlDsa.Proofs.Sampling` (8-wide AVX2 + branchless tail refinement) | **blocked on** #1553 |
| M6 | [`upstream/ml-dsa/expand-a-lanes`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/expand-a-lanes) (`a850736`) | Port #1553's `Shake<B, RATE>` onto `keccak`'s `ParLanes1600` + direct AVX2 stores & 176B L1-hot block squeeze | M5 + **K1, K2** | +213 / -63 (4 files) | **no** (inherits M5) | Interleaved 31-round head-to-head vs `aws-lc-rs` on Zen 4: **31.44 µs** vs 35.48 µs (**1.12x** faster) | Follow-up to **#1553** + **K2** | Functional FIPS 204 sampling model | **blocked on** #1553 and K2 release |

---

## 4. Upstream PRs We Carry Until They Merge

Carried unmodified on [`upstream/ml-dsa/carry-dq-prs`](https://github.com/tempoxyz/signatures/tree/upstream/ml-dsa/carry-dq-prs) (`ea41ba9`) and merged into `pq/main` with original commit boundaries, messages, and authorship preserved:
- **`RustCrypto/signatures#1553`** by **`dignifiedquire`** (`a6af46d`): parallel Keccak sampling for ExpandA/ExpandS/ExpandMask.
- **`RustCrypto/signatures#1554`** by **`dignifiedquire`** (`eb9d7b9`): AArch64 NEON NTT and inverse NTT.

*(Note: `#1533`, `#1552`, `#1555`, `#1556`, and `#1560` are already merged into upstream `master` `e63028c`.)*

---

## 5. Fork-Only (Not Proposed Upstream)

- **Lean 4 formal verification suites & CI**:
  - `slh-dsa/proofs/` + `.github/workflows/slh-dsa-proofs.yml` (Aeneas-extracted `SlhDsaExtracted`, live ELF `slhdsa-rustcrypto`, functional/CT/VCVio ROM & QROM models, pinned `rust-pq` x86/ARM baselines).
  - `ml-dsa/proofs/` + `.github/workflows/ml-dsa-proofs.yml` (Aeneas-extracted `MlDsaExtracted`, live 6-kernel ELF `mldsa-ntt-x86`, 31-theorem Sail-x86 operand-form cross-check, FIPS 204 / #1553 / #1555 / row-product / UseHint Lean models, VCVio ROM & QROM).
  - `ml-dsa/tests/rigorous_verification.rs` (extended adversarial/boundary verification tests).
  - `keccak` proofs on `tempoxyz/sponges` `pq/main` (`proofs/` + `.github/workflows/proofs.yml`).
- **Dropped ML-DSA branches (superseded by `@dignifiedquire`'s #1553 / #1555)**:
  - Our earlier batched ExpandA, standalone rejection sampling, in-place ExpandA, AVX2 NTT, and AVX2 NTT dispatch prototypes (old M2, M3, M6, M9, M10) are dropped in favor of building on #1553 and #1555.
- **`[patch.crates-io]` for `keccak`**: Temporary fork override pointing `keccak` at `tempoxyz/sponges` `upstream/keccak/two-rounds-unroll` until K1–K4 are released on crates.io.
