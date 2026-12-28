# Upstream PR Plan — Tempo RustCrypto Forks

Single-purpose, upstream-ready PR stack maintained on Tempo's forks (`tempoxyz/sponges` and `tempoxyz/signatures`), rebased cleanly onto `RustCrypto/signatures` `master` (`32a8d315`).

## Already Merged Upstream

- **SLH-DSA:** S1 (#1533), **S2** (batched FORS) — merged on `RustCrypto/signatures` `master`.
- **ML-DSA:** **M1** (direct `z` unpack), **M2** (`t1 << 13`), **M3** (AVX2 row product), **M4** (AVX2 `UseHint` dispatch, #1601), **M5** (AVX2 8-wide `ExpandA` rejection), **C3** (AVX2 `ExpandS` rejection, #1608), **C4** (early-abort sign on `z` norm, #1611) — all merged on `RustCrypto/signatures` `master` (`32a8d315`).

## 1. `keccak` (`tempoxyz/sponges`)

| Item | PR | Branch | Summary |
|---|---|---|---|
| **B1** | `tempoxyz/sponges#10` | `b1/par-lanes-size` | Upstream-compatible `Backend::ParLanesSize1600` (`U8` on AVX-512, `= ParSize1600` elsewhere), keeping `ParSize1600 = U4` + PR #145 `get_par_f1600_slice` intact |
| **B2** | `tempoxyz/sponges#11` | `b2/first-block-iter` | `Backend::get_par_f1600_first_block_iter::<RATE, OUT, AT, CTR>()` keeping WOTS+ chain blocks resident in `zmm` registers |
*(Note: `tempoxyz/sponges#12` / `b3/avx512-asm-times8` was closed — out of character for upstream `RustCrypto/sponges` and did not beat `B2` on Zen 4.)*

## 2. `tempoxyz/signatures` Stack (base: `master` `32a8d315`)

| Item | PR | Branch | Summary |
|---|---|---|---|
| **C1** | `#43` | `c1/merge-upstream-master` | Clean upstream-mirrored base on `master` `32a8d315`: `#1615` batch SHAKE state setup + per-poly `t1 << 13`, S3–S7 (#1587/#1607), B1/B2 keccak, lane-sliced `ExpandA`, panic-free `try_from_expanded` |
| **C2** | `#44` | `c2/verify-encoded-batch` | `VerifyingKey::verify_encoded_batch` with per-item results and parallel SHAKE256 |
| **C5** | `#47` | `c5/vectorize-z-norm` | Vectorizable public `z` infinity-norm check in `Signature::decode` |
| **D1** | `#48` | `d1/verify-batch-each` | Zero-alloc `verify_batch_each` / `verify_batch_each_with_context` (groups of 16, stream FORS/XMSS, counting-sorted WOTS+ via B2 `first_block_iter`, lockstep `T_k`/`T_len`) |
| **D2** | `#49` | `d2/sign-t-many-batch7` | Lockstep `HashSuite::t_many` + 7-key sibling batching for heights 0–2 |
| **D3** | `#50` | `d3/hypertree-cache` | `SigningKey::precompute_hypertree(layers)` + `try_sign_with_cache` (key-bound, verifies cached path against cached root before layer above signs) |
| **D4** | `#51` | `d4/fine-grained-threaded-sign` | Fine-grained parallel signing via optional `rayon` (`parallel = ["alloc", "dep:rayon"]`, `#![no_std]`-preserving) |
| **C6** | `#52` | `c6/mldsa-keygen-and-avx2` | Per-function AVX2 dispatch for `decompose`, norm checks, `power2round`, `add`/`sub`, `hint_from_low_bits`, and `z` unpack (no `Arc<NttMatrix>`) |
| **C7** | `#54` | `c7/coschedule-tr-and-expand-s` | Co-schedule `tr = SHAKE256(enc, 64)` in lane 0 of `ExpandA` (−9.0% verify on Zen 4) and merge `ExpandS(s1, s2)` into one batch (−2.8% keygen on Zen 4) |
| **C8** | — | `c8/dynamic-expand-a-and-cold-verify` | Dynamic `ExpandA` lane refill, zero-alloc cold `verify_encoded_with_context`, opt-in `MLDSA_CPU_FEATURES` |
| **C9** | — | `c9/avx512-ntt-and-mask-lookahead` | Single-pass 16-ZMM AVX-512 NTT/INTT/`dot_minus` + ML-DSA-44 2-attempt `MaskPool` lookahead |
| **C10** | — | `c10/avx512-algebra-and-batch-expand-a` | AVX-512 dispatch for `algebra`/`hint`/`encode`, cross-key batched `ExpandA` in `verify_encoded_batch`, 4-lane AVX2 `tr` lane-refill fix, CT `black_box` in `unpack_z_coeffs_inline`, synced `Cargo.lock` |
| **C11** | — | `c11/fast-verify` | Vectorized `encode_w1_poly` / `decode_t1_poly::<13>`, branchless fused `use_hint_and_encode_w1` (zero `black_box` stack spills on public verify), zero-`NttMatrix`/`Vector<K>` row-streaming in `verify_encoded_with_context` & `batch.rs`, zero-clone `ShakeState::finalize_into`, cached `MLDSA_CPU_FEATURES` |
| **C12** | — | `c12/avx512-fused-verify` | Pure-Rust upstreamable AVX-512 verify: Shoup 32-bit modular multiply (2 `vpmuldq` + 2 `vpmulld` per butterfly, zero `vpermt2d` in short layers), 4-ZMM zero-spill radix-4 `ntt_ptr` & fused `dot_minus + NTT^-1 + UseHint + w1Encode` (sparse `hint_mask == 0` fast path, `canonical_centered`, `MaybeUninit` buffers, in-place `c` NTT), compile-time `--cfg ml_dsa_backend="scalar\|avx2\|avx512"` (no `std` feature) + `avx512bw` CPUID fix, continuous zero-drain 2-row-ring `expand_a_multi_rho_rows` + zero-copy `ParShake256::absorb_eq`, direct `compress256` `Sha2L1::t` in `slh-dsa` |
| **E2** | `#53` | `e2/update-upstream-md` | This roadmap & benchmark table |
<<<<<<< 3fd2660e4450309547c0ca5804b41bd8c7748a66
| **Proofs** | `#18` | `pq/main` | Full end state + Lean 4 VCVio/Aeneas/Janus suites (95 `lean-extracted` + 10 `lean-avx512` live AVX-512F MIR proofs + 8 scalar & 1 AVX-512 EVEX ZMM Janus x86-64 ELF suites), `StackEquiv.lean`, `mldsa-vg-equiv`/`slhdsa-vg-equiv`, and `SOUNDNESS.md` TCB ledgers |
| **Upstream KEMs** | [`RustCrypto/KEMs#504`](https://github.com/RustCrypto/KEMs/pull/504) | `module-lattice-avx512` | `ShoupFactor32` + `module_lattice::simd::avx512` (26/26 CI checks green, including `ctverify`, `no_std`, `minimal-versions`, x86_64 & arm64) |
=======
| **Proofs** | `#18` | `pq/main` | Full end state + Lean 4 VCVio/Aeneas/Janus suites (95 `lean-extracted` + 8-kernel Janus x86-64 ELF suite w/ `janus64_run`), `StackEquiv.lean`, and `SOUNDNESS.md` TCB ledgers |
>>>>>>> ba36e301614c5a7052f27f2b18fc914fc3bdef22

## 3. Proof & Dispatch Hardening (from `pyca/verified-garbage` audit)

| Item | Repo | Status | Summary |
|---|---|---|---|
| **H1** | `tempoxyz/signatures` | Done (local `pq/main`) | `ml-dsa/proofs/scripts/audit-lean-source.py` + `test-lean-audit-negative.sh`: bans `@[implemented_by]`/`@[extern]`/`@[export]`/`@[csimp]`/`unsafe`/`initialize`, enforces `Spec/` ↛ `MlDsa`/`Ct` import boundary, and runs 9 negative fixtures in `check-ml-dsa-lean.sh` |
| **H2** | `tempoxyz/sponges` + `tempoxyz/signatures` | Done | Compile-time `--cfg keccak_backend="soft\|avx2\|avx512"` and `--cfg ml_dsa_backend="scalar\|avx2\|avx512"` (matching `RustCrypto/sponges#138`, zero `std`) tested across all x86-64 tiers |
| **H3** | `tempoxyz/sponges` | Closed (#12) | Closed unverified `b3/avx512-asm-times8` PR; upstream stack is strictly `#145` → `B1` → `B2` (100% pure Rust intrinsics) |
| **H4** | `tempoxyz/signatures` | Done (local `pq/main`) | Zero-alloc cold one-shot `VerifyingKey::verify_encoded_with_context` (early-rejects malformed signatures before `ExpandA`) |
| **H5** | `tempoxyz/signatures` | Done (`pq/main`) | Restored `proof-harness` feature, normalized machine-independent `<repo>/` paths in `extract.sh` for `ml-dsa` + `slh-dsa`, verified 95/95 `lean-extracted` theorems (including `VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio`) |
| **H6** | `tempoxyz/signatures` | Done (`pq/main`) | Expanded Janus x86-64 ELF suite from 6 → 8 kernels (`mldsa_power2round`, `mldsa_norm_reaches` proved via `janus64_run`); 24 audited theorems, 227,484 native cases, all 3 negative controls failing as required |

## 4. Zen 4 Measurements (`AMD EPYC 9554`, AVX-512, `-C target-cpu=native`)

### 3-way Zen 4 benchmark: Ours (`C12` + `B2`, pure Rust, zero `naked_asm!`) vs `aws-lc-rs 1.20.0` vs `pyca/verified-garbage` (`f1694e00`, Lean-emitted `naked_asm!`)

| Primitive / Operation | Ours (`C12` + `B2`) | `aws-lc-rs 1.20.0` | `verified-garbage` (`f1694e00`) | Ours vs `aws-lc` | Ours vs `vg` |
|---|---:|---:|---:|---:|---:|
| **ML-DSA-44** keygen (`from_seed`) | **18.66 µs** | 20.54 µs | **10.86 µs** (`prep` 18.31) | **1.10x faster** | 1.72x (1.02x vs prep) |
| **ML-DSA-44** sign | **48.29 µs** | 64.37 µs | **26.03 µs** | **1.33x faster** | 1.86x |
| **ML-DSA-44** verify cached / cold 1× / batch 8× | **4.55** / 15.26 / **11.22** µs | 21.46 / 21.77 / 21.77 µs | 4.57 / 12.76 / 12.76 µs | **4.72x / 1.43x / 1.94x** | **0.996x (beats vg)** / 1.20x / **0.88x (beats vg)** |
| **ML-DSA-65** keygen (`from_seed`) | **31.69 µs** | 35.31 µs | **16.24 µs** (`prep` 30.06) | **1.11x faster** | 1.95x (1.05x vs prep) |
| **ML-DSA-65** verify cached / cold 1× / batch 8× | **5.40** / 22.68 / **18.47** µs | 34.84 / 35.16 / 35.16 µs | 5.42 / 18.64 / 18.64 µs | **6.45x / 1.55x / 1.90x** | **0.996x (beats vg)** / 1.22x / **0.99x (beats vg)** |
| **ML-DSA-87** keygen (`from_seed`) | **47.80 µs** | 55.61 µs | **25.96 µs** (`prep` 49.04) | **1.16x faster** | 1.84x (**0.97x vs prep**) |
| **ML-DSA-87** verify cached / cold 1× / batch 8× | **7.17** / 33.71 / **29.52** µs | 54.03 / 55.30 / 55.30 µs | 7.19 / 29.99 / 29.99 µs | **7.54x / 1.64x / 1.87x** | **0.997x (beats vg)** / 1.12x / **0.98x (beats vg)** |

### SHAKE & SLH-DSA verify vs `pyca/verified-garbage` (`f1694e00`, Zen 4)

| Primitive / Operation | Ours (`pq/main` + `b3`) | `verified-garbage` | Ratio (`ours / vg`) |
|---|---:|---:|---:|
| **SHAKE128** (34 B → 840 B, 5 blocks) | **1.204 µs** | 1.447 µs | **0.83x (1.20x faster)** |
| **SHAKE256** (64 B → 64 B / 4 KB → 64 B) | **0.276 / 7.286 µs** | 0.306 / 7.690 µs | **0.90x / 0.95x** |
| **SLH-DSA-SHAKE-128s** verify | **136.41 µs** | 168.00 µs | **0.81x (1.23x faster)** |
| **SLH-DSA-SHAKE-128f** verify | **361.80 µs** | 451.75 µs | **0.80x (1.25x faster)** |
| **SLH-DSA-SHAKE-256s** verify | **288.71 µs** | 346.36 µs | **0.83x (1.20x faster)** |
| **SLH-DSA-SHA2-128s** verify | **105.46 µs** | 106.52 µs | **0.99x (beats vg)** |

### Prior Zen 4 Baselines (`taskset -c 0`)

- **ML-DSA-65 `C7` over `C6` (3 interleaved Criterion rounds):** `verify` `29.67 → 26.99 µs` (**−9.0%**), `keygen` `51.50 → 50.05 µs` (**−2.8%**).
- **SLH-DSA-SHAKE-128s (`C1 + D1–D4` + B2 keccak):** `verify 1×` `148.01 µs` (vs `commonware` `155.22 µs`, `rust-pq` `164.28 µs`), `batch ×8` `117.14 µs/sig`, `sign 1t` `126.94 ms` (`108.53–115.67 ms` w/ 1L cache).
