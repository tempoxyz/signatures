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
| **E2** | `#53` | `e2/update-upstream-md` | This roadmap & benchmark table |
| **Proofs** | `#18` | `pq/main` | Full end state + Lean 4 VCVio/Aeneas/Janus suites (95 `lean-extracted` + 8-kernel Janus x86-64 ELF suite w/ `janus64_run`), `StackEquiv.lean`, and `SOUNDNESS.md` TCB ledgers |

## 3. Proof & Dispatch Hardening (from `pyca/verified-garbage` audit)

| Item | Repo | Status | Summary |
|---|---|---|---|
| **H1** | `tempoxyz/signatures` | Done (local `pq/main`) | `ml-dsa/proofs/scripts/audit-lean-source.py` + `test-lean-audit-negative.sh`: bans `@[implemented_by]`/`@[extern]`/`@[export]`/`@[csimp]`/`unsafe`/`initialize`, enforces `Spec/` ↛ `MlDsa`/`Ct` import boundary, and runs 9 negative fixtures in `check-ml-dsa-lean.sh` |
| **H2** | `tempoxyz/sponges` + `tempoxyz/signatures` | Done (local) | Opt-in `cpu-features-env` feature (`KECCAK_CPU_FEATURES=soft|avx2|avx512|sha3` and `MLDSA_CPU_FEATURES=scalar|avx2`) tested across all x86-64 tiers |
| **H3** | `tempoxyz/sponges` | Closed (#12) | Closed unverified `b3/avx512-asm-times8` PR; upstream stack is strictly `#145` → `B1` → `B2` (100% pure Rust intrinsics) |
| **H4** | `tempoxyz/signatures` | Done (local `pq/main`) | Zero-alloc cold one-shot `VerifyingKey::verify_encoded_with_context` (early-rejects malformed signatures before `ExpandA`) |
| **H5** | `tempoxyz/signatures` | Done (`pq/main`) | Restored `proof-harness` feature, normalized machine-independent `<repo>/` paths in `extract.sh` for `ml-dsa` + `slh-dsa`, verified 95/95 `lean-extracted` theorems (including `VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio`) |
| **H6** | `tempoxyz/signatures` | Done (`pq/main`) | Expanded Janus x86-64 ELF suite from 6 → 8 kernels (`mldsa_power2round`, `mldsa_norm_reaches` proved via `janus64_run`); 24 audited theorems, 227,484 native cases, all 3 negative controls failing as required |

## 4. Zen 4 Measurements (`AMD EPYC 9554`, AVX-512, `-C target-cpu=native`)

### 3-way Zen 4 benchmark: Ours (`C10` + `b3`) vs `aws-lc-rs 1.20.0` vs `pyca/verified-garbage` (`f1694e00`, bit-exact)

| Primitive / Operation | Ours (`C10` + `b3`) | `aws-lc-rs 1.20.0` | `verified-garbage` (`f1694e00`) | Ours vs `aws-lc` | Ours vs `vg` |
|---|---:|---:|---:|---:|---:|
| **ML-DSA-44** keygen (`from_seed`) | **18.36 µs** | 20.54 µs | **10.92 µs** (`prep` 18.31) | **1.12x faster** | 1.68x (1.00x vs prep) |
| **ML-DSA-44** sign | **44.70 µs** | 64.37 µs | **24.02 µs** | **1.44x faster** | 1.86x |
| **ML-DSA-44** verify cached / cold 1× / batch 8× | **5.69** / 16.70 / **13.76** µs | 21.46 / 21.77 / 21.77 µs | **4.53** / **12.58** / **12.58** µs | **3.77x / 1.30x / 1.58x** | 1.26x / 1.33x / 1.09x |
| **ML-DSA-65** keygen (`from_seed`) | **31.25 µs** | 35.31 µs | **16.37 µs** (`prep` 30.06) | **1.13x faster** | 1.91x (1.04x vs prep) |
| **ML-DSA-65** sign | **53.90 µs** | 98.69 µs | **29.91 µs** | **1.83x faster** | 1.80x |
| **ML-DSA-65** verify cached / cold 1× / batch 8× | **6.76** / 24.75 / **21.35** µs | 34.84 / 35.16 / 35.16 µs | **5.29** / **18.29** / **18.29** µs | **5.15x / 1.42x / 1.65x** | 1.28x / 1.35x / 1.17x |
| **ML-DSA-87** keygen (`from_seed`) | 56.83 µs | **55.61 µs** | **25.98 µs** (`prep` 49.04) | 0.98x | 2.19x (1.16x vs prep) |
| **ML-DSA-87** sign | **67.88 µs** | 124.43 µs | **40.85 µs** | **1.83x faster** | 1.66x |
| **ML-DSA-87** verify cached / cold 1× / batch 8× | **8.82** / 37.89 / **33.75** µs | 54.03 / 55.30 / 55.30 µs | **7.26** / **29.56** / **29.56** µs | **6.13x / 1.46x / 1.64x** | 1.21x / 1.28x / 1.14x |

### SHAKE & SLH-DSA verify vs `pyca/verified-garbage` (`f1694e00`, Zen 4)

| Primitive / Operation | Ours (`pq/main` + `b3`) | `verified-garbage` | Ratio (`ours / vg`) |
|---|---:|---:|---:|
| **SHAKE128** (34 B → 840 B, 5 blocks) | **1.204 µs** | 1.447 µs | **0.83x (1.20x faster)** |
| **SHAKE256** (64 B → 64 B / 4 KB → 64 B) | **0.276 / 7.286 µs** | 0.306 / 7.690 µs | **0.90x / 0.95x** |
| **SLH-DSA-SHAKE-128s** verify | **136.41 µs** | 168.00 µs | **0.81x (1.23x faster)** |
| **SLH-DSA-SHAKE-128f** verify | **361.80 µs** | 451.75 µs | **0.80x (1.25x faster)** |
| **SLH-DSA-SHAKE-256s** verify | **288.71 µs** | 346.36 µs | **0.83x (1.20x faster)** |
| **SLH-DSA-SHA2-128s** verify | 107.40 µs | **102.30 µs** | 1.05x |

### Prior Zen 4 Baselines (`taskset -c 0`)

- **ML-DSA-65 `C7` over `C6` (3 interleaved Criterion rounds):** `verify` `29.67 → 26.99 µs` (**−9.0%**), `keygen` `51.50 → 50.05 µs` (**−2.8%**).
- **SLH-DSA-SHAKE-128s (`C1 + D1–D4` + B2 keccak):** `verify 1×` `148.01 µs` (vs `commonware` `155.22 µs`, `rust-pq` `164.28 µs`), `batch ×8` `117.14 µs/sig`, `sign 1t` `126.94 ms` (`108.53–115.67 ms` w/ 1L cache).
