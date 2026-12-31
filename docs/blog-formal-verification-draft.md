# What we have proved so far

**Draft · this freeze branch (`pq/freeze-gate-a-v1`) · [claim map](../proofs/HEADLINES.md)**

This freeze branch supports **Option 1, not Option 2**: the strongest ML-DSA row theorem returns coefficients, whereas the public verifier returns a decision (`MlDsaAvx512.avx512_fused_verify_row_fips204`; [verifying.rs](../ml-dsa/src/verifying.rs)).

- **Option 1 — supported:** “What we have proved so far” — selected kernels proved under stated assumptions, complete verification tested ([proofs/HEADLINES.md](../proofs/HEADLINES.md); [avx512_differential.rs](../ml-dsa/tests/avx512_differential.rs)).
- **Option 2 — rejected, not a claim:** “ML-DSA verification is formally verified against FIPS 204 on scalar and AVX-512” — no such theorem for the shipping entry points in [proofs/suites.json](../proofs/suites.json) or its [statement files](../proofs/HEADLINES.md).

## 1. What we set out to do and why

We wanted to know whether an optimized verifier accepts exactly the byte strings the specification accepts, including what happens on malformed input ([ML differential tests](../ml-dsa/tests/avx512_differential.rs); [SLH wire proofs](../slh-dsa/proofs/lean-extracted/statements.json)). The AVX-512 path gave us a concrete reason to ask: it rejected a valid ML-DSA-44 signature on the one-byte message `[11]` ([`regression_avx512_fused_inv_ntt_canonical_range_mldsa44`](../ml-dsa/tests/rigorous_verification.rs#L824)).

The failure was at the boundary between two operations: multiplication could produce a number outside the range the next helper expected ([avx512.rs](../ml-dsa/src/ntt/avx512.rs); `avx512_mul_splat_and_canonical_q_to_2q_boundary`). That made the useful question more specific: what range reaches the hint calculation, and what does each of the 256 output coefficients mean (`scalarDotMinusPoly_range`, `avx512_fused_verify_row_fips204`)?

## 2. What is proved

Read each row as a conditional statement about the named program, not about all callers; [proofs/TRUST.md](../proofs/TRUST.md) links the exact hypotheses.

| Rust function or explicitly limited subject | Specification | Pinned Lean theorem | Suite | What is trusted or assumed |
|---|---|---|---|---|
| [`fused_verify_row`](../ml-dsa/src/ntt/avx512.rs), extracted Rust MIR | `scalarDotMinusPoly` → `mathInvNtt256` → `fipsUseHint`, all 256 coefficients | `MlDsaAvx512.avx512_fused_verify_row_fips204` | `ml-dsa-avx512` | Charon/Aeneas, AVX-512F, lengths, ranges, supplied masks, mode and concrete tables |
| `use_hint_16`, same source | Algorithm 40 via `MlDsaSpec.useHintNat` | `MlDsaAvx512.avx512_use_hint_16_fips204` + `MlDsaAvx512.fipsUseHint_eq_spec` | `ml-dsa-avx512` | Extraction, AVX-512F and 16 canonical inputs; both parameter modes |
| `canonical` through [the harness](../ml-dsa/proofs/extract-avx512/src/lib.rs) | Least nonnegative residue modulo q | `MlDsaAvx512.avx512_canonical_algebraic_spec` | `ml-dsa-avx512` | Extraction, AVX-512F, signed lanes in (−q, 2q) |
| `ntt_raw_ptr::<false>` via [`mldsa_ntt_unreduced_avx512`](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/fixture/src/main.rs) | `scalarFwdNtt256Unreduced` | `MldsaAvx512X86.mldsa_ntt_unreduced_avx512_correct` | `ml-dsa-avx512-x86` | Janus, specific ELF, registers, constants, valid identical or disjoint buffers, output separate from constants and return slot; zero return sentinel `readLE SP 8 = 0`; `Pin + 1024`, `Pout + 1024` and `SP + 8` each ≤ 2^47 ([C13](../proofs/TRUST.md#c13)) |
| [`mldsa_elem_decompose_44`](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/fixture/src/main.rs) via `elem_decompose_44` | `MldsaX86.elemDecompose44Spec` | `MldsaX86.mldsa_elem_decompose_44_correct` | `ml-dsa-ntt-x86` | Janus, fixture ELF, x < q, entry registers and stack |
| [`SigningKey::<Shake128s>::ct_eq`](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/fixture/src/main.rs) via `slhdsa_rustcrypto_sk_ct_eq` | `SlhDsaRustCrypto.Spec.skBytesEq` | `SlhDsaRustCrypto.sk_ct_eq_correct` | `slh-dsa-rustcrypto` | Janus, embedded fixture bytes (current-source rebuild separate), `Setup`, entry registers and allowed return address |
| **Historical ML-DSA-65 snapshot only**, pre-C12 `ml_dsa_65_verify_internal_bytes` | `MLDSA.Concrete.pureShake.verifyInternalBytes` | `MlDsaExtracted.VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio` | `ml-dsa-extracted-snapshot` | Archived translation, AVX2 implies AVX, `expandAWithin4096` and `sampleInBallWithin4096` on decoded inputs |
| **Scalar SLH-DSA SHAKE-128s snapshot only**, `try_verify_with_context` | `SLHDSA.External.verifyPureWire` | `SlhDsaExtracted.VerifySpec.shake128s_verify_pure_wire_refines_vcvio` | `slh-dsa-extracted` | `cfg(aeneas)`, soft Keccak, scalar chains, cursor and address models; regeneration checks this configuration only |

The standalone SLH address comparison ([C24](../proofs/TRUST.md#c24)) requires both return slots to be zero: `readLE SP_aws 8 = 0` and `readLE SP_rc 8 = 0`. It compares final memory, not verifier decisions.

For q = 8380417 the row requires L = len(a) ≤ 7, L ≤ len(b), a in [0, q), and b, c, and d in (−9q, 9q) (covering cached, encoded-key, and batch verify call sites); it **derives**, rather than assumes, the intermediate (−q, q) bound ([`verifyRowBounds` and `scalarDotMinusPoly_range`](../ml-dsa/proofs/lean-avx512/MlDsaAvx512/VerifyPathConcrete.lean)). The link from the shared coefficient function to VCVio is definitional, not a second independent transcription ([`useHintNat_eq_useHintCoeff`](../ml-dsa/proofs/lean/Spec/Rounding.lean)).

## 3. What is tested

- **Vectors:** ML-DSA and SLH-DSA exercise ACVP key generation, signing and verification; ML-DSA also runs Wycheproof signing and verification cases ([ML tests](../ml-dsa/tests), [SLH tests](../slh-dsa/tests), [wycheproof.rs](../ml-dsa/tests/wycheproof.rs)).
- **Backends:** `avx512-sde` checks AVX-512 CPU capabilities under Intel SDE `-spr`; the differential tests compare cached, encoded, internal and batch verification to a scalar reference for 44, 65 and 87 ([ml-dsa.yml](../.github/workflows/ml-dsa.yml); [avx512_differential.rs](../ml-dsa/tests/avx512_differential.rs)).
- **Separate experiment:** Phase B reports forced scalar, AVX2 and AVX-512 runs and exhaustive 32-bit lane sweeps for selected operations, not all vectors or a completed ARM run (`/tmp/phase-b-simd-report.md`, `forced_backends` and `exhaustive_lanes`; experimental tree, not freeze CI).
- **Other implementations:** the [ML AWS-LC](../ml-dsa/proofs/lean-bin-x86/mldsa-awslc-equiv/sign_verify_equiv/src/main.rs), [SLH AWS-LC](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/sign_verify_equiv/src/main.rs), [ML verified-garbage](../ml-dsa/proofs/lean-bin-x86/mldsa-vg-equiv/src/main.rs) and [SLH verified-garbage](../slh-dsa/proofs/lean-bin-x86/slhdsa-vg-equiv/src/main.rs) harnesses compare key and signature bytes, verify each other’s signatures and check negative cases on finite inputs. Phase B recorded 48/48 ML cases against `verified-garbage`, not a fresh AWS-LC run (`/tmp/phase-b-simd-report.md`, B4).
- **Historical hardware run:** the Zen 4 comparison against Janus (1,500 butterfly vectors and 128 EVEX probes) used the prior seven-symbol ELF (11,136 B of `.rodata`, `.text` at `0x204dd0`). [silicon_harness.c](../ml-dsa/proofs/lean-bin-x86/x86-oracle/silicon_harness.c) still targets that layout, not the [current eight-symbol ELF](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/check.py) (11,264 B of `.rodata`, `.text` at `0x204e80`).
- **Memory:** [`miri`](../.github/workflows/ml-dsa.yml) runs selected library tests with recursive validation and explicit skips.

## 4. What is not covered

- No proof from arbitrary public-key, message and signature bytes through the **shipping** scalar or AVX-512 verifier to its final decision: dispatch, pointer adapters, `w1` byte stores and SHAKE transcript assembly are not composed by the row theorem ([avx512.rs](../ml-dsa/src/ntt/avx512.rs); [verifying.rs](../ml-dsa/src/verifying.rs)).
- No proof of shipping signing or key generation for either scheme; the specification and game results have different subjects and hypotheses ([ML ledger](../ml-dsa/proofs/SOUNDNESS.md); [SLH ledger](../slh-dsa/proofs/SOUNDNESS.md)).
- No proof of current AVX2 or NEON verifier paths, or SLH-DSA production lane-sliced hashing and chains ([opacity inventory](../proofs/TCB.md#opacity-inventory); [SLH ledger](../slh-dsa/proofs/SOUNDNESS.md)).
- No claim about speculative execution, caches, prefetchers, power or EM leakage; even the centered-reduction trace records the PC and base address, not the sign-dependent write mask ([ML ledger](../ml-dsa/proofs/SOUNDNESS.md), `mldsa_canonical_centered_avx512_ct_trace`).
- No native Intel Sapphire Rapids (SPR) timing: the [`avx512-sde` job](../.github/workflows/ml-dsa.yml) is emulation, and `/tmp/phase2-probe-report.txt` measures AMD only.

## 5. What we trust

1. **Statements and logic.** We trust the Lean kernel, imported definitions and the correspondence between the FIPS text and the executable specifications, including VCVio’s encodings, domains, primitives and Keccak ([TCB.md](../proofs/TCB.md); [ML pin](../ml-dsa/proofs/vcvio.rev); [SLH pin](../slh-dsa/proofs/vcvio.rev)). The gate allows `Classical.choice`, `Quot.sound` and `propext`; con-ron has not yet run ([suites.json](../proofs/suites.json); [TRUST.md](../proofs/TRUST.md)).
2. **Source translation.** We trust Rust build selection, Charon’s lowering to LLBC, patched Aeneas’s handling of borrows, panics, intrinsics and feature guards, and the scripts that normalize generated Lean ([pins and scope](../proofs/TCB.md#pins-and-scope)). The [ten-hunk audit](../proofs/TCB.md#patch-0035-ten-hunks-nine-files) does not establish that patch 0035 preserves semantics or that the current general ML harness translates; replaying archived Lean does not invoke that translator.
3. **External behavior.** The [audit](../proofs/TCB.md#external-model-inventory) inventories 94 ML definitions plus five instances and 38 SLH definitions, not 137 assumptions used by every theorem. Handwritten models stand in for operations including iterator writeback, bit arithmetic, SIMD lanes, comparisons, SHAKE cursors and big-endian addresses; transparent Lean definitions do not by themselves establish Rust layout, initialization or aliasing rules ([external models](../proofs/TCB.md#external-model-inventory); [opacity inventory](../proofs/TCB.md#opacity-inventory)).
4. **Executable code.** We trust rustc/LLVM outside the particular checked bytes, the fixture-to-byte comparison, Janus decoding and execution, the ML EVEX patch and the CPU’s agreement with that model ([Janus audit](../proofs/TCB.md#janus-and-vcvio); [ELF check](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/check.py)). The SLH ELF suites replay embedded bytes; the RustCrypto source comparison runs separately. Scalar Sail comparisons and historical silicon samples do not validate every EVEX form ([sail-x86-crosscheck](../ml-dsa/proofs/sail-x86-crosscheck); [x86-oracle](../ml-dsa/proofs/lean-bin-x86/x86-oracle/check.py)).

| Separate extraction harness | Build and translation boundary |
|---|---|
| [ml-dsa/proofs/extract-avx512](../ml-dsa/proofs/extract-avx512/extract.sh) | `proof-harness`, `default-features = false`; Keccak `809bf3eb` (Cargo.lock:72); Charon `--preset=aeneas`; soft Keccak only, no `cfg(aeneas)`, no `--opaque` flags, no `FunsExternal` module |

## 6. The bug between two helpers

After eight unreduced inverse-transform layers, the final scaled multiply could leave a lane in [q, 2q), but `canonical_centered` only added q to negative lanes (`regression_avx512_fused_inv_ntt_canonical_range_mldsa44`; [avx512.rs](../ml-dsa/src/ntt/avx512.rs)). For example, it leaves q unchanged while `canonical` returns 0; they represent the same residue but only 0 satisfies the precondition of `avx512_use_hint_16_fips204` ([`canonical`](../ml-dsa/src/ntt/avx512.rs)).

The verifier packs those high bits into `w1`, absorbs each row into SHAKE256 and compares the result to the signature’s challenge, so a wrong high bit can turn a valid signature into a rejection ([`encode_w1_16`](../ml-dsa/src/ntt/avx512.rs#L1228); [`verify_streaming_cached_avx512`](../ml-dsa/src/verifying.rs#L196)).

The [pre-fix statements](https://github.com/tempoxyz/signatures/blob/06c6d4d3e49055ed37678d2f471550a957d737aa/ml-dsa/proofs/lean-avx512/statements.json) included `avx512_canonical_centered_algebraic_spec`, which **assumed** the narrow range; no row theorem then required the caller to establish it. We [changed all four calls](https://github.com/tempoxyz/signatures/commit/f20418931541d086d41d69384661034d1087dde7) to `canonical` and now exercise the upper interval in `avx512_mul_splat_and_canonical_q_to_2q_boundary`. The [new row proof](../ml-dsa/proofs/lean-avx512/MlDsaAvx512/VerifyPath.lean#L912) checks the actual sequence of multiplication, reduction and hint use.

**Recorded local mutation run:** Phase A changed `canonical` → `canonical_centered` on `lo0` at `ml-dsa/src/ntt/avx512.rs:1093` and regenerated the mutant; `finish_canonical_spec` expected `canonical mi` but encountered `canonical_centered mi` (`/tmp/phase-a-proofs-report.md`):

```text
MlDsaAvx512/VerifyPath.lean:912:6: error: Could not unify the theorem with the target:
```

That is a failure of the existing [proof step](../ml-dsa/proofs/lean-avx512/MlDsaAvx512/VerifyPath.lean#L912), not a Lean-generated signature counterexample; the concrete rejection is tracked by `regression_avx512_fused_inv_ntt_canonical_range_mldsa44`. Despite their names, `verify_row_accept_zero` and `verify_row_reject_zero` compare coefficient 0 against 0: masks 0 and 1 give 0 and 43 respectively, not verifier decisions ([VerifyPathConcrete.lean](../ml-dsa/proofs/lean-avx512/MlDsaAvx512/VerifyPathConcrete.lean)).

## 7. The cost

The recorded local Zen 4 benchmark measures the kernel split in `72b87a00` versus parent `2ef7cef7`, **not** a timing of this freeze branch or a runtime charge for checking Lean terms (`/tmp/phase2-probe-report.txt`, build key and A1). On one shared AMD EPYC 9554 Zen 4 KVM guest, rustc 1.101.0 (`4fe83d837`), the driver pinned both arms to guest CPU 4 and alternated AB/BA order across 60 fresh process pairs per cell (`/tmp/phase2-probe-report.txt`, primary design).

| ML-DSA | Cached `verify_with_context` | Cold `verify_encoded_with_context` |
|---|---:|---:|
| 44 | +0.31% [−0.182%, +2.133%] | +0.76% [−0.020%, +1.467%] |
| 65 | +1.68% [+1.397%, +2.235%] | +1.30% [+0.563%, +1.781%] |
| 87 | +2.06% [+1.570%, +2.669%] | +0.74% [+0.224%, +1.481%] |

Positive means slower: each entry is the median of paired time deltas, each pair itself the median of nine interleaved B/A − 1 measurements; brackets are unadjusted, at least 95% binomial intervals for the median (`/tmp/phase2-probe-report.txt`, A1). **65 and 87 were slower on both paths**; both 44 intervals span no change, so the direction there is unresolved (`/tmp/phase2-probe-report.txt`, A1).

## 8. How to reproduce

From the repository root, use the per-suite dependency setup in [`.github/workflows/proofs.yml`](../.github/workflows/proofs.yml) before running the Lean gates; `--all` needs the union of those dependencies ([proofs/gate.py](../proofs/gate.py)).

```sh
python3 -I -B proofs/gate.py --list
python3 -I -B proofs/claims.py --check
python3 -I -B proofs/gate.py --suite ml-dsa-avx512
python3 -I -B proofs/gate.py --suite ml-dsa-avx512-x86 --suite ml-dsa-ntt-x86
python3 -I -B proofs/gate.py --suite ml-dsa-extracted-snapshot --suite slh-dsa-extracted
python3 -I -B proofs/gate.py --all
```

For both SLH ELF suites, `gate.py --all` replays proofs over embedded bytes. It does not rebuild the fixtures. To compare current RustCrypto source with the embedded key-comparison bytes, run this separate check:

```sh
python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py
```

Run the regression with default dispatch and no backend build overrides. `ML_DSA_REQUIRE_AVX512=1` checks CPU support for AVX-512F/BW/DQ/VL; it neither forces nor asserts which backend executed ([rigorous_verification.rs](../ml-dsa/tests/rigorous_verification.rs#L810); [`avx512-sde`](../.github/workflows/ml-dsa.yml)):

```sh
ML_DSA_REQUIRE_AVX512=1 cargo test -p ml-dsa --release --features alloc,proof-harness \
  --test rigorous_verification regression_avx512_fused_inv_ntt_canonical_range_mldsa44 -- --exact
```

The [generated census](../proofs/HEADLINES.md) counts **458 pinned theorems across 12 suites** by statement subject, not 458 shipping functions ([`subject` in claims.py](../proofs/claims.py)):

- **63 shipping-linked**: 24 ML AVX-512 extraction pins, 19 AVX-512 ELF, 15 scalar ELF and 5 SLH key-comparison ELF pins, including trace and witness statements ([HEADLINES.md](../proofs/HEADLINES.md)).
- **155 snapshot**: 95 historical ML and 60 scalar SLH pins; the other 26 SLH extraction-suite pins are `StackEquiv` models ([SLH statements](../slh-dsa/proofs/lean-extracted/statements.json); [ML statements](../ml-dsa/proofs/lean-extracted/statements.json)).
- **240 modeled or supporting**: specifications, games, bridge lemmas, proof-only harnesses, standalone fixtures and other support results ([HEADLINES.md](../proofs/HEADLINES.md); [claims.py](../proofs/claims.py)).

The ML ledger reports 454, but the current AVX-512 file has 60 pins rather than 56 ([SOUNDNESS.md](../ml-dsa/proofs/SOUNDNESS.md); [statements.json](../ml-dsa/proofs/lean-avx512/statements.json)). A matching inventory is not a successful proof run: Phase A records a successful Lean build and statement audit but stopped the clean AVX-512 extraction at 60/63 (`/tmp/phase-a-proofs-report.md`; [gate.py](../proofs/gate.py)).

**Draft evidence note:** the Zen 4 benchmark, mutation run and [512-case shuffle probe](../proofs/TCB.md#janus-and-vcvio) are recorded local measurements, not scripts supplied by this checkout. The Phase B report is also local. Retain the run records with the draft before publication (`/tmp/phase2-probe-report.txt`, `/tmp/phase-a-proofs-report.md`, `/tmp/phase-b-simd-report.md`).
