# Extraction & Refinement Verification Report (Charon + Aeneas)

> **Historical report.** `ml-dsa-extracted-snapshot` — pre-C12 snapshot (historical, NOT a claim about shipping code).
> The zero-drift results below describe the original run, not current HEAD. The
> snapshot suite builds and audits the committed Lean files and checks all 95
> statements and cone hashes. Live regeneration is a separate comparison.

## Commands & Pinned Tooling
- **Scripts:** `ml-dsa/proofs/scripts/extract.sh`, `slh-dsa/proofs/scripts/extract.sh` (both support `--check` drift verification, enforced by `lean-extracted/check.sh` when Charon/Aeneas are present or `REQUIRE_EXTRACT_CHECK=1`).
- **Aeneas:** `2e3d4488280bb8a95411db81019a7854a784861f` + `aeneas-patches/0001..0032`
  - Patch `0030`: `WrappingNeg` and automatic `MonoDefault` for pure monomorphized structs.
  - Patch `0031`: `slice_last_chunk`, `result_expect`, `assert_failed`, `core::array::Default`, and `mono_item` fallback.
  - Patch `0032`: `array_from_fn` (`MonoFromFn`), `core::array::Clone`, monomorphized iterator adapters (`zip`/`take`/`enumerate`), and const-generic AVX2 shift builtins (`_mm256_slli_epi32<{23,13}>`, `_mm256_srli_epi64<32>`).
- **VCVio pin:** `tempoxyz/VCVio` @ `836385b6452c73270942f435f0493415214b3cc7` (branch `integration/signatures`, pinned in both `ml-dsa/proofs/vcvio.rev` and `slh-dsa/proofs/vcvio.rev`).
- **Mode:** `RUSTFLAGS='--cfg keccak_backend="soft"' charon cargo --monomorphize --start-from-pub --unbind-item-vars ...` + `aeneas -backend lean -core-arch -split-files`.

## ML-DSA-65 `ml_dsa_65_verify_internal_bytes` Extraction & Refinement Results
- **Entry points checked in (`ml-dsa/proofs/extract-harness/src/lib.rs`):**
  - `ml_dsa_65_vk_try_from(pk_bytes: &[u8]) -> Option<VerifyingKey<MlDsa65>>`
  - `ml_dsa_65_sig_try_from(bytes: &[u8]) -> Option<Signature<MlDsa65>>`
  - `ml_dsa_65_verify_internal(vk: &VerifyingKey<MlDsa65>, m: &[u8], sig: &Signature<MlDsa65>) -> bool`
  - `ml_dsa_65_verify_internal_bytes(pk_bytes: &[u8], msg: &[u8], sig_bytes: &[u8]) -> bool`
- **Checked-in `MlDsaExtracted` gate (`REQUIRE_EXTRACT_CHECK=1 bash ml-dsa/proofs/lean-extracted/check.sh`):**
  - **390/390** transparent functions and **239/239** opaque functions extracted with **0 drift**, **0 `sorry`**, and **0 custom axioms** (all external models documented in `ml-dsa/proofs/lean-extracted/TRUSTED.md`).
  - **95** audited theorems in `Audit.lean`, all depending only on `[propext, Classical.choice, Quot.sound]`.
- **Headline theorems (`MlDsaExtracted/VerifyInternalSpec.lean`):**
  - `ml_dsa_65_verify_internal_bytes_refines_vcvio`, `ml_dsa_65_verify_internal_bytes_panic_free`, `ml_dsa_65_verify_internal_bytes_sound`: prove panic freedom and exact refinement against `MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65` (with `MLDSA.Concrete.pkDecodeChecked` and `MLDSA.Concrete.sigDecode`).
  - Covers bottom-up extracted proofs for: decoding (`DecodeSpec`, `HintDecodeSpec`), 24-round Keccak-f[1600] & SHAKE128/SHAKE256 streaming (`ShakeSpec`), `sample_in_ball` & portable `expand_a` (`SamplingSpec`), portable NTT / invNTT / `dot_minus` (`NttPortableSpec`), AVX2 NTT / invNTT / `dot_minus` (`NttAvx2Spec`, `NttAvx2NttSpec`, `NttAvx2TopSpec`, `NttAvx2InvSpec`), `use_hint`, and `w1` encoding.
- **Scope & explicit assumptions:**
  - `keccak_backend = "soft"` selects portable Keccak and portable `expand_a`; `ml_dsa::ntt::avx2_cpuid` is opaque (`target_feature_enabled "avx2"`), while both portable and AVX2 `ntt` / `ntt_inverse` / `dot_minus` bodies are extracted transparently and proved equal to VCVio under `havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true`.
  - Top-level `ml_dsa_65_verify_internal_bytes_*` theorems assume VCVio's 4096-byte rejection-sampling stream-sufficiency predicates (`expandAWithin4096 rho`, `sampleInBallWithin4096 cTilde`), because VCVio's `pureShake.primitives` truncates rejection-sampling streams at 4096 bytes whereas Rust streams SHAKE unboundedly.
  - Hand-transcribed Rust models in `ml-dsa/proofs/lean/MlDsa/Proofs/` (`Algebra`, `Ntt`, `NttAvx2`, `Hint`, `Encode`, `Sampling`) have been deleted; `ml-dsa/proofs/lean/` now contains only pure FIPS 204 specification correctness and `CtM` trace proofs.

## SLH-DSA-SHAKE-128s `shake128s_verify_internal` Extraction & Refinement Results
- **Entry points checked in (`slh-dsa/proofs/extract-harness/src/lib.rs`):**
  - `shake128s_vk_try_from`, `shake128s_sig_try_from`, `shake128s_verify_internal(vk, msg, sig)` (calling `VerifyingKey::try_verify_with_context`).
- **Checked-in `SlhDsaExtracted` gate (`REQUIRE_EXTRACT_CHECK=1 bash slh-dsa/proofs/lean-extracted/check.sh`):**
  - **194/194** transparent functions and **190/190** opaque functions extracted with **0 drift**, **0 `sorry`**, and **0 custom axioms** (all external models documented in `slh-dsa/proofs/lean-extracted/TRUSTED.md`).
  - **62** audited theorems in `Audit.lean`, all depending only on `[propext, Classical.choice, Quot.sound]`.
- **Headline theorems (`SlhDsaExtracted/VerifySpec.lean`):**
  - `shake128s_verify_pure_wire_refines_vcvio`: unconditional panic freedom and exact refinement against `SLHDSA.External.verifyPureWire` at `SLHDSA.Concrete.approvedWireCodec` and `SLHDSA.Concrete.approvedPrimitives`.
  - `shake128s_verify_internal_wire_refines_vcvio`: unconditional panic freedom and exact refinement against `SLHDSA.External.verifyInternalWire`.
  - `shake128s_verify_internal_refines_vcvio`: unconditional panic freedom and exact refinement for the harness entry point with empty context.
- **Scope & explicit assumptions:**
  - **Portable build only:** Extraction uses `keccak_backend = "soft"` (1-way portable Keccak). The shipped parallel/SIMD Keccak backends are **not** covered by this extraction proof.

## VCVio Specification Targets
Pinned to `tempoxyz/VCVio` @ `836385b6452c73270942f435f0493415214b3cc7`:
- **ML-DSA:** `MLDSA.Concrete.pureShake.verifyInternalBytes` (`LatticeCrypto/MLDSA/Concrete/VerifyBytes.lean`, `LatticeCrypto/MLDSA/Concrete/Pure.lean`) with `MLDSA.Concrete.pureShake.primitives`, `MLDSA.Concrete.pkDecodeChecked`, and `MLDSA.Concrete.sigDecode`.
- **SLH-DSA:** `SLHDSA.External.verifyPureWire` and `SLHDSA.External.verifyInternalWire` (`HashSig/SLHDSA/External/Wire.lean`) at `SLHDSA.Concrete.approvedWireCodec` and `SLHDSA.Concrete.approvedPrimitives`.
