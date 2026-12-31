# Proof headlines

Generated for this freeze branch (`pq/freeze-phase-a-b`) by `python3 -I -B proofs/claims.py`. Edit the inputs, not this file.

**650 pinned theorems across 17 suites.** Counts are entries in the statement files listed in [suites.json](suites.json), not independent guarantees, functions or fresh build results.

| Suite → statements | Pins | Shipping-linked | Snapshot | Modeled / support |
| --- | --- | --- | --- | --- |
| [ml-dsa-lean](../ml-dsa/proofs/lean/statements.json) | 31 | 0 | 0 | 31 |
| [ml-dsa-extracted-snapshot](../ml-dsa/proofs/lean-extracted/statements.json) | 95 | 0 | 95 | 0 |
| [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | 60 | 24 | 0 | 36 |
| [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | 40 | 19 | 0 | 21 |
| [ml-dsa-ntt-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/statements.json) | 37 | 15 | 0 | 22 |
| [ml-dsa-sail-x86](../ml-dsa/proofs/sail-x86-crosscheck/statements.json) | 34 | 0 | 0 | 34 |
| [slh-dsa-lean](../slh-dsa/proofs/lean/statements.json) | 23 | 0 | 0 | 23 |
| [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | 86 | 0 | 60 | 26 |
| [ml-dsa-security](../ml-dsa/proofs/security/statements.json) | 13 | 0 | 0 | 13 |
| [ml-dsa-quantum](../ml-dsa/proofs/quantum/statements.json) | 24 | 0 | 0 | 24 |
| [slh-dsa-awslc-equiv](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/statements.json) | 6 | 0 | 0 | 6 |
| [slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json) | 9 | 5 | 0 | 4 |
| [spec](../proofs/Spec/statements.json) | 29 | 0 | 0 | 29 |
| [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | 47 | 0 | 0 | 47 |
| [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | 29 | 0 | 0 | 29 |
| [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | 56 | 0 | 0 | 56 |
| [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | 31 | 0 | 0 | 31 |
| **Total** | 650 | 63 | 155 | 432 |

Shipping-linked means a selected kernel, its thin harness export, or its specific ELF fixture (including trace and witness pins), not an application binary. See `subject` in [claims.py](claims.py) and the two [ML](../ml-dsa/proofs/SOUNDNESS.md) and [SLH](../slh-dsa/proofs/SOUNDNESS.md) ledgers. Snapshot includes historical ML and the scalar SLH translation, never production verification. Modeled / support includes bridge lemmas, harness-only transforms, standalone fixtures, games, shared Spec KATs, Gate A verifier/decoder/dispatch models, Gate B signing correctness, keygen/sign refinement, cache and parallel signing models, and the SLH StackEquiv model.

## Claim map

Follow each ID for open assumptions. Targets use the actual Lean names, not invented `Spec.*` aliases. The row uses `mathInvNtt256` and `fipsUseHint`; `fipsUseHint_eq_spec` connects it to [Spec.RoundingCoeff](../ml-dsa/proofs/lean/Spec/RoundingCoeff.lean). Local ELF specifications and game bounds are not FIPS bridges.

| Open assumptions | Scope | Rust symbol or subject | Spec / target | Pinned theorem | Suite | con-ron |
| --- | --- | --- | --- | --- | --- | --- |
| [C01](TRUST.md#c01) | Modeled / support | `Model: ML-DSA-65 signing loop` | `MLDSA.fipsVerify` | `MlDsa.Proofs.mldsa65_correctness` | [ml-dsa-lean](../ml-dsa/proofs/lean/statements.json) | not yet run |
| [C02](TRUST.md#c02) | Snapshot | `Historical pre-C12: ml_dsa_65_verify_internal_bytes` | `MLDSA.Concrete.pureShake.verifyInternalBytes` | `MlDsaExtracted.VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio` | [ml-dsa-extracted-snapshot](../ml-dsa/proofs/lean-extracted/statements.json) | not yet run |
| [C03](TRUST.md#c03) | Shipping-linked | `fused_verify_row` | `MlDsaAvx512.fipsUseHint` | `MlDsaAvx512.avx512_fused_verify_row_fips204` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C04](TRUST.md#c04) | Shipping-linked | `dot_minus_montgomery16_col` | `MlDsaAvx512.montgomeryReduceLane` | `MlDsaAvx512.avx512_dot_minus_montgomery16_col_spec` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C05](TRUST.md#c05) | Shipping-linked | `use_hint_16` | `MlDsaAvx512.fipsUseHint` | `MlDsaAvx512.avx512_use_hint_16_fips204` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C06](TRUST.md#c06) | Modeled / support | `Model: fipsUseHint` | `MlDsaSpec.useHintNat` | `MlDsaAvx512.fipsUseHint_eq_spec` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C07](TRUST.md#c07) | Shipping-linked | `canonical via proof_harness` | `% MlDsaAvx512.QInt` | `MlDsaAvx512.avx512_canonical_algebraic_spec` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C08](TRUST.md#c08) | Shipping-linked | `canonical_centered via proof_harness` | `% MlDsaAvx512.QInt` | `MlDsaAvx512.avx512_canonical_centered_algebraic_spec` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C09](TRUST.md#c09) | Modeled / support | `Model: range lemma for fused_verify_row` | `MlDsaAvx512.scalarDotMinusPoly` | `MlDsaAvx512.scalarDotMinusPoly_range` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C10](TRUST.md#c10) | Modeled / support | `Witness: zero row, mask 0` | `MlDsaAvx512.verifyWitness` | `MlDsaAvx512.verify_row_accept_zero` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C11](TRUST.md#c11) | Modeled / support | `Witness: zero row, mask 1` | `MlDsaAvx512.verifyWitness` | `MlDsaAvx512.verify_row_reject_zero` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C12](TRUST.md#c12) | Modeled / support | `Harness only: ntt_256_regs → ntt_inverse_256_regs` | `MlDsaAvx512.polyOfRegs` | `MlDsaAvx512.avx512_ntt_roundtrip_canonical_eq` | [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | not yet run |
| [C13](TRUST.md#c13) | Shipping-linked | `ntt_raw_ptr::<false> → mldsa_ntt_unreduced_avx512` | `MldsaAvx512X86.scalarFwdNtt256Unreduced` | `MldsaAvx512X86.mldsa_ntt_unreduced_avx512_correct` | [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | not yet run |
| [C14](TRUST.md#c14) | Shipping-linked | `canonical_centered → mldsa_canonical_centered_avx512` | `MldsaAvx512X86.execTrace` | `MldsaAvx512X86.mldsa_canonical_centered_avx512_ct_trace` | [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | not yet run |
| [C15](TRUST.md#c15) | Modeled / support | `Model: scalar transform bridge` | `MlDsaAvx512.scalarFwdNtt256Unreduced` | `MldsaAvx512X86.scalarFwdNtt256Unreduced_bridge` | [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | not yet run |
| [C16](TRUST.md#c16) | Shipping-linked | `elem_decompose_44 → mldsa_elem_decompose_44` | `MldsaX86.elemDecompose44Spec` | `MldsaX86.mldsa_elem_decompose_44_correct` | [ml-dsa-ntt-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/statements.json) | not yet run |
| [C17](TRUST.md#c17) | Modeled / support | `Model: register MOV` | `SailX86Crosscheck.sailWriteGPR` | `SailX86Crosscheck.janus_eq_sail_mov_reg_reg` | [ml-dsa-sail-x86](../ml-dsa/proofs/sail-x86-crosscheck/statements.json) | not yet run |
| [C18](TRUST.md#c18) | Modeled / support | `Model: SHA2-128s specialization` | `Spec.slhVerify` | `Spec128.slhVerify_eq` | [slh-dsa-lean](../slh-dsa/proofs/lean/statements.json) | not yet run |
| [C19](TRUST.md#c19) | Snapshot | `Scalar snapshot: try_verify_with_context` | `SLHDSA.External.verifyPureWire` | `SlhDsaExtracted.VerifySpec.shake128s_verify_pure_wire_refines_vcvio` | [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | not yet run |
| [C20](TRUST.md#c20) | Snapshot | `Scalar snapshot: raw_slh_verify_internal` | `SLHDSA.External.verifyInternalWire` | `SlhDsaExtracted.VerifySpec.shake128s_verify_internal_wire_refines_vcvio` | [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | not yet run |
| [C21](TRUST.md#c21) | Modeled / support | `Model: verifyBatchEach` | `SlhDsaExtracted.StackEquiv.verifyItemScalar` | `SlhDsaExtracted.StackEquiv.d1_verify_batch_each_equiv_scalar` | [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | not yet run |
| [C22](TRUST.md#c22) | Modeled / support | `Model: ML-DSA-65 classical game` | `SignatureAlg.unforgeableAdvantage` | `MldsaSecurity.E2E.headline_euf_cma_mldsa65` | [ml-dsa-security](../ml-dsa/proofs/security/statements.json) | not yet run |
| [C23](TRUST.md#c23) | Modeled / support | `Model: key recovery to forgery` | `SignatureAlg.unforgeableAdvantage` | `MldsaQuantum.PQ.mldsaKeyRecoveryAdvantage_le_unforgeable` | [ml-dsa-quantum](../ml-dsa/proofs/quantum/statements.json) | not yet run |
| [C24](TRUST.md#c24) | Modeled / support | `Standalone fixtures: adrs_wots (AWS-LC and Rust)` | `AwslcSlhDsaX86.rcProgram.run` | `AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots` | [slh-dsa-awslc-equiv](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/statements.json) | not yet run |
| [C25](TRUST.md#c25) | Shipping-linked | `SigningKey::<Shake128s>::ct_eq → slhdsa_rustcrypto_sk_ct_eq` | `SlhDsaRustCrypto.Spec.skBytesEq` | `SlhDsaRustCrypto.sk_ct_eq_correct` | [slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json) | not yet run |
| [C26](TRUST.md#c26) | Shipping-linked | `slhdsa_rustcrypto_sk_ct_eq (trace)` | `SlhDsaRustCrypto.CtTrace.runTrace` | `SlhDsaRustCrypto.ct_trace_eq` | [slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json) | not yet run |
| [C27](TRUST.md#c27) | Modeled / support | `Model: Spec.Keccak.keccakF1600 zero-state KAT` | `Spec.Keccak.keccakF1600` | `Spec.Kats.keccakF1600_zero_state_kat` | [spec](../proofs/Spec/statements.json) | not yet run |
| [C28](TRUST.md#c28) | Modeled / support | `Model: Spec.Ntt forward and inverse round-trip KAT` | `Spec.Ntt.invNtt` | `Spec.Kats.ntt_single_kat` | [spec](../proofs/Spec/statements.json) | not yet run |
| [C29](TRUST.md#c29) | Modeled / support | `Model: Spec.Fips204.hintBitUnpack strict rejection KATs` | `Spec.Fips204.hintBitUnpack` | `Spec.Kats.mldsa44_hint_decode_strict_kat` | [spec](../proofs/Spec/statements.json) | not yet run |
| [C30](TRUST.md#c30) | Modeled / support | `Model: Spec.Fips205 all-12 parameter table KATs` | `Spec.Fips205.allParams` | `Spec.Kats.slhdsa_all12_params_valid` | [spec](../proofs/Spec/statements.json) | not yet run |
| [C31](TRUST.md#c31) | Modeled / support | `Model: Signature::decode canonical injectivity (ML-DSA-44/65/87)` | `MlDsaGateA.DecodeStrict.decodeSig` | `MlDsaGateA.DecodeStrict.decode_sig_strict` | [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C32](TRUST.md#c32) | Modeled / support | `Model: VerifyingKey::decode strict bijectivity (ML-DSA-44/65/87)` | `MlDsaGateA.DecodeStrict.decodePk` | `MlDsaGateA.DecodeStrict.decode_pk_strict` | [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C33](TRUST.md#c33) | Modeled / support | `Model: verify_encoded_batch = map verify_encoded_single (orchestration model)` | `MlDsaGateA.BatchEqSingle.BatchPrimitives.verifyEncodedBatch` | `MlDsaGateA.BatchEqSingle.BatchPrimitives.batch_eq_single` | [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C34](TRUST.md#c34) | Modeled / support | `Model: x86_64 CpuProfile runtime dispatch #UD-freedom` | `MlDsaGateA.DispatchAgrees.dispatchNoUD` | `MlDsaGateA.DispatchAgrees.dispatch_no_ud` | [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C35](TRUST.md#c35) | Modeled / support | `Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)` | `Spec.Fips204.verify` | `MlDsaGateA.SpecLink.verify_agrees_spec_fips204` | [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C36](TRUST.md#c36) | Modeled / support | `Model: Signature::try_from strict bijectivity (all 12 FIPS 205 sets)` | `SlhDsaGateA.decodeSig` | `SlhDsaGateA.decode_sig_strict` | [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C37](TRUST.md#c37) | Modeled / support | `Model: VerifyingKey::try_from strict bijectivity (all 12 FIPS 205 sets)` | `SlhDsaGateA.decodePk` | `SlhDsaGateA.decode_pk_strict` | [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C38](TRUST.md#c38) | Modeled / support | `Model: lane-sliced verify_batch = map verify_single (all 12 sets, orchestration model)` | `SlhDsaGateA.verifyBatchBytes` | `SlhDsaGateA.batch_eq_single` | [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C39](TRUST.md#c39) | Modeled / support | `Model: keccak / SHA-256 / SHA-512 runtime dispatch #UD-freedom` | `SlhDsaGateA.insnAllowed` | `SlhDsaGateA.dispatch_no_ud` | [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C40](TRUST.md#c40) | Modeled / support | `Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)` | `Spec.Fips205.verify` | `SlhDsaGateA.verify_agrees_spec_fips205` | [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | not yet run |
| [C41](TRUST.md#c41) | Modeled / support | `Model: FIPS 204 sign_internal -> verify_internal (ML-DSA-44/65/87)` | `Spec.Fips204.verifyInternal` | `MlDsaGateB.SignCorrect.sign_correct` | [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C42](TRUST.md#c42) | Modeled / support | `Model: SigningKey::from_seed = Spec.Fips204.keyGenInternal` | `Spec.Fips204.keyGenInternal` | `MlDsaGateB.RefinesFips.keygen_refines_fips` | [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C43](TRUST.md#c43) | Modeled / support | `Model: sign_deterministic = Spec.Fips204.signDeterministic (seed-derived keys)` | `Spec.Fips204.signDeterministic` | `MlDsaGateB.RefinesFips.sign_refines_fips` | [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C44](TRUST.md#c44) | Modeled / support | `Model: FIPS 205 sign_internal -> verify_internal (all 12 sets)` | `Spec.Fips205.verifyInternal` | `SlhDsaGateB.sign_correct_all12` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C45](TRUST.md#c45) | Modeled / support | `Model: SigningKey::from_seed = Spec.Fips205.keyGenInternal (all 12 sets)` | `Spec.Fips205.keyGenInternal` | `SlhDsaGateB.keygen_refines_fips` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C46](TRUST.md#c46) | Modeled / support | `Model: try_sign_with_context = Spec.Fips205.sign (all 12 sets)` | `Spec.Fips205.sign` | `SlhDsaGateB.sign_refines_fips` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C47](TRUST.md#c47) | Modeled / support | `Model: try_sign_with_cache_and_context = plain sign (honest cache)` | `SlhDsaGateB.Rust.trySignWithContext` | `SlhDsaGateB.cached_sign_eq_plain` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C48](TRUST.md#c48) | Modeled / support | `Model: try_sign_parallel_with_context = plain sign (all 12 sets)` | `SlhDsaGateB.Rust.trySignWithContext` | `SlhDsaGateB.parallel_sign_eq_plain` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C49](TRUST.md#c49) | Modeled / support | `Model: arbitrary well-formed cache never yields invalid signature` | `Spec.Fips205.verify` | `SlhDsaGateB.cache_ok_verifies` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
| [C50](TRUST.md#c50) | Modeled / support | `Model: layers >= 2 cache with a modified self-consistent lower layer passes the cached-signing check (all 12 sets)` | `SlhDsaGateB.Rust.trySignWithCacheAndContext` | `SlhDsaGateB.cache_alt_lower_layer_accepted` | [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | not yet run |
