# Trust boundaries

Generated from the current proof manifest by `python3 -I -B proofs/claims.py`. Edit the inputs, not this file.

[Claim map](HEADLINES.md) · con-ron in CI: **not yet run** for every claim. This column does not track local second-kernel replays. These are summaries; the linked statements give the full quantifiers, preconditions and conclusions.

## Common dependencies

Allowed axioms from [suites.json](suites.json): `Classical.choice`, `Quot.sound`, `propext`. The generator checks inventory consistency, not proof terms, extraction fidelity or machine behavior.

The historical audit in [TCB.md](TCB.md) covers source R, not the freeze manifest. R = `1e0eecf48bff899a6f6a30de8a15abd6e15c902c` (current TCB.md SHA-256 `8c32828387e9e77685e000d694d07962c5d18053b26c1dbc32e0f60f1b9ffa7f`). See its [ten patch hunks](TCB.md#patch-0035-ten-hunks-nine-files), [opacity inventory](TCB.md#opacity-inventory), [Janus patch](TCB.md#janus-and-vcvio) and [external models](TCB.md#external-model-inventory).

| Dependency | Audited pin | Trusted behavior | If wrong |
| --- | --- | --- | --- |
| Lean + Lake | v4.36.0; extracted project manifests, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | Kernel and imported environments check terms with propext, Classical.choice, Quot.sound | Invalid proof or changed target |
| Rust → LLBC | Charon 9e193f0317dacc822cc864c1798b117c70dcf7df, nightly-2026-09-17 | Monomorphization, reachability from public roots, MIR lowering and panic reconstruction | Missing branch, assertion or state change |
| LLBC → Lean | Aeneas 2e3d4488280bb8a95411db81019a7854a784861f + R patch files 0001–0032 shared, ML adds 0033–0035 | Borrow translation, error monad, target-feature assertions and builtin semantics | Wrong state, result or precondition |
| Build selection | R harness manifests; soft Keccak, `cfg(aeneas)`, ML also scalar NTT; Keccak 1804aac526cf12546dbce1fab662f0ca5a066fd8, ML module-lattice 59982ef2cedd0360e577bd4454e1d581e2c83bef | cfg-selected implementations must agree with the intended backend | Alternative implementations escape the proof |
| ML AVX-512 extraction | `ml-dsa/proofs/extract-avx512` (freeze): `proof-harness`, `default-features = false`; Keccak `809bf3eb` (Cargo.lock:72); Charon `--preset=aeneas`; soft Keccak only, no `cfg(aeneas)`, no `--opaque` flags, no `FunsExternal` module | Harness roots, intrinsic semantics and feature guards must match the intended kernels | A different path or guard can be proved |
| ML postprocessing | R, scripts/extract.sh | Adds identity clone for Copy i32 lanes; normalizes imports and paths | Changed clone behavior or namespace |
| SLH postprocessing | R, scripts/extract.sh | Qualifies Shake and inserts Unit Debug argument where regex matches | Wrong dispatch or panic representation |
| ML external types | R, MlDsaExtracted/TypesExternal.lean | Nat cursor positions (136/168), byte UnsafeCell, lists for 8 vectors, 5 byte-array borrows or 256 u32 | Invalid cursor/state, unmodeled concurrency, iteration loss |
| SLH external types | R, SlhDsaExtracted/TypesExternal.lean | Nat cursor 136; lists for one/two slices; numeric BE U32/U64 wrappers and MonoFrom instances | Wrong position, byte order or order of inputs |
| Janus base J | Giulio2002/Janus 119fcccaf1e89c5599a0507948c2ff8a45bd4e47 | AMD64 decode, execution and traces represent the processor | ELF reasoning is about another machine |
| ML fork | tempoxyz/VCVio 836385b6452c73270942f435f0493415214b3cc7 | pureShake uses Lean Keccak; decoding failure rejects; concrete parameters and FIPS transcription trusted | Proof establishes wrong byte-level target |
| SLH fork | same 836385b6 | approvedWireCodec and approvedPrimitives, internal vs pure domain/context construction | Wrong bytes or domain |

## Replay inputs

[suites.json](suites.json) SHA-256: `192c5394a319d11b2f11c7715830133d440024fbc94422c9afeabfb7b31e28ff`.

The Gate A and B checks use Aeneas `2e3d4488280bb8a95411db81019a7854a784861f` with [numbered ML patches](../ml-dsa/proofs/aeneas-patches) or [SLH patches 0001–0034](../slh-dsa/proofs/aeneas-patches). Both signing harnesses select software Keccak; ML also selects scalar NTT. The [ML](../ml-dsa/proofs/lean-gate-b/TRUSTED.md) and [SLH](../slh-dsa/proofs/lean-gate-b/TRUSTED.md) signing checks regenerate selected callers, not all callees. The open component assumptions do not establish end-to-end Rust signing correctness. See the [Gate A/B theorem audit and release probes](REFINEMENT_AUDIT.md) for the separate run without ML patch 0035.

A dash means no manifest extraction step, not a proof of source correspondence. The SLH and ML verification snapshot suites replay committed Lean without a manifest regeneration step. The ML suite needs 0/10 patch 0035 hunks for that replay because it invokes no translator. This is not a regeneration result or a statement about the manifest at R.

For C24–C26, `proofs/gate.py --all` replays proofs over embedded SLH ELF bytes. It does not rebuild either fixture. For C25–C26 only, run [slhdsa-rustcrypto/check.py](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py) separately to rebuild the current RustCrypto source and compare the bytes.

| Suite | Prerequisites | Extraction check | Statement file SHA-256 prefix |
| --- | --- | --- | --- |
| [ml-dsa-lean](../ml-dsa/proofs/lean/statements.json) | vcvio-mldsa | — | ba163381a9b5b180 |
| [ml-dsa-extracted-snapshot](../ml-dsa/proofs/lean-extracted/statements.json) | vcvio-mldsa, aeneas-mldsa | — | b01781078e527781 |
| [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/extract-avx512/extract.sh --check | 022a3e5926ec024d |
| [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | aeneas-mldsa-lean, janus, fixture-avx512 | — | 9afa536e71f49826 |
| [ml-dsa-ntt-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/statements.json) | janus, fixture-ntt | — | f71f52d518e7bf21 |
| [ml-dsa-sail-x86](../ml-dsa/proofs/sail-x86-crosscheck/statements.json) | janus, sail-x86 | — | 0be45dd06eaaee96 |
| [slh-dsa-lean](../slh-dsa/proofs/lean/statements.json) | vcvio-slhdsa | — | dd4844aee0a5223c |
| [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | vcvio-slhdsa, aeneas-slhdsa | — | 3bb29b0a16456fe2 |
| [ml-dsa-security](../ml-dsa/proofs/security/statements.json) | vcvio-mldsa | — | f53c063466f12dfc |
| [ml-dsa-quantum](../ml-dsa/proofs/quantum/statements.json) | vcvio-mldsa | — | 2c016a183581f7e4 |
| [slh-dsa-awslc-equiv](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/statements.json) | janus-slhdsa | Embedded ELF replay only; no source rebuild | 614e56e006c06bae |
| [slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json) | janus-slhdsa | Embedded ELF replay only; no source rebuild | 59ca696618281e63 |
| [spec](../proofs/Spec/statements.json) | — | — | 9b61979d1cffcd11 |
| [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/extract-gate-a/extract.sh --check | 24a93ff619ae34a0 |
| [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | aeneas-slhdsa | bash slh-dsa/proofs/extract-gate-a/extract.sh --check | d1cb5bac39d3d216 |
| [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/extract-gate-b/extract.sh --check | 8982c1c95d6a0e22 |
| [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | aeneas-slhdsa | bash slh-dsa/proofs/extract-gate-b/extract.sh --check | 057f484ad663193d |
| [ml-dsa-awslc-equiv](../ml-dsa/proofs/lean-bin-x86/mldsa-awslc-equiv/statements.json) | janus | Embedded ELF replay only; no source rebuild | d500f60f7f28196a |
| [slh-dsa-security](../slh-dsa/proofs/security/statements.json) | vcvio-slhdsa | — | 58e09764ba9c6318 |
| [slh-dsa-quantum](../slh-dsa/proofs/quantum/statements.json) | vcvio-slhdsa | — | d0b865a7b0372e1a |
| [slh-dsa-release-batch](../slh-dsa/proofs/lean-release-batch/statements.json) | aeneas-slhdsa | bash slh-dsa/proofs/lean-release-batch/extract.sh --check | a14c53f9db4e2bab |
| [acvp-kat](../proofs/acvp-kat/statements.json) | — | — | e568c380f66687d2 |
| [x86-oracle](../ml-dsa/proofs/lean-bin-x86/x86-oracle/statements.json) | janus, x86-64 Linux with AVX-512F/BW/VL/DQ, pinned fixture compiler and gcc | bash ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/build_fixture.sh | 1f8ad3053cbaa050 |
| [ml-dsa-release-avx2-kernels](../ml-dsa/proofs/lean-release-avx2/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-avx2/extract.sh --check | 2b6c1780ec10e766 |
| [ml-dsa-release-avx2-dispatch](../ml-dsa/proofs/lean-release-avx2-dispatch/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-avx2-dispatch/extract.sh --check | 5b5178312b3db7ad |
| [slh-dsa-release-keygen](../slh-dsa/proofs/lean-release-keygen/statements.json) | aeneas-slhdsa | bash slh-dsa/proofs/lean-release-keygen/extract.sh --check | 549cfe23546adacb |
| [ml-dsa-release-verify](../ml-dsa/proofs/lean-release-verify/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-verify/extract.sh --check | b8e3977f7707d700 |
| [ml-dsa-release-verify65](../ml-dsa/proofs/lean-release-verify65/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-verify65/extract.sh --check | 27a92be0eb649f6f |
| [ml-dsa-release-verify87](../ml-dsa/proofs/lean-release-verify87/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-verify87/extract.sh --check | c8d1e718eb085599 |
| [ml-dsa-release-keygen](../ml-dsa/proofs/lean-release-keygen/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-keygen/extract.sh --check | a064e88a67684c59 |
| [ml-dsa-release-keygen65](../ml-dsa/proofs/lean-release-keygen65/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-keygen65/extract.sh --check | 2940e5e161426f78 |
| [ml-dsa-release-keygen87](../ml-dsa/proofs/lean-release-keygen87/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-keygen87/extract.sh --check | 68c1cf9b046f6d63 |
| [ml-dsa-release-sign](../ml-dsa/proofs/lean-release-sign/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-sign/extract.sh --check | 355acc9d8aaabbdc |
| [ml-dsa-release-sign65](../ml-dsa/proofs/lean-release-sign65/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-sign65/extract.sh --check | a909cfddf377f8d7 |
| [ml-dsa-release-sign87](../ml-dsa/proofs/lean-release-sign87/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-sign87/extract.sh --check | 3c7492548231ba2b |
| [ml-dsa-release-batch](../ml-dsa/proofs/lean-release-batch/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-batch/extract.sh --check | 27fa1f343fbce007 |
| [ml-dsa-release-batch65](../ml-dsa/proofs/lean-release-batch65/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-batch65/extract.sh --check | 01d5400dbbe8578c |
| [ml-dsa-release-batch87](../ml-dsa/proofs/lean-release-batch87/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/lean-release-batch87/extract.sh --check | 0351cbb599af8e87 |
| [slh-dsa-release-parallel-sign](../slh-dsa/proofs/lean-release-parallel-sign/statements.json) | aeneas-slhdsa | bash slh-dsa/proofs/lean-release-parallel-sign/extract.sh --check | 5146558d63e04de1 |

## Open assumptions by claim

### C01

`MlDsa.Proofs.mldsa65_correctness` ([ml-dsa-lean](../ml-dsa/proofs/lean/statements.json)) — Primitive laws and successful bounded signing; no Rust implementation.

### C02

`MlDsaExtracted.VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio` ([ml-dsa-extracted-snapshot](../ml-dsa/proofs/lean-extracted/statements.json)) — AVX2 implies AVX; expandAWithin4096 and sampleInBallWithin4096 for decoded inputs; historical external models.

### C03

`MlDsaAvx512.avx512_fused_verify_row_fips204` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F, len(a) ≤ len(b), verifyRowBounds (L ≤ 7; a in [0,q); b,c,d in (−9q,9q), covering cached, encoded-key and batch verify callers), supplied masks, mode and concrete tables. No caller or byte stores.

### C04

`MlDsaAvx512.avx512_dot_minus_montgomery16_col_spec` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F, len(a) ≤ len(b), column < 16; offset 0, bit-vector accumulator.

### C05

`MlDsaAvx512.avx512_use_hint_16_fips204` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F, all 16 inputs below q; caller provides mode and mask.

### C06

`MlDsaAvx512.fipsUseHint_eq_spec` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — x < q; either verifyGamma2 mode. Spec.RoundingCoeff, not a Rust call.

### C07

`MlDsaAvx512.avx512_canonical_algebraic_spec` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F; each signed lane in (−q,2q); residue in [0,q).

### C08

`MlDsaAvx512.avx512_canonical_centered_algebraic_spec` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F; only (−q,q), insufficient for the final scaled product.

### C09

`MlDsaAvx512.scalarDotMinusPoly_range` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — verifyRowBounds and i < 256 imply a result in (−q,q).

### C10

`MlDsaAvx512.verify_row_accept_zero` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — L = 4, mode 44. Coefficient 0 is 0; extracted call assumes AVX-512F.

### C11

`MlDsaAvx512.verify_row_reject_zero` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — L = 4, mode 44. Coefficient 0 is 43, not 0; extracted call assumes AVX-512F.

### C12

`MlDsaAvx512.avx512_ntt_roundtrip_canonical_eq` ([ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json)) — AVX-512F, canonical input, concrete tables; coefficient identity, not pointer adapters.

### C13

`MldsaAvx512X86.mldsa_ntt_unreduced_avx512_correct` ([ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json)) — Janus, pinned ELF, loaded constants, entry registers, valid buffers identical or disjoint, output separate from constants and return slot, readable zero return sentinel (`readLE SP 8 = 0`), `Pin + 1024 ≤ 2^47`, `Pout + 1024 ≤ 2^47` and `SP + 8 ≤ 2^47`.

### C14

`MldsaAvx512X86.mldsa_canonical_centered_avx512_ct_trace` ([ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json)) — Janus, pinned ELF, entry and memory conditions. PC and base addresses only; not the write mask.

### C15

`MldsaAvx512X86.scalarFwdNtt256Unreduced_bridge` ([ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json)) — Fixed twiddle definitions; equality between models, not a call-site theorem.

### C16

`MldsaX86.mldsa_elem_decompose_44_correct` ([ml-dsa-ntt-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/statements.json)) — Janus, pinned ELF, x < q, entry registers, writable stack scratch and zero return address.

### C17

`SailX86Crosscheck.janus_eq_sail_mov_reg_reg` ([ml-dsa-sail-x86](../ml-dsa/proofs/sail-x86-crosscheck/statements.json)) — 32/64-bit register form; trusts Sail transcription, not EVEX or hardware.

### C18

`Spec128.slhVerify_eq` ([slh-dsa-lean](../slh-dsa/proofs/lean/statements.json)) — Equality to Spec128.slhVerify; both are Lean definitions.

### C19

`SlhDsaExtracted.VerifySpec.shake128s_verify_pure_wire_refines_vcvio` ([slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json)) — Historical scalar translation, soft Keccak, Charon/Aeneas, cursor and ADRS models, approved primitives and wire codec. Not production lane slicing.

### C20

`SlhDsaExtracted.VerifySpec.shake128s_verify_internal_wire_refines_vcvio` ([slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json)) — Historical scalar translation, soft Keccak, Charon/Aeneas, cursor and ADRS models, approved primitives and wire codec. Not production lane slicing.

### C21

`SlhDsaExtracted.StackEquiv.d1_verify_batch_each_equiv_scalar` ([slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json)) — Abstract VerifyOps and LaneSpec; no link to production dispatch.

### C22

`MldsaSecurity.E2E.headline_euf_cma_mldsa65` ([ml-dsa-security](../ml-dsa/proofs/security/statements.json)) — Sign/hash query bound; component advantages and simulation losses remain in the bound.

### C23

`MldsaQuantum.PQ.mldsaKeyRecoveryAdvantage_le_unforgeable` ([ml-dsa-quantum](../ml-dsa/proofs/quantum/statements.json)) — Abstract scheme, runtime and fixed message; no numerical guarantee on any implementation.

### C24

`AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots` ([slh-dsa-awslc-equiv](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/statements.json)) — Janus, matching initial memory and arguments, writable output, each readable return slot disjoint from output and zero (`readLE SP_aws 8 = 0` and `readLE SP_rc 8 = 0`); compares final memory only.

### C25

`SlhDsaRustCrypto.sk_ct_eq_correct` ([slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json)) — Janus, fixture bytes, Setup, entry registers and OutCode return below 2^47.

### C26

`SlhDsaRustCrypto.ct_trace_eq` ([slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json)) — Two Setup states, same public addresses and allowed return; only the recorded ISA trace.

### C27

`Spec.Kats.keccakF1600_zero_state_kat` ([spec](../proofs/Spec/statements.json)) — Kernel-checked FIPS 202 zero-state permutation KAT in shared zero-dependency Spec; standalone specification check, not linked to Rust or ELF.

### C28

`Spec.Kats.ntt_single_kat` ([spec](../proofs/Spec/statements.json)) — Kernel-checked FIPS 204 NTT evaluation and round-trip KAT on sparse test polynomial; standalone specification check, not linked to Rust or ELF.

### C29

`Spec.Kats.mldsa44_hint_decode_strict_kat` ([spec](../proofs/Spec/statements.json)) — Kernel-checked FIPS 204 ML-DSA-44 strict HintBitUnpack accept/reject KATs; standalone specification check, not linked to Rust or ELF.

### C30

`Spec.Kats.slhdsa_all12_params_valid` ([spec](../proofs/Spec/statements.json)) — Kernel-checked FIPS 205 Table 2 size and algebraic invariants across all 12 parameter sets; standalone specification check, not linked to Rust or ELF.

### C31

`MlDsaGateA.DecodeStrict.sig44_refines` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Every fixed-size input, production scalar non-allocating build. Rust implements `decodeSig` filtered by `checkZBound`. The corresponding `sig65_refines` and `sig87_refines` pins cover the other sets; `hint*_refines` pins link each hint to hintBitUnpack. The `sig*_strict` and `hint*_strict` pins give canonical injectivity. See the [translation boundary](../ml-dsa/proofs/lean-gate-a/TRUSTED.md).

### C32

`MlDsaGateA.DecodeStrict.key44_refines` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — On every normal return, rho and every t1 coefficient agree with the specification. The `key65_refines` and `key87_refines` pins cover the other sets. The `key*_returns` pins give the exact split and total t1 decoding, then constructor return conditional only on expansion and precomputation for those specific arguments. The [scalar extraction](../ml-dsa/proofs/lean-gate-a/TRUSTED.md) does not establish termination or correctness of cache construction or matrix/hash expansion.

### C33

`MlDsaGateA.BatchEqSingle.BatchPrimitives.batch_eq_single` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Orchestration model over abstract BatchPrimitives, arbitrary lane width W > 0, rho-dedup and chunking; proves elementwise equality to modeled single verify. ParShake256 (modeled by parSponge over an abstract absorb/squeeze), sample_in_ball_batch and the AVX-512 fused reduce_row are abstracted as equal to their scalar counterparts; none is proved against Rust or ELF. Undecodable public keys occur only in the raw-byte item model (the Rust API takes fixed-size EncodedVerifyingKey<P>). Not yet composed with extracted Rust or binary ELF.

### C34

`MlDsaGateA.DispatchAgrees.dispatch_no_ud` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Valid x86_64 CpuProfile (CPUID + OSXSAVE/XCR0 invariants); proves dispatched ml-dsa backend instructions are permitted. Omits the keccak crate's own runtime dispatch (AVX2 backend needs avx2 + bmi1 + bmi2; AVX-512 backend needs avx2 + avx512f + avx512vl) used for ML-DSA hashing, and the compile-time keccak_backend cfg and runtime KECCAK_CPU_FEATURES overrides. Model of runtime detection, not linked to compiled binary.

### C35

`MlDsaGateA.SpecLink.verify_agrees_spec_fips204` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfiles p1, p2 and the hypothesis suite.Refines (Spec.Fips204.verify sp), which assumes every backend already equals Spec.Fips204.verify. Proves only that dispatch preserves this assumed refinement (backend consensus) and is #UD-free; no refinement of any Rust backend to Spec.Fips204.verify is proved.

### C36

`SlhDsaGateA.Wire.Shake.sig_refines` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — All input lengths, including errors; all three signature regions. For SHAKE-128s, `Wire.Shake.sig_lanes_refine_fips205` proves the actual decoded FORS, WOTS+ and XMSS inputs equal the corresponding `Spec.Fips205.block` slices. The parallel `Sha2.sig_refines` and both `sig_strict` pins cover the second hash family and canonical injectivity. [Release alloc build and indexed loops](../slh-dsa/proofs/lean-gate-a/TRUSTED.md); the other ten sets are not covered by these Rust proofs.

### C37

`SlhDsaGateA.Wire.Shake.key_refines` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — All input lengths, including errors; both key fields. See also `Sha2.key_refines` and both `key_strict` pins for the second hash family and canonical injectivity. [Release alloc build](../slh-dsa/proofs/lean-gate-a/TRUSTED.md); not a verifier proof.

### C38

`SlhDsaGateA.batch_eq_single` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Orchestration model using the shared FIPS 205 wire decoders and an abstract SlhOracle, arbitrary lane width and batch length with compaction, counting-sorted WOTS+ chains, and lockstep T_k; proves elementwise equality to modeled single verify. Undecodable keys/signatures occur only in the raw-byte item model (the Rust batch API takes typed VerifyingKey and Signature values). Not yet composed with extracted Rust or binary ELF.

### C39

`SlhDsaGateA.dispatch_no_ud` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfile (x86_64 CPUID + OSXSAVE/XCR0, aarch64 HWCAP). Proves every instruction class of the selected keccak 0.2.4, sha2 0.11.0 SHA-256 and SHA-512 backends (plus the architecture baseline) satisfies the independent insnAllowed predicate; dispatch_no_ud_with_override covers every KECCAK_CPU_FEATURES value and os_disabled_xcr0_would_ud witnesses #UD when XCR0 state is OS-disabled. Does not model the compile-time keccak_backend cfg or sha2 compile-time target_feature builds (the ML-DSA counterpart, C34, also omits keccak BMI1/BMI2 dispatch and KECCAK_CPU_FEATURES). Model of runtime detection, not linked to compiled binary.

### C40

`SlhDsaGateA.verify_agrees_spec_fips205` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfile plus two assumptions: impls.Sound (every hash-backend configuration equals the all-soft oracle) and that the all-soft model verifier equals Spec.Fips205.verify. Proves only that dispatch preserves this assumed refinement and is #UD-free; no refinement of the Rust verifier to Spec.Fips205.verify is proved.

### C41

`MlDsaGateB.SignCorrect.sign_correct` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Executable FIPS 204 Spec proof across ML-DSA-44/65/87; loop termination is an explicit hypothesis (signInternal ... = some sig). Spec.Fips204 bounds the signing loop by a fuel argument and every rejection sampler by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Proved via NTT ring isomorphism, rounding identities (UseHint/MakeHint, HighBits stability), norm bounds and pk/sk/sig codec round-trips; non-vacuity witnesses pinned for all 3 sets (nonvacuous_mlDsa44/65/87). Standalone Spec proof, not linked to compiled binary.

### C42

`MlDsaGateB.RefinesFips.coeff_from_half_byte` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Live scalar Charon/Aeneas extraction of the private Algorithm 15 helper. For every four-bit input, the flag and accepted residue agree with the Spec. A rejected coefficient is unspecified. This does not cover ExpandS, key generation or the vectorized sampler. See [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md).

### C43

`MlDsaGateB.EntryPoints.context44` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Extracted public method and raw dispatch, universally quantified over all unlinked callees. The Rust return is Ok(None) through the harness, independently of any encoder, message or key. Corresponding context65 and context87 pins cover the other two parameter sets. No valid-context signing or whole-key proof follows from this check.

### C44

`MlDsaGateB.EntryPoints.keygen44_of_components` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — For a successful return only, assuming XofLaws and Keygen44Laws for SHAKE, samplers, NTT product, addition, rounding and public-key encoding. The proof derives canonical inputs to addition and rounding and ten-bit inputs to public-key encoding. The conclusion uses the Spec representation of the returned typed secret key and checks tr. Those obligations remain open. See [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md).

### C45

`MlDsaGateB.EntryPoints.deterministic44_of_components` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — For two successful returns within the nonce budget, assuming the key relation, SHAKE, iteration and per-kernel contracts. The generated message framing and the four rejection checks are composed with the Spec; the rejection loop is linked by induction. The conclusion uses the Spec encoder on the typed signature, not the Rust byte encoder. The internal44_of_components pin covers sign_internal. No termination claim; see [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md).

### C46

`MlDsaGateB.HintPack.pack44` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Both loops of the extracted production packer for every matrix of weight at most omega, including all position bytes, padding and row cuts. Corresponding pack65 and pack87 pins cover the other two parameter sets. No full signature encoding or signer claim. Scalar proof-harness Power2Round, Decompose, HighBits, LowBits and centered norm are separate coefficient pins, not a proof of the optimized array paths.

### C47

`SlhDsaGateB.sign_correct_all12` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Executable FIPS 205 Spec proof across all 12 shipped SHA2/SHAKE parameter sets; proved via WOTS+ chain composition, XMSS/FORS Merkle reconstruction, d-layer hypertree induction and codec round-trips with zero hash assumptions. Standalone Spec proof, not linked to compiled binary.

### C48

`SlhDsaGateB.keygen_refines_fips` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Three 16-byte inputs. Requires XmssRootCorrect for the bottom-up computation of the top XMSS tree. Compares field encodings, not Rust byte writers. See [the translation boundary](../slh-dsa/proofs/lean-gate-b/TRUSTED.md).

### C49

`SlhDsaGateB.sign_refines_fips` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — PRFmsg and Hmsg assume SHAKE256 sponge cursor absorption, first-block squeezing and Keccak-f[1600] correctness. SignComponents also requires FORS signing and recovery, and hypertree signing correctness. Byte views of returned fields, not a Rust serialization proof.

### C50

`SlhDsaGateB.cached_sign_eq_plain` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Requires successful precomputation and CacheLayersValid (local evaluation, path and root conditions). The two generated loops agree under those conditions; the zero-layer case needs no component hypotheses.

### C51

`SlhDsaGateB.split_digest_refines_fips` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Every 30-byte digest gives the FIPS 205 message prefix and tree and leaf indices.

### C52

`SlhDsaGateB.precompute_binding` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Whenever precomputation succeeds, both key fields are preserved. No assertion of successful allocation or correct node values.

### C53

`SlhDsaGateB.cache_rejects_wrong_binding` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Either public-key field differing suffices for rejection. No Rayon result is claimed.

### C54

`AwslcMldsaX86.elf_equiv_mldsa_butterfly` ([ml-dsa-awslc-equiv](../ml-dsa/proofs/lean-bin-x86/mldsa-awslc-equiv/statements.json)) — Janus replay of embedded bytes only. Matching low 32 bits of the three inputs, writable outputs disjoint from readable zero return slots. The HighBits pins compare return registers only.

### C55

`MLink.Sha2Set.signatureBytes_eq` ([slh-dsa-security](../slh-dsa/proofs/security/statements.json)) — MLink.Basic compares VCVio parameters with the local BitVec specification. No codec or Rust correspondence follows from length equality.

### C56

`PQ.QROM.Hidden.search_le` ([slh-dsa-quantum](../slh-dsa/proofs/quantum/statements.json)) — Finite weighted worlds of total mass at most one, a hidden marked set and two oracles agreeing outside that set. No concrete hash instantiation.

### C57

`SlhRelease.verify_refines_fips205` ([slh-dsa-release-batch](../slh-dsa/proofs/lean-release-batch/statements.json)) — Unfiltered release MIR (portable dispatch); typed keys and signatures, not wire parsing or SIMD.

### C58

`SlhRelease.batch_eq_single` ([slh-dsa-release-batch](../slh-dsa/proofs/lean-release-batch/statements.json)) — Matching input/output slice lengths; portable dispatch; mismatched lengths provably panic.

### C59

`SlhRelease.batch_refines_fips205` ([slh-dsa-release-batch](../slh-dsa/proofs/lean-release-batch/statements.json)) — Matching input/output slice lengths; portable dispatch.

### C60

`MlReleaseAvx2.interleave_64_refines` ([ml-dsa-release-avx2-kernels](../ml-dsa/proofs/lean-release-avx2/statements.json)) — Eight words in each output; direct call in scalar-dispatch extraction, not a full transform.

### C61

`Avx2Dispatch.forward_selects` ([ml-dsa-release-avx2-dispatch](../ml-dsa/proofs/lean-release-avx2-dispatch/statements.json)) — AVX2 release target; equality of calls, not transform correctness.

### C62

`Avx2Dispatch.p1600_avx2_lanes_refines` ([ml-dsa-release-avx2-dispatch](../ml-dsa/proofs/lean-release-avx2-dispatch/statements.json)) — Four independent inputs, modeled AVX/AVX2/SSE2 availability, intrinsic semantics and exclusive slice stores.

### C63

`SlhKeygenRelease.keygen_refines_fips205` ([slh-dsa-release-keygen](../slh-dsa/proofs/lean-release-keygen/statements.json)) — Unfiltered release MIR (portable dispatch); typed 16-byte seeds.

### C64

`SlhKeygenRelease.t_many_refines` ([slh-dsa-release-keygen](../slh-dsa/proofs/lean-release-keygen/statements.json)) — Unfiltered release MIR (portable dispatch); 8-leaf WOTS+ compression.

### C65

`MlRelease.verify_of_samples` ([ml-dsa-release-verify](../ml-dsa/proofs/lean-release-verify/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C66

`MlRelease.verify_accepts` ([ml-dsa-release-verify](../ml-dsa/proofs/lean-release-verify/statements.json)) — Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs.

### C67

`MlRelease65.verify65_of_samples` ([ml-dsa-release-verify65](../ml-dsa/proofs/lean-release-verify65/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C68

`MlRelease65.verify65_accepts` ([ml-dsa-release-verify65](../ml-dsa/proofs/lean-release-verify65/statements.json)) — Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs.

### C69

`MlRelease87.verify87_of_samples` ([ml-dsa-release-verify87](../ml-dsa/proofs/lean-release-verify87/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C70

`MlRelease87.verify87_accepts` ([ml-dsa-release-verify87](../ml-dsa/proofs/lean-release-verify87/statements.json)) — Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs.

### C71

`MlRelease.keygen_of_samples` ([ml-dsa-release-keygen](../ml-dsa/proofs/lean-release-keygen/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C72

`MlRelease.keygen_refines_fips204` ([ml-dsa-release-keygen](../ml-dsa/proofs/lean-release-keygen/statements.json)) — Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs.

### C73

`MlRelease65.keygen65_of_samples` ([ml-dsa-release-keygen65](../ml-dsa/proofs/lean-release-keygen65/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C74

`MlRelease65.keygen65_refines_fips204` ([ml-dsa-release-keygen65](../ml-dsa/proofs/lean-release-keygen65/statements.json)) — Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs.

### C75

`MlRelease87.keygen87_of_samples` ([ml-dsa-release-keygen87](../ml-dsa/proofs/lean-release-keygen87/statements.json)) — Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling.

### C76

`MlRelease87.keygen87_refines_fips204` ([ml-dsa-release-keygen87](../ml-dsa/proofs/lean-release-keygen87/statements.json)) — Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs.

### C77

`MlRelease.Signing.sign_of_samples` ([ml-dsa-release-sign](../ml-dsa/proofs/lean-release-sign/statements.json)) — Unfiltered release MIR (scalar backend); fuel ≤ 16384, KeyMatches, ValidKey, SamplesComplete.

### C78

`MlRelease.Signing.sign_refines_fips204` ([ml-dsa-release-sign](../ml-dsa/proofs/lean-release-sign/statements.json)) — Unfiltered release MIR (scalar backend); framed message, fuel ≤ 16384, KeyMatches, ValidKey, SamplesComplete.

### C79

`MlRelease65.Signing.sign_of_samples` ([ml-dsa-release-sign65](../ml-dsa/proofs/lean-release-sign65/statements.json)) — Unfiltered release MIR (scalar backend); fuel ≤ 13107, KeyMatches, ValidKey, SamplesComplete.

### C80

`MlRelease65.Signing.sign_refines_fips204` ([ml-dsa-release-sign65](../ml-dsa/proofs/lean-release-sign65/statements.json)) — Unfiltered release MIR (scalar backend); framed message, fuel ≤ 13107, KeyMatches, ValidKey, SamplesComplete.

### C81

`MlRelease87.Signing.sign_of_samples` ([ml-dsa-release-sign87](../ml-dsa/proofs/lean-release-sign87/statements.json)) — Unfiltered release MIR (scalar backend); fuel ≤ 9362, KeyMatches, ValidKey, SamplesComplete.

### C82

`MlRelease87.Signing.sign_refines_fips204` ([ml-dsa-release-sign87](../ml-dsa/proofs/lean-release-sign87/statements.json)) — Unfiltered release MIR (scalar backend); framed message, fuel ≤ 9362, KeyMatches, ValidKey, SamplesComplete.

### C83

`MlRelease.batch_refines_fips204` ([ml-dsa-release-batch](../ml-dsa/proofs/lean-release-batch/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C84

`MlRelease.batch_eq_single` ([ml-dsa-release-batch](../ml-dsa/proofs/lean-release-batch/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C85

`MlRelease.batch_accepts` ([ml-dsa-release-batch](../ml-dsa/proofs/lean-release-batch/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and all items valid.

### C86

`MlRelease.batch_refines_fips204` ([ml-dsa-release-batch65](../ml-dsa/proofs/lean-release-batch65/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C87

`MlRelease.batch_eq_single` ([ml-dsa-release-batch65](../ml-dsa/proofs/lean-release-batch65/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C88

`MlRelease.batch_accepts` ([ml-dsa-release-batch65](../ml-dsa/proofs/lean-release-batch65/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and all items valid.

### C89

`MlRelease.batch_refines_fips204` ([ml-dsa-release-batch87](../ml-dsa/proofs/lean-release-batch87/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C90

`MlRelease.batch_eq_single` ([ml-dsa-release-batch87](../ml-dsa/proofs/lean-release-batch87/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete.

### C91

`MlRelease.batch_accepts` ([ml-dsa-release-batch87](../ml-dsa/proofs/lean-release-batch87/statements.json)) — Unfiltered release MIR (scalar backend); matching output slice length and all items valid.

### C92

`SlhSignRelease.sign_refines_fips205` ([slh-dsa-release-parallel-sign](../slh-dsa/proofs/lean-release-parallel-sign/statements.json)) — Unfiltered release MIR (portable dispatch); typed key and message/context slices.

### C93

`SlhParallel.parallel_sign_refines_fips205` ([slh-dsa-release-parallel-sign](../slh-dsa/proofs/lean-release-parallel-sign/statements.json)) — Unfiltered release MIR (portable dispatch); Rayon job execution modeled sequentially.

### C94

`SlhParallel.parallel_sign_eq_sign` ([slh-dsa-release-parallel-sign](../slh-dsa/proofs/lean-release-parallel-sign/statements.json)) — Unfiltered release MIR (portable dispatch); bit-for-bit equality to scalar sign.
