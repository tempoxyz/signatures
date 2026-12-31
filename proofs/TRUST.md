# Trust boundaries

Generated for this freeze branch (`pq/freeze-phase-a-b`) by `python3 -I -B proofs/claims.py`. Edit the inputs, not this file.

[Claim map](HEADLINES.md) · con-ron: **not yet run** for every claim. These are summaries; the linked statements give the full quantifiers, preconditions and conclusions.

## Common dependencies

Allowed axioms from [suites.json](suites.json): `Classical.choice`, `Quot.sound`, `propext`. The generator checks inventory consistency, not proof terms, extraction fidelity or machine behavior.

The historical audit in [TCB.md](TCB.md) covers source R, not the freeze manifest. R = `1e0eecf48bff899a6f6a30de8a15abd6e15c902c` (current TCB.md SHA-256 `619381a904cf4d262ceb99933d937792b6a3ceb54d93f0b914deeaee3de47f77`). See its [ten patch hunks](TCB.md#patch-0035-ten-hunks-nine-files), [opacity inventory](TCB.md#opacity-inventory), [Janus patch](TCB.md#janus-and-vcvio) and [external models](TCB.md#external-model-inventory).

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

[suites.json](suites.json) SHA-256: `7c3b6aee278188362e8c7e3adbd5f80fd41f2e99a281666ecd5ce241ada1f430`.

A dash means no manifest extraction step, not a proof of source correspondence. The SLH scalar check regenerates a selected configuration. On this freeze branch, `ml-dsa-extracted-snapshot` only replays committed Lean: 0/10 patch 0035 hunks are needed for that replay because it invokes no translator. This is not a regeneration result or a statement about the manifest at R.

For C24–C26, `proofs/gate.py --all` replays proofs over embedded SLH ELF bytes. It does not rebuild either fixture. For C25–C26 only, run [slhdsa-rustcrypto/check.py](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py) separately to rebuild the current RustCrypto source and compare the bytes.

| Suite | Prerequisites | Extraction check | Statement file SHA-256 prefix |
| --- | --- | --- | --- |
| [ml-dsa-lean](../ml-dsa/proofs/lean/statements.json) | vcvio-mldsa | — | ba163381a9b5b180 |
| [ml-dsa-extracted-snapshot](../ml-dsa/proofs/lean-extracted/statements.json) | vcvio-mldsa, aeneas-mldsa | — | b01781078e527781 |
| [ml-dsa-avx512](../ml-dsa/proofs/lean-avx512/statements.json) | aeneas-mldsa | bash ml-dsa/proofs/extract-avx512/extract.sh --check | e99d4da48cac90a7 |
| [ml-dsa-avx512-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/statements.json) | aeneas-mldsa-lean, janus, fixture-avx512 | — | 9afa536e71f49826 |
| [ml-dsa-ntt-x86](../ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/statements.json) | janus, fixture-ntt | — | f71f52d518e7bf21 |
| [ml-dsa-sail-x86](../ml-dsa/proofs/sail-x86-crosscheck/statements.json) | janus, sail-x86 | — | 0be45dd06eaaee96 |
| [slh-dsa-lean](../slh-dsa/proofs/lean/statements.json) | vcvio-slhdsa | — | dd4844aee0a5223c |
| [slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json) | vcvio-slhdsa, aeneas-slhdsa | bash slh-dsa/proofs/scripts/extract.sh --check | 3bb29b0a16456fe2 |
| [ml-dsa-security](../ml-dsa/proofs/security/statements.json) | vcvio-mldsa | — | f53c063466f12dfc |
| [ml-dsa-quantum](../ml-dsa/proofs/quantum/statements.json) | vcvio-mldsa | — | 2c016a183581f7e4 |
| [slh-dsa-awslc-equiv](../slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/statements.json) | janus-slhdsa | Embedded ELF replay only; no source rebuild | 614e56e006c06bae |
| [slh-dsa-rustcrypto](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/statements.json) | janus-slhdsa | Embedded ELF replay only; no source rebuild | 59ca696618281e63 |
| [spec](../proofs/Spec/statements.json) | — | — | 04cbd02ee3d9c9c5 |
| [ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json) | — | — | b6e70346a3f559c1 |
| [slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json) | — | — | 9be3b67debf1c600 |
| [ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json) | — | — | a1a9396152ff5d9d |
| [slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json) | — | — | bcc4ab800f5b0e66 |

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

`SlhDsaExtracted.VerifySpec.shake128s_verify_pure_wire_refines_vcvio` ([slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json)) — Scalar cfg(aeneas), soft Keccak, Charon/Aeneas, cursor and ADRS models, approved primitives and wire codec. Not production lane slicing.

### C20

`SlhDsaExtracted.VerifySpec.shake128s_verify_internal_wire_refines_vcvio` ([slh-dsa-extracted](../slh-dsa/proofs/lean-extracted/statements.json)) — Scalar cfg(aeneas), soft Keccak, Charon/Aeneas, cursor and ADRS models, approved primitives and wire codec. Not production lane slicing.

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

`MlDsaGateA.DecodeStrict.decode_sig_strict` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Modeled byte decoder over valid ParamSet; proves canonical injectivity only: two byte strings that decode to the same Signature are equal. Round-trip bijectivity is pinned for the z component (tryEncodeZ_decodeZ, decodeZ_tryEncodeZ) and the public key (C32), not for the full signature. Not yet composed with extracted Rust or binary ELF.

### C32

`MlDsaGateA.DecodeStrict.decode_pk_strict` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Modeled byte decoder; proves exact-length acceptance, round-trip bijectivity and canonical injectivity. decodePk_accepts_eq_spec_fips204 proves only that Gate A decodePk and Spec.Fips204.decodePk accept the same byte strings and return the same rho; t1 agreement is not proved. decodeHint_eq_spec_hintBitUnpack proves the Gate A hint decoder has the same acceptance and decoded hint as Spec.Fips204.hintBitUnpack (k > 0). Gate A decodeSig also rejects ‖z‖∞ ≥ γ1 − β at decode time, while Spec.Fips204 performs that check in verify (checkZBound), so the two signature decoders intentionally differ in acceptance. Not yet composed with extracted Rust or binary ELF.

### C33

`MlDsaGateA.BatchEqSingle.BatchPrimitives.batch_eq_single` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Orchestration model over abstract BatchPrimitives, arbitrary lane width W > 0, rho-dedup and chunking; proves elementwise equality to modeled single verify. ParShake256 (modeled by parSponge over an abstract absorb/squeeze), sample_in_ball_batch and the AVX-512 fused reduce_row are abstracted as equal to their scalar counterparts; none is proved against Rust or ELF. Undecodable public keys occur only in the raw-byte item model (the Rust API takes fixed-size EncodedVerifyingKey<P>). Not yet composed with extracted Rust or binary ELF.

### C34

`MlDsaGateA.DispatchAgrees.dispatch_no_ud` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Valid x86_64 CpuProfile (CPUID + OSXSAVE/XCR0 invariants); proves dispatched ml-dsa backend instructions are permitted. Omits the keccak crate's own runtime dispatch (AVX2 backend needs avx2 + bmi1 + bmi2; AVX-512 backend needs avx2 + avx512f + avx512vl) used for ML-DSA hashing, and the compile-time keccak_backend cfg and runtime KECCAK_CPU_FEATURES overrides. Model of runtime detection, not linked to compiled binary.

### C35

`MlDsaGateA.SpecLink.verify_agrees_spec_fips204` ([ml-dsa-gate-a](../ml-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfiles p1, p2 and the hypothesis suite.Refines (Spec.Fips204.verify sp), which assumes every backend already equals Spec.Fips204.verify. Proves only that dispatch preserves this assumed refinement (backend consensus) and is #UD-free; no refinement of any Rust backend to Spec.Fips204.verify is proved.

### C36

`SlhDsaGateA.decode_sig_strict` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Modeled byte decoder over all 12 ParamIds; proves exact-length acceptance, round-trip bijectivity, and canonical injectivity (linked to Spec.Fips205.decodeSig by decodeSig_eq_spec_fips205). Not yet composed with extracted Rust or binary ELF.

### C37

`SlhDsaGateA.decode_pk_strict` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Modeled byte decoder over all 12 ParamIds; proves exact-length acceptance and canonical injectivity (linked to Spec.Fips205.decodePk by decodePk_eq_spec_fips205). Not yet composed with extracted Rust or binary ELF.

### C38

`SlhDsaGateA.batch_eq_single` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Orchestration model over an abstract SlhOracle, arbitrary lane width and batch length with compaction, counting-sorted WOTS+ chains, and lockstep T_k; proves elementwise equality to modeled single verify. Undecodable keys/signatures occur only in the raw-byte item model (the Rust batch API takes typed VerifyingKey and Signature values). Not yet composed with extracted Rust or binary ELF.

### C39

`SlhDsaGateA.dispatch_no_ud` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfile (x86_64 CPUID + OSXSAVE/XCR0, aarch64 HWCAP). Proves every instruction class of the selected keccak 0.2.4, sha2 0.11.0 SHA-256 and SHA-512 backends (plus the architecture baseline) satisfies the independent insnAllowed predicate; dispatch_no_ud_with_override covers every KECCAK_CPU_FEATURES value and os_disabled_xcr0_would_ud witnesses #UD when XCR0 state is OS-disabled. Does not model the compile-time keccak_backend cfg or sha2 compile-time target_feature builds (the ML-DSA counterpart, C34, also omits keccak BMI1/BMI2 dispatch and KECCAK_CPU_FEATURES). Model of runtime detection, not linked to compiled binary.

### C40

`SlhDsaGateA.verify_agrees_spec_fips205` ([slh-dsa-gate-a](../slh-dsa/proofs/lean-gate-a/statements.json)) — Valid CpuProfile plus two assumptions: impls.Sound (every hash-backend configuration equals the all-soft oracle) and that the all-soft model verifier equals Spec.Fips205.verify. Proves only that dispatch preserves this assumed refinement and is #UD-free; no refinement of the Rust verifier to Spec.Fips205.verify is proved.

### C41

`MlDsaGateB.SignCorrect.sign_correct` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Executable FIPS 204 Spec proof across ML-DSA-44/65/87; loop termination is an explicit hypothesis (signInternal ... = some sig). Spec.Fips204 bounds the signing loop by a fuel argument (instantiated in C43 as rustAttempts = 16384/13107/9362 for ML-DSA-44/65/87) and every rejection sampler by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Proved via NTT ring isomorphism, rounding identities (UseHint/MakeHint, HighBits stability), norm bounds and pk/sk/sig codec round-trips; non-vacuity witnesses pinned for all 3 sets (nonvacuous_mlDsa44/65/87). Standalone Spec proof, not linked to compiled binary.

### C42

`MlDsaGateB.RefinesFips.keygen_refines_fips` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Functional model of ml-dsa/src/signing.rs and lib.rs keygen for ML-DSA-44/65/87; abstracts Keccak/SHAKE co-scheduling, NTT/Montgomery backends, samplers and byte encoders as equal to Spec.Fips204. The Spec rejection samplers (RejNTTPoly, RejBoundedPoly) are bounded by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 algorithms and the Rust sampler fallback loops are unbounded. Not yet composed with extracted Rust or ELF.

### C43

`MlDsaGateB.RefinesFips.sign_refines_fips` ([ml-dsa-gate-b](../ml-dsa/proofs/lean-gate-b/statements.json)) — Functional model of ml-dsa/src/signing.rs try_raw_sign_mu (exact early-abort check order, branch-free u32 lane ops, signing_nonces without u16 wrap) on seed-derived keys (||s2|| <= eta from ExpandS; imported from_expanded keys are out of scope). Abstracts Keccak/SHAKE, NTT/Montgomery, magic-constant high_bits, samplers and encoders as equal to Spec.Fips204. Two fuel bounds: signDeterministic runs with fuel rustAttempts = 16384/13107/9362 (ML-DSA-44/65/87), the length of the Rust signing_nonces kappa schedule, with exhaustion modeled as none (the Rust Err path); the Spec rejection samplers (RejNTTPoly, RejBoundedPoly, SampleInBall) are bounded by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Not yet composed with extracted Rust or ELF.

### C44

`SlhDsaGateB.sign_correct_all12` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Executable FIPS 205 Spec proof across all 12 shipped SHA2/SHAKE parameter sets; proved via WOTS+ chain composition, XMSS/FORS Merkle reconstruction, d-layer hypertree induction and codec round-trips with zero hash assumptions. Standalone Spec proof, not linked to compiled binary.

### C45

`SlhDsaGateB.keygen_refines_fips` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Functional model of slh-dsa/src/signing_key.rs keygen across all 12 parameter sets; abstracts per-backend tweakable hash primitives and u16/u32/u64 address packing as equal to Spec.Fips205. Not yet composed with extracted Rust or ELF.

### C46

`SlhDsaGateB.sign_refines_fips` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Functional model of slh-dsa/src/signing_key.rs, wots.rs, xmss.rs, fors.rs and hypertree.rs (including subtree batching and 3-level auth fast path) across all 12 sets; abstracts backend tweakable hash primitives, base_2b/checksum and integer widths as equal to Spec.Fips205. Not yet composed with extracted Rust or ELF.

### C47

`SlhDsaGateB.cached_sign_eq_plain` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Functional model of slh-dsa/src/cache.rs precompute_hypertree and lookup_auth_and_root; proves byte-exact equivalence to plain signing for every layer count layers <= D (the range allowed by assert!(layers <= P::D) in cache.rs precompute; the model omits the assert and the theorem holds for every layers value) when the cache is honestly precomputed from the same key. Same hash-primitive abstraction as sign_refines_fips.

### C48

`SlhDsaGateB.parallel_sign_eq_plain` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Functional model of slh-dsa/src/parallel_sign.rs (job construction, WOTS+ chain table, ordered reassembly); proves byte-exact equivalence to sequential signing assuming Rayon par_iter().map().collect() preserves order and same hash-primitive abstraction.

### C49

`SlhDsaGateB.cache_ok_verifies` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — For ANY HypertreeCache satisfying LookupWF (N-byte nodes, enforced by Rust types), any Ok signature returned by try_sign_with_cache_and_context verifies under Spec.Fips205.verify; an accepted top-layer path climbs from the real WOTS+ leaf to PK.root (cache_top_binding). See C50 for the exact check below the top layer.

### C50

`SlhDsaGateB.cache_alt_lower_layer_accepted` ([slh-dsa-gate-b](../slh-dsa/proofs/lean-gate-b/statements.json)) — Concrete instance across all 12 sets: below the top layer, ht_sign_with_cache (slh-dsa/src/hypertree.rs) checks computed == cached_root, binding each lower cached layer to its own stored root rather than to pk_root. An arbitrary LookupWF cache bound to (pk_seed, pk_root) with one modified layer-(D-2) auth node and a matching stored root satisfies the check: try_sign_with_cache_and_context returns Ok, the signature verifies under Spec.Fips205.verify, and its bytes differ from plain signing (via the modified auth node). Scope: in slh-dsa/src/cache.rs, HypertreeCache.layer_trees is private and only constructed by precompute; top-layer uniqueness (cache_top_binding) requires collision / second-preimage resistance of H, which is not formalized here.
