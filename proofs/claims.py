#!/usr/bin/env python3
"""Render the claim index and trust summary; --check never writes or runs Lean."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SHIPPING = "Shipping-linked"
SNAPSHOT = "Snapshot"
MODEL = "Modeled / support"
STATUS = "not yet run"

# Editorial mapping: the pins do not encode Rust provenance. Require each named
# target to occur in the corresponding type, and reject missing suites or pins.
# An entry is (theorem, subject, exact target token, remaining conditions).
ROW = ("AVX-512F, len(a) ≤ len(b), verifyRowBounds (L ≤ 7; a in [0,q); "
       "b,c,d in (−9q,9q), covering cached, encoded-key and batch verify callers), supplied masks, mode and concrete tables. No caller or byte stores.")
WIRE = ("Historical scalar translation, soft Keccak, Charon/Aeneas, cursor and ADRS models, "
        "approved primitives and wire codec. Not production lane slicing.")
CLAIMS = {
    # Executable checks have support pins, not algorithm-level headline claims.
    "acvp-kat": [],
    "x86-oracle": [],
    "ml-dsa-release-avx2-kernels": [
        ("MlReleaseAvx2.interleave_64_refines", "interleave_64", "Interleaves 2",
         "Eight words in each output; direct call in scalar-dispatch extraction, not a full transform."),
    ],
    "ml-dsa-release-avx2-dispatch": [
        ("Avx2Dispatch.forward_selects", "forward_into", "avx2.ntt",
         "AVX2 release target; equality of calls, not transform correctness."),
        ("Avx2Dispatch.p1600_avx2_lanes_refines", "p1600_avx2_lanes", "Spec.Keccak.keccakF1600",
         "Four independent inputs, modeled AVX/AVX2/SSE2 availability, intrinsic semantics and exclusive slice stores."),
    ],
    "ml-dsa-avx512": [
        ("MlDsaAvx512.avx512_fused_verify_row_fips204", "fused_verify_row",
         "MlDsaAvx512.fipsUseHint", ROW),
        ("MlDsaAvx512.avx512_dot_minus_montgomery16_col_spec", "dot_minus_montgomery16_col",
         "MlDsaAvx512.montgomeryReduceLane", "AVX-512F, len(a) ≤ len(b), column < 16; offset 0, bit-vector accumulator."),
        ("MlDsaAvx512.avx512_use_hint_16_fips204", "use_hint_16",
         "MlDsaAvx512.fipsUseHint", "AVX-512F, all 16 inputs below q; caller provides mode and mask."),
        ("MlDsaAvx512.fipsUseHint_eq_spec", "Model: fipsUseHint",
         "MlDsaSpec.useHintNat", "x < q; either verifyGamma2 mode. Spec.RoundingCoeff, not a Rust call."),
        ("MlDsaAvx512.avx512_canonical_algebraic_spec", "canonical via proof_harness",
         "% MlDsaAvx512.QInt", "AVX-512F; each signed lane in (−q,2q); residue in [0,q)."),
        ("MlDsaAvx512.avx512_canonical_centered_algebraic_spec", "canonical_centered via proof_harness",
         "% MlDsaAvx512.QInt", "AVX-512F; only (−q,q), insufficient for the final scaled product."),
        ("MlDsaAvx512.scalarDotMinusPoly_range", "Model: range lemma for fused_verify_row",
         "MlDsaAvx512.scalarDotMinusPoly", "verifyRowBounds and i < 256 imply a result in (−q,q)."),
        ("MlDsaAvx512.verify_row_accept_zero", "Witness: zero row, mask 0",
         "MlDsaAvx512.verifyWitness", "L = 4, mode 44. Coefficient 0 is 0; extracted call assumes AVX-512F."),
        ("MlDsaAvx512.verify_row_reject_zero", "Witness: zero row, mask 1",
         "MlDsaAvx512.verifyWitness", "L = 4, mode 44. Coefficient 0 is 43, not 0; extracted call assumes AVX-512F."),
        ("MlDsaAvx512.avx512_ntt_roundtrip_canonical_eq", "Harness only: ntt_256_regs → ntt_inverse_256_regs",
         "MlDsaAvx512.polyOfRegs", "AVX-512F, canonical input, concrete tables; coefficient identity, not pointer adapters."),
    ],
    "ml-dsa-avx512-x86": [
        ("MldsaAvx512X86.mldsa_ntt_unreduced_avx512_correct",
         "ntt_raw_ptr::<false> → mldsa_ntt_unreduced_avx512",
         "MldsaAvx512X86.scalarFwdNtt256Unreduced",
         "Janus, pinned ELF, loaded constants, entry registers, valid buffers identical or disjoint, output separate from constants and return slot, readable zero return sentinel (`readLE SP 8 = 0`), `Pin + 1024 ≤ 2^47`, `Pout + 1024 ≤ 2^47` and `SP + 8 ≤ 2^47`."),
        ("MldsaAvx512X86.mldsa_canonical_centered_avx512_ct_trace",
         "canonical_centered → mldsa_canonical_centered_avx512",
         "MldsaAvx512X86.execTrace", "Janus, pinned ELF, entry and memory conditions. PC and base addresses only; not the write mask."),
        ("MldsaAvx512X86.scalarFwdNtt256Unreduced_bridge", "Model: scalar transform bridge",
         "MlDsaAvx512.scalarFwdNtt256Unreduced", "Fixed twiddle definitions; equality between models, not a call-site theorem."),
    ],
    "ml-dsa-ntt-x86": [
        ("MldsaX86.mldsa_elem_decompose_44_correct", "elem_decompose_44 → mldsa_elem_decompose_44",
         "MldsaX86.elemDecompose44Spec", "Janus, pinned ELF, x < q, entry registers, writable stack scratch and zero return address."),
    ],
    "slh-dsa-rustcrypto": [
        ("SlhDsaRustCrypto.sk_ct_eq_correct", "SigningKey::<Shake128s>::ct_eq → slhdsa_rustcrypto_sk_ct_eq",
         "SlhDsaRustCrypto.Spec.skBytesEq", "Janus, fixture bytes, Setup, entry registers and OutCode return below 2^47."),
        ("SlhDsaRustCrypto.ct_trace_eq", "slhdsa_rustcrypto_sk_ct_eq (trace)",
         "SlhDsaRustCrypto.CtTrace.runTrace", "Two Setup states, same public addresses and allowed return; only the recorded ISA trace."),
    ],
    "ml-dsa-extracted-snapshot": [
        ("MlDsaExtracted.VerifyInternalSpec.ml_dsa_65_verify_internal_bytes_refines_vcvio",
         "Historical pre-C12: ml_dsa_65_verify_internal_bytes", "MLDSA.Concrete.pureShake.verifyInternalBytes",
         "AVX2 implies AVX; expandAWithin4096 and sampleInBallWithin4096 for decoded inputs; historical external models."),
    ],
    "slh-dsa-extracted": [
        ("SlhDsaExtracted.VerifySpec.shake128s_verify_pure_wire_refines_vcvio",
         "Scalar snapshot: try_verify_with_context", "SLHDSA.External.verifyPureWire", WIRE),
        ("SlhDsaExtracted.VerifySpec.shake128s_verify_internal_wire_refines_vcvio",
         "Scalar snapshot: raw_slh_verify_internal", "SLHDSA.External.verifyInternalWire", WIRE),
        ("SlhDsaExtracted.StackEquiv.d1_verify_batch_each_equiv_scalar",
         "Model: verifyBatchEach", "SlhDsaExtracted.StackEquiv.verifyItemScalar",
         "Abstract VerifyOps and LaneSpec; no link to production dispatch."),
    ],
    "ml-dsa-lean": [
        ("MlDsa.Proofs.mldsa65_correctness", "Model: ML-DSA-65 signing loop",
         "MLDSA.fipsVerify", "Primitive laws and successful bounded signing; no Rust implementation."),
    ],
    "slh-dsa-lean": [
        ("Spec128.slhVerify_eq", "Model: SHA2-128s specialization",
         "Spec.slhVerify", "Equality to Spec128.slhVerify; both are Lean definitions."),
    ],
    "ml-dsa-sail-x86": [
        ("SailX86Crosscheck.janus_eq_sail_mov_reg_reg", "Model: register MOV",
         "SailX86Crosscheck.sailWriteGPR", "32/64-bit register form; trusts Sail transcription, not EVEX or hardware."),
    ],
    "slh-dsa-awslc-equiv": [
        ("AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots", "Standalone fixtures: adrs_wots (AWS-LC and Rust)",
         "AwslcSlhDsaX86.rcProgram.run", "Janus, matching initial memory and arguments, writable output, each readable return slot disjoint from output and zero (`readLE SP_aws 8 = 0` and `readLE SP_rc 8 = 0`); compares final memory only."),
    ],
    "ml-dsa-security": [
        ("MldsaSecurity.E2E.headline_euf_cma_mldsa65", "Model: ML-DSA-65 classical game",
         "SignatureAlg.unforgeableAdvantage", "Sign/hash query bound; component advantages and simulation losses remain in the bound."),
    ],
    "ml-dsa-quantum": [
        ("MldsaQuantum.PQ.mldsaKeyRecoveryAdvantage_le_unforgeable", "Model: key recovery to forgery",
         "SignatureAlg.unforgeableAdvantage", "Abstract scheme, runtime and fixed message; no numerical guarantee on any implementation."),
    ],
    "spec": [
        ("Spec.Kats.keccakF1600_zero_state_kat", "Model: Spec.Keccak.keccakF1600 zero-state KAT",
         "Spec.Keccak.keccakF1600", "Kernel-checked FIPS 202 zero-state permutation KAT in shared zero-dependency Spec; standalone specification check, not linked to Rust or ELF."),
        ("Spec.Kats.ntt_single_kat", "Model: Spec.Ntt forward and inverse round-trip KAT",
         "Spec.Ntt.invNtt", "Kernel-checked FIPS 204 NTT evaluation and round-trip KAT on sparse test polynomial; standalone specification check, not linked to Rust or ELF."),
        ("Spec.Kats.mldsa44_hint_decode_strict_kat", "Model: Spec.Fips204.hintBitUnpack strict rejection KATs",
         "Spec.Fips204.hintBitUnpack", "Kernel-checked FIPS 204 ML-DSA-44 strict HintBitUnpack accept/reject KATs; standalone specification check, not linked to Rust or ELF."),
        ("Spec.Kats.slhdsa_all12_params_valid", "Model: Spec.Fips205 all-12 parameter table KATs",
         "Spec.Fips205.allParams", "Kernel-checked FIPS 205 Table 2 size and algebraic invariants across all 12 parameter sets; standalone specification check, not linked to Rust or ELF."),
    ],
    "ml-dsa-gate-a": [
        ("MlDsaGateA.DecodeStrict.sig44_refines", "Signature::decode = decodeSig filtered by checkZBound (ML-DSA-44/65/87)",
         "Spec.Fips204.decodeSig", "Every fixed-size input, production scalar non-allocating build. Rust implements `decodeSig` filtered by `checkZBound`. The corresponding `sig65_refines` and `sig87_refines` pins cover the other sets; `hint*_refines` pins link each hint to hintBitUnpack. The `sig*_strict` and `hint*_strict` pins give canonical injectivity. See the [translation boundary](../ml-dsa/proofs/lean-gate-a/TRUSTED.md)."),
        ("MlDsaGateA.DecodeStrict.key44_refines", "VerifyingKey::decode (ML-DSA-44/65/87)",
         "Spec.Fips204.decodePk", "On every normal return, rho and every t1 coefficient agree with the specification. The `key65_refines` and `key87_refines` pins cover the other sets. The `key*_returns` pins give the exact split and total t1 decoding, then constructor return conditional only on expansion and precomputation for those specific arguments. The [scalar extraction](../ml-dsa/proofs/lean-gate-a/TRUSTED.md) does not establish termination or correctness of cache construction or matrix/hash expansion."),
        ("MlDsaGateA.BatchEqSingle.BatchPrimitives.batch_eq_single", "Model: verify_encoded_batch = map verify_encoded_single (orchestration model)",
         "MlDsaGateA.BatchEqSingle.BatchPrimitives.verifyEncodedBatch", "Orchestration model over abstract BatchPrimitives, arbitrary lane width W > 0, rho-dedup and chunking; proves elementwise equality to modeled single verify. ParShake256 (modeled by parSponge over an abstract absorb/squeeze), sample_in_ball_batch and the AVX-512 fused reduce_row are abstracted as equal to their scalar counterparts; none is proved against Rust or ELF. Undecodable public keys occur only in the raw-byte item model (the Rust API takes fixed-size EncodedVerifyingKey<P>). Not yet composed with extracted Rust or binary ELF."),
        ("MlDsaGateA.DispatchAgrees.dispatch_no_ud", "Model: x86_64 CpuProfile runtime dispatch #UD-freedom",
         "MlDsaGateA.DispatchAgrees.dispatchNoUD", "Valid x86_64 CpuProfile (CPUID + OSXSAVE/XCR0 invariants); proves dispatched ml-dsa backend instructions are permitted. Omits the keccak crate's own runtime dispatch (AVX2 backend needs avx2 + bmi1 + bmi2; AVX-512 backend needs avx2 + avx512f + avx512vl) used for ML-DSA hashing, and the compile-time keccak_backend cfg and runtime KECCAK_CPU_FEATURES overrides. Model of runtime detection, not linked to compiled binary."),
        ("MlDsaGateA.SpecLink.verify_agrees_spec_fips204", "Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)",
         "Spec.Fips204.verify", "Valid CpuProfiles p1, p2 and the hypothesis suite.Refines (Spec.Fips204.verify sp), which assumes every backend already equals Spec.Fips204.verify. Proves only that dispatch preserves this assumed refinement (backend consensus) and is #UD-free; no refinement of any Rust backend to Spec.Fips204.verify is proved."),
    ],
    "slh-dsa-gate-a": [
        ("SlhDsaGateA.Wire.Shake.sig_refines", "Signature::try_from (SLH-DSA-SHAKE-128s and SHA2-128s)",
         "Spec.Fips205.decodeSig", "All input lengths, including errors; all three signature regions. For SHAKE-128s, `Wire.Shake.sig_lanes_refine_fips205` proves the actual decoded FORS, WOTS+ and XMSS inputs equal the corresponding `Spec.Fips205.block` slices. The parallel `Sha2.sig_refines` and both `sig_strict` pins cover the second hash family and canonical injectivity. [Release alloc build and indexed loops](../slh-dsa/proofs/lean-gate-a/TRUSTED.md); the other ten sets are not covered by these Rust proofs."),
        ("SlhDsaGateA.Wire.Shake.key_refines", "VerifyingKey::try_from (SLH-DSA-SHAKE-128s and SHA2-128s)",
         "Spec.Fips205.decodePk", "All input lengths, including errors; both key fields. See also `Sha2.key_refines` and both `key_strict` pins for the second hash family and canonical injectivity. [Release alloc build](../slh-dsa/proofs/lean-gate-a/TRUSTED.md); not a verifier proof."),
        ("SlhDsaGateA.batch_eq_single", "Model: lane-sliced verify_batch = map verify_single (all 12 sets, orchestration model)",
         "SlhDsaGateA.verifyBatchBytes", "Orchestration model using the shared FIPS 205 wire decoders and an abstract SlhOracle, arbitrary lane width and batch length with compaction, counting-sorted WOTS+ chains, and lockstep T_k; proves elementwise equality to modeled single verify. Undecodable keys/signatures occur only in the raw-byte item model (the Rust batch API takes typed VerifyingKey and Signature values). Not yet composed with extracted Rust or binary ELF."),
        ("SlhDsaGateA.dispatch_no_ud", "Model: keccak / SHA-256 / SHA-512 runtime dispatch #UD-freedom",
         "SlhDsaGateA.insnAllowed", "Valid CpuProfile (x86_64 CPUID + OSXSAVE/XCR0, aarch64 HWCAP). Proves every instruction class of the selected keccak 0.2.4, sha2 0.11.0 SHA-256 and SHA-512 backends (plus the architecture baseline) satisfies the independent insnAllowed predicate; dispatch_no_ud_with_override covers every KECCAK_CPU_FEATURES value and os_disabled_xcr0_would_ud witnesses #UD when XCR0 state is OS-disabled. Does not model the compile-time keccak_backend cfg or sha2 compile-time target_feature builds (the ML-DSA counterpart, C34, also omits keccak BMI1/BMI2 dispatch and KECCAK_CPU_FEATURES). Model of runtime detection, not linked to compiled binary."),
        ("SlhDsaGateA.verify_agrees_spec_fips205", "Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)",
         "Spec.Fips205.verify", "Valid CpuProfile plus two assumptions: impls.Sound (every hash-backend configuration equals the all-soft oracle) and that the all-soft model verifier equals Spec.Fips205.verify. Proves only that dispatch preserves this assumed refinement and is #UD-free; no refinement of the Rust verifier to Spec.Fips205.verify is proved."),
    ],
    "ml-dsa-gate-b": [
        ("MlDsaGateB.SignCorrect.sign_correct", "Model: FIPS 204 sign_internal -> verify_internal (ML-DSA-44/65/87)",
         "Spec.Fips204.verifyInternal", "Executable FIPS 204 Spec proof across ML-DSA-44/65/87; loop termination is an explicit hypothesis (signInternal ... = some sig). Spec.Fips204 bounds the signing loop by a fuel argument and every rejection sampler by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Proved via NTT ring isomorphism, rounding identities (UseHint/MakeHint, HighBits stability), norm bounds and pk/sk/sig codec round-trips; non-vacuity witnesses pinned for all 3 sets (nonvacuous_mlDsa44/65/87). Standalone Spec proof, not linked to compiled binary."),
        ("MlDsaGateB.RefinesFips.coeff_from_half_byte", "sampling::coeff_from_half_byte (eta = 2 or 4)",
         "Spec.Fips204.coeffFromHalfByte", "Live scalar Charon/Aeneas extraction of the private Algorithm 15 helper. For every four-bit input, the flag and accepted residue agree with the Spec. A rejected coefficient is unspecified. This does not cover ExpandS, key generation or the vectorized sampler. See [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md)."),
        ("MlDsaGateB.EntryPoints.context44", "ExpandedSigningKey::sign_deterministic (context length > 255)",
         "Spec.Fips204.signDeterministic", "Extracted public method and raw dispatch, universally quantified over all unlinked callees. The Rust return is Ok(None) through the harness, independently of any encoder, message or key. Corresponding context65 and context87 pins cover the other two parameter sets. No valid-context signing or whole-key proof follows from this check."),
        ("MlDsaGateB.EntryPoints.keygen44_of_components", "Conditional: SigningKey::from_seed composition (ML-DSA-44)",
         "Spec.Fips204.keyGenInternal", "For a successful return only, assuming XofLaws and Keygen44Laws for SHAKE, samplers, NTT product, addition, rounding and public-key encoding. The proof derives canonical inputs to addition and rounding and ten-bit inputs to public-key encoding. The conclusion uses the Spec representation of the returned typed secret key and checks tr. Those obligations remain open. See [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md)."),
        ("MlDsaGateB.EntryPoints.deterministic44_of_components", "Conditional: ExpandedSigningKey::sign_deterministic composition (ML-DSA-44)",
         "Spec.Fips204.signDeterministic", "For two successful returns within the nonce budget, assuming the key relation, SHAKE, iteration and per-kernel contracts. The generated message framing and the four rejection checks are composed with the Spec; the rejection loop is linked by induction. The conclusion uses the Spec encoder on the typed signature, not the Rust byte encoder. The internal44_of_components pin covers sign_internal. No termination claim; see [Gate B dependencies](../ml-dsa/proofs/lean-gate-b/TRUSTED.md)."),
        ("MlDsaGateB.HintPack.pack44", "Hint::bit_pack (all valid ML-DSA-44 hints)",
         "Spec.Fips204.hintBitPack", "Both loops of the extracted production packer for every matrix of weight at most omega, including all position bytes, padding and row cuts. Corresponding pack65 and pack87 pins cover the other two parameter sets. No full signature encoding or signer claim. Scalar proof-harness Power2Round, Decompose, HighBits, LowBits and centered norm are separate coefficient pins, not a proof of the optimized array paths."),
    ],
    "slh-dsa-gate-b": [
        ("SlhDsaGateB.sign_correct_all12", "Model: FIPS 205 sign_internal -> verify_internal (all 12 sets)",
         "Spec.Fips205.verifyInternal", "Executable FIPS 205 Spec proof across all 12 shipped SHA2/SHAKE parameter sets; proved via WOTS+ chain composition, XMSS/FORS Merkle reconstruction, d-layer hypertree induction and codec round-trips with zero hash assumptions. Standalone Spec proof, not linked to compiled binary."),
        ("SlhDsaGateB.keygen_refines_fips", "SHAKE-128s: extracted key generation, conditional",
         "Spec.Fips205.keyGenInternal", "Three 16-byte inputs. Requires XmssRootCorrect for the bottom-up computation of the top XMSS tree. Compares field encodings, not Rust byte writers. See [the translation boundary](../slh-dsa/proofs/lean-gate-b/TRUSTED.md)."),
        ("SlhDsaGateB.sign_refines_fips", "SHAKE-128s: extracted signing with context, conditional",
         "Spec.Fips205.sign", "PRFmsg and Hmsg assume SHAKE256 sponge cursor absorption, first-block squeezing and Keccak-f[1600] correctness. SignComponents also requires FORS signing and recovery, and hypertree signing correctness. Byte views of returned fields, not a Rust serialization proof."),
        ("SlhDsaGateB.cached_sign_eq_plain", "SHAKE-128s: extracted cache dispatch, conditional",
         "slh_dsa_gate_b.sign", "Requires successful precomputation and CacheLayersValid (local evaluation, path and root conditions). The two generated loops agree under those conditions; the zero-layer case needs no component hypotheses."),
        ("SlhDsaGateB.split_digest_refines_fips", "SHAKE-128s: extracted split_digest",
         "slh_dsa.util.split_digest", "Every 30-byte digest gives the FIPS 205 message prefix and tree and leaf indices."),
        ("SlhDsaGateB.precompute_binding", "SHAKE-128s: extracted cache key binding",
         "precompute c k layers", "Whenever precomputation succeeds, both key fields are preserved. No assertion of successful allocation or correct node values."),
        ("SlhDsaGateB.cache_rejects_wrong_binding", "SHAKE-128s: extracted cache key check",
         "sign_cached c k", "Either public-key field differing suffices for rejection. No Rayon result is claimed."),
    ],
    "ml-dsa-awslc-equiv": [
        ("AwslcMldsaX86.elf_equiv_mldsa_butterfly", "ELF: butterfly output words and return register",
         "MldsaX86.program.run", "Janus replay of embedded bytes only. Matching low 32 bits of the three inputs, writable outputs disjoint from readable zero return slots. The HighBits pins compare return registers only."),
    ],
    "slh-dsa-security": [
        ("MLink.Sha2Set.signatureBytes_eq", "Model: six SHA-2 signature lengths",
         "S.spec.sigBytes", "MLink.Basic compares VCVio parameters with the local BitVec specification. No codec or Rust correspondence follows from length equality."),
    ],
    "slh-dsa-quantum": [
        ("PQ.QROM.Hidden.search_le", "Model: weighted search bound",
         "PQ.QROM.Hidden", "Finite weighted worlds of total mass at most one, a hidden marked set and two oracles agreeing outside that set. No concrete hash instantiation."),
    ],
    "slh-dsa-release-batch": [
        ("SlhRelease.verify_refines_fips205", "SHAKE-128s release: verify",
         "Spec.Fips205.verify", "Unfiltered release MIR (portable dispatch); typed keys and signatures, not wire parsing or SIMD."),
        ("SlhRelease.batch_eq_single", "SHAKE-128s release: batch_with_context",
         "SlhRelease.Batch.single", "Matching input/output slice lengths; portable dispatch; mismatched lengths provably panic."),
        ("SlhRelease.batch_refines_fips205", "SHAKE-128s release: batch_with_context",
         "SlhRelease.Batch.fips", "Matching input/output slice lengths; portable dispatch."),
    ],
    "slh-dsa-release-keygen": [
        ("SlhKeygenRelease.keygen_refines_fips205", "SHAKE-128s release: keygen",
         "Spec.Fips205.keyGenInternal", "Unfiltered release MIR (portable dispatch); typed 16-byte seeds."),
        ("SlhKeygenRelease.t_many_refines", "SHAKE-128s release: t_many",
         "SlhKeygenRelease.Wots.Compression", "Unfiltered release MIR (portable dispatch); 8-leaf WOTS+ compression."),
    ],
    "ml-dsa-release-verify": [
        ("MlRelease.verify_of_samples", "ML-DSA-44 release: verify44 (scalar)",
         "verify mlDsa44", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease.verify_accepts", "ML-DSA-44 release: verify44 accepts",
         "verify mlDsa44", "Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-verify65": [
        ("MlRelease65.verify65_of_samples", "ML-DSA-65 release: verify65 (scalar)",
         "verify mlDsa65", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease65.verify65_accepts", "ML-DSA-65 release: verify65 accepts",
         "verify mlDsa65", "Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-verify87": [
        ("MlRelease87.verify87_of_samples", "ML-DSA-87 release: verify87 (scalar)",
         "verify mlDsa87", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease87.verify87_accepts", "ML-DSA-87 release: verify87 accepts",
         "verify mlDsa87", "Unfiltered release MIR (scalar backend); completeness on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-keygen": [
        ("MlRelease.keygen_of_samples", "ML-DSA-44 release: keygen44 (scalar)",
         "keyGenInternal mlDsa44", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease.keygen_refines_fips204", "ML-DSA-44 release: keygen44 refines FIPS 204",
         "keyGenInternal mlDsa44", "Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-keygen65": [
        ("MlRelease65.keygen65_of_samples", "ML-DSA-65 release: keygen65 (scalar)",
         "keyGenInternal mlDsa65", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease65.keygen65_refines_fips204", "ML-DSA-65 release: keygen65 refines FIPS 204",
         "keyGenInternal mlDsa65", "Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-keygen87": [
        ("MlRelease87.keygen87_of_samples", "ML-DSA-87 release: keygen87 (scalar)",
         "keyGenInternal mlDsa87", "Unfiltered release MIR (scalar backend); requires SamplesComplete termination witness for rejection sampling."),
        ("MlRelease87.keygen87_refines_fips204", "ML-DSA-87 release: keygen87 refines FIPS 204",
         "keyGenInternal mlDsa87", "Unfiltered release MIR (scalar backend); full keyGenInternal refinement on all FIPS 204 valid inputs."),
    ],
    "ml-dsa-release-sign": [
        ("MlRelease.Signing.sign_of_samples", "ML-DSA-44 release: sign44 internal (scalar)",
         "signInternal mlDsa44", "Unfiltered release MIR (scalar backend); fuel ≤ 16384, KeyMatches, ValidKey, SamplesComplete."),
        ("MlRelease.Signing.sign_refines_fips204", "ML-DSA-44 release: sign44 refines FIPS 204",
         "sign mlDsa44", "Unfiltered release MIR (scalar backend); framed message, fuel ≤ 16384, KeyMatches, ValidKey, SamplesComplete."),
    ],
    "ml-dsa-release-sign65": [
        ("MlRelease65.Signing.sign_of_samples", "ML-DSA-65 release: sign65 internal (scalar)",
         "signInternal mlDsa65", "Unfiltered release MIR (scalar backend); fuel ≤ 13107, KeyMatches, ValidKey, SamplesComplete."),
        ("MlRelease65.Signing.sign_refines_fips204", "ML-DSA-65 release: sign65 refines FIPS 204",
         "sign mlDsa65", "Unfiltered release MIR (scalar backend); framed message, fuel ≤ 13107, KeyMatches, ValidKey, SamplesComplete."),
    ],
    "ml-dsa-release-sign87": [
        ("MlRelease87.Signing.sign_of_samples", "ML-DSA-87 release: sign87 internal (scalar)",
         "signInternal mlDsa87", "Unfiltered release MIR (scalar backend); fuel ≤ 9362, KeyMatches, ValidKey, SamplesComplete."),
        ("MlRelease87.Signing.sign_refines_fips204", "ML-DSA-87 release: sign87 refines FIPS 204",
         "sign mlDsa87", "Unfiltered release MIR (scalar backend); framed message, fuel ≤ 9362, KeyMatches, ValidKey, SamplesComplete."),
    ],
    "ml-dsa-release-batch": [
        ("MlRelease.batch_refines_fips204", "ML-DSA-44 release: batch verify refines FIPS 204 (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_eq_single", "ML-DSA-44 release: batch verify = map single (scalar)",
         "Batch.single", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_accepts", "ML-DSA-44 release: batch verify accepts valid batches (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and all items valid."),
    ],
    "ml-dsa-release-batch65": [
        ("MlRelease.batch_refines_fips204", "ML-DSA-65 release: batch65 verify refines FIPS 204 (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_eq_single", "ML-DSA-65 release: batch65 verify = map single (scalar)",
         "Batch.single", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_accepts", "ML-DSA-65 release: batch65 verify accepts valid batches (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and all items valid."),
    ],
    "ml-dsa-release-batch87": [
        ("MlRelease.batch_refines_fips204", "ML-DSA-87 release: batch87 verify refines FIPS 204 (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_eq_single", "ML-DSA-87 release: batch87 verify = map single (scalar)",
         "Batch.single", "Unfiltered release MIR (scalar backend); matching output slice length and Batch.Complete."),
        ("MlRelease.batch_accepts", "ML-DSA-87 release: batch87 verify accepts valid batches (scalar)",
         "Batch.fips", "Unfiltered release MIR (scalar backend); matching output slice length and all items valid."),
    ],
    "slh-dsa-release-parallel-sign": [
        ("SlhSignRelease.sign_refines_fips205", "SHAKE-128s release: sign",
         "Spec.Fips205.sign", "Unfiltered release MIR (portable dispatch); typed key and message/context slices."),
        ("SlhParallel.parallel_sign_refines_fips205", "SHAKE-128s release: parallel_sign",
         "Spec.Fips205.sign", "Unfiltered release MIR (portable dispatch); Rayon job execution modeled sequentially."),
        ("SlhParallel.parallel_sign_eq_sign", "SHAKE-128s release: parallel_sign = sign",
         "slh_dsa_gate_b.sign", "Unfiltered release MIR (portable dispatch); bit-for-bit equality to scalar sign."),
    ],
}

# Conservative attribution by statement subject, not by suite directory.
# Count direct decoder and row functions, selected single-function harness exports,
# and symbol-specific ELF results (including trace and non-vacuity statements).
def subject(suite, name, statement):
    if suite == "ml-dsa-release-avx2-kernels" and name in {
        "MlReleaseAvx2.interleave_64_refines", "MlReleaseAvx2.swap_halves_refines",
        "MlReleaseAvx2.row_scaling_refines",
    }:
        return SHIPPING
    if suite == "ml-dsa-release-avx2-dispatch" and name in {
        "Avx2Dispatch.ml_features", "Avx2Dispatch.forward_selects",
        "Avx2Dispatch.p1600_avx2_lanes_refines", "Avx2Dispatch.p1600_avx2_lanes_agrees",
    }:
        return SHIPPING
    if suite == "ml-dsa-gate-a" and "ml_dsa_gate_a.ml_dsa." in statement:
        return SHIPPING
    if suite == "slh-dsa-gate-a" and "slh_dsa_gate_a.slh_dsa." in statement:
        return SHIPPING
    if suite == "slh-dsa-release-batch" and "slh_dsa_gate_a." in statement:
        return SHIPPING
    if suite == "slh-dsa-release-keygen" and ("slh_dsa_gate_b." in statement or "t_many" in name):
        return SHIPPING
    if suite == "slh-dsa-release-parallel-sign" and "slh_dsa_gate_b." in statement:
        return SHIPPING
    if suite.startswith("ml-dsa-release-") and not suite.startswith("ml-dsa-release-avx2-"):
        return SHIPPING
    if suite == "ml-dsa-extracted-snapshot":
        return SNAPSHOT
    if suite == "slh-dsa-extracted" and not name.startswith("SlhDsaExtracted.StackEquiv."):
        return SNAPSHOT
    # Corollaries about an open signer can mention the same packer. Count only
    # the closed, directly extracted kernel statements here.
    if suite == "ml-dsa-gate-b" and name.startswith(("MlDsaGateB.RefinesFips.", "MlDsaGateB.HintPack.")) and re.search(
        r"ml_dsa_extract_gate_b\.ml_dsa\.(sampling\.coeff_from_half_byte|hint\.Hint(?:_[12])?MlDsa(?:44|65|87)\.bit_pack)\b",
        statement,
    ):
        return SHIPPING
    if suite == "slh-dsa-gate-b" and any(token in statement for token in (
            "slh_dsa.", "slh_dsa_gate_b.", "keccak.backends.", "keygen c sk prf pk",
            "sign_cached c k", "precompute c k", "prf_msg c prf", "h_msg c rand",
            "HypertreeAgreement c k", "new_from_pk_seed pk_seed")):
        return SNAPSHOT
    if suite == "ml-dsa-avx512":
        if re.search(r"\.kernel\.avx512\.(fused_verify_row|use_hint_16|dot_minus_montgomery16_col)\b", statement):
            return SHIPPING
        if re.search(r"ml_dsa_extract_avx512\.ml_dsa_avx512_(canonical_centered|canonical|reduce|"
                     r"pack_montgomery_halves|montgomery_reduce|mul_splat|butterfly_splat|"
                     r"inv_butterfly_splat|transpose_8x8|fwd_short_pair|inv_short_pair)\b", statement
                     ) and "ml_dsa_parallel_" not in statement:
            return SHIPPING
    short = name.rsplit(".", 1)[-1]
    if suite == "ml-dsa-avx512-x86" and re.fullmatch(
        r"mldsa_(shoup_butterfly|inv_butterfly|reduce|canonical_centered|transpose_8x8|ntt|ntt_unreduced)"
        r"_avx512_(correct|ct_trace|ct_noninterference|ct)", short
    ):
        return SHIPPING
    if suite == "ml-dsa-ntt-x86" and re.fullmatch(
        r"(mldsa_)?(mod_plus_minus|power2round|elem_infinity_norm|elem_decompose_44|elem_decompose_65_87)"
        r"_(correct|nonvacuous|ct_trace)", short
    ):
        return SHIPPING
    if suite == "slh-dsa-rustcrypto" and short in {
        "sk_ct_eq_correct", "sk_ct_eq_trace", "ct_trace_eq", "sk_ct_eq_nonvacuous", "ct_trace_eq_nonvacuous"
    }:
        return SHIPPING
    return MODEL


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def table(headers, rows):
    return "\n".join("| " + " | ".join(map(str, row)) + " |"
                     for row in [headers, ["---"] * len(headers), *rows])


def render():
    manifest_file = HERE / "suites.json"
    manifest = read(manifest_file)
    suites = manifest["suites"]
    if len(suites) != len(CLAIMS) or {s["id"] for s in suites} != set(CLAIMS):
        raise ValueError("suite list changed: review the claim map")
    tcb = (HERE / "TCB.md").read_text(encoding="utf-8")
    summaries, headlines, assumptions, checks = [], [], [], []
    total = Counter()
    for suite in suites:
        sid = suite["id"]
        path = suite["statements"]
        pins = read(ROOT / path)
        types, hashes = pins["theorems"], pins["cone_hashes"]
        if types.keys() != hashes.keys() or not all(re.fullmatch("[0-9a-f]{64}", h) for h in hashes.values()):
            raise ValueError(f"{sid}: invalid or incomplete cone pins")
        labels = {k: subject(sid, k, v) for k, v in types.items()}
        counts = Counter(labels.values())
        total.update(counts)
        link = f"[{sid}](../{path})"
        summaries.append([link, len(types), counts[SHIPPING], counts[SNAPSHOT], counts[MODEL]])
        check = " ".join(suite.get("extract_check", [])) or "—"
        if sid in {"ml-dsa-awslc-equiv", "slh-dsa-awslc-equiv", "slh-dsa-rustcrypto"}:
            check = "Embedded ELF replay only; no source rebuild"
        checks.append([link, ", ".join(suite["needs"]) or "—", check, sha256((ROOT / path).read_bytes()).hexdigest()[:16]])
        for name, symbol, target, conditions in CLAIMS[sid]:
            if target not in types[name]:
                raise ValueError(f"{name}: review changed target {target}")
            key = f"C{len(headlines) + 1:02d}"
            headlines.append([f"[{key}](TRUST.md#{key.lower()})", labels[name], f"`{symbol}`",
                              f"`{target}`", f"`{name}`", link, STATUS])
            assumptions.append(f"### {key}\n\n`{name}` ({link}) — {conditions}")
    count = sum(total.values())
    summaries.append(["**Total**", count, total[SHIPPING], total[SNAPSHOT], total[MODEL]])
    note = "Generated from the current proof manifest by `python3 -I -B proofs/claims.py`. Edit the inputs, not this file."
    headlines_md = [
        "# Proof headlines", note,
        f"**{count} pinned theorems across {len(suites)} suites.** Counts are entries in "
        "the statement files listed in [suites.json](suites.json), not independent guarantees, functions or fresh build results.",
        table(["Suite → statements", "Pins", SHIPPING, SNAPSHOT, MODEL], summaries),
        "Shipping-linked means a selected decoder or kernel, its thin harness export, or its specific ELF fixture "
        "(including trace and witness pins), not an application binary. See `subject` in [claims.py](claims.py) "
        "and the two [ML](../ml-dsa/proofs/SOUNDNESS.md) and [SLH](../slh-dsa/proofs/SOUNDNESS.md) ledgers. "
        "Snapshot includes historical ML, the scalar SLH verifier translation, and the portable SHAKE-128s signing translation with explicit component parameters. "
        "Modeled / support includes bridge lemmas, harness-only transforms, standalone fixtures, games, "
        "shared Spec KATs, Gate A verifier and dispatch models, mathematical wire lemmas, "
        "Gate B specification proofs and open ML signing compositions, and the SLH StackEquiv model.",
        "## Claim map",
        "Follow each ID for open assumptions. Targets use the actual Lean names, not invented `Spec.*` aliases. "
        "The row uses `mathInvNtt256` and `fipsUseHint`; `fipsUseHint_eq_spec` connects it to "
        "[Spec.RoundingCoeff](../ml-dsa/proofs/lean/Spec/RoundingCoeff.lean). "
        "Local ELF specifications and game bounds are not FIPS bridges.",
        table(["Open assumptions", "Scope", "Rust symbol or subject", "Spec / target", "Pinned theorem", "Suite", "con-ron in CI"], headlines),
    ]
    ledger = []
    for line in tcb.splitlines():
        if line.startswith("| ") and line.split("|")[1].strip() in {
                "Lean + Lake", "Rust → LLBC", "LLBC → Lean", "Build selection", "ML AVX-512 extraction", "ML postprocessing",
                "SLH postprocessing", "ML external types", "SLH external types", "Janus base J",
                "ML fork", "SLH fork"}:
            fields = [x.strip() for x in line.split("|")[1:-1]]
            ledger.append([fields[0], fields[1], fields[3], fields[4]])
    if len(ledger) != 12:
        raise ValueError("TCB ledger structure changed: review trust summary")
    trust_md = [
        "# Trust boundaries", note,
        f"[Claim map](HEADLINES.md) · con-ron in CI: **{STATUS}** for every claim. "
        "This column does not track local second-kernel replays. "
        "These are summaries; the linked statements give the full quantifiers, preconditions and conclusions.",
        "## Common dependencies",
        "Allowed axioms from [suites.json](suites.json): " + ", ".join(f"`{a}`" for a in manifest["allowed_axioms"]) +
        ". The generator checks inventory consistency, not proof terms, extraction fidelity or machine behavior.",
        "The historical audit in [TCB.md](TCB.md) covers source R, not the freeze manifest. "
        f"R = {tcb.split('Source: signatures ')[1].split()[0]} "
        f"(current TCB.md SHA-256 `{sha256(tcb.encode()).hexdigest()}`). "
        "See its [ten patch hunks](TCB.md#patch-0035-ten-hunks-nine-files), [opacity inventory](TCB.md#opacity-inventory), "
        "[Janus patch](TCB.md#janus-and-vcvio) and [external models](TCB.md#external-model-inventory).",
        table(["Dependency", "Audited pin", "Trusted behavior", "If wrong"], ledger),
        "## Replay inputs",
        f"[suites.json](suites.json) SHA-256: `{sha256(manifest_file.read_bytes()).hexdigest()}`.",
        "The Gate A and B checks use Aeneas `2e3d4488280bb8a95411db81019a7854a784861f` with "
        "[numbered ML patches](../ml-dsa/proofs/aeneas-patches) or "
        "[SLH patches 0001–0034](../slh-dsa/proofs/aeneas-patches). "
        "Both signing harnesses select software Keccak; ML also selects scalar NTT. The [ML](../ml-dsa/proofs/lean-gate-b/TRUSTED.md) and "
        "[SLH](../slh-dsa/proofs/lean-gate-b/TRUSTED.md) signing checks regenerate selected callers, not "
        "all callees. The open component assumptions do not establish end-to-end Rust signing correctness. "
        "See the [Gate A/B theorem audit and release probes](REFINEMENT_AUDIT.md) for the separate run without ML patch 0035.",
        "A dash means no manifest extraction step, not a proof of source correspondence. "
        "The SLH and ML verification snapshot suites replay committed Lean without a manifest regeneration step. The ML suite "
        "needs 0/10 patch 0035 hunks for that replay because it invokes no translator. "
        "This is not a regeneration result or a statement about the manifest at R.",
        "For C24–C26, `proofs/gate.py --all` replays proofs over embedded SLH ELF bytes. It does not rebuild either fixture. "
        "For C25–C26 only, run [slhdsa-rustcrypto/check.py](../slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py) "
        "separately to rebuild the current RustCrypto source and compare the bytes.",
        table(["Suite", "Prerequisites", "Extraction check", "Statement file SHA-256 prefix"], checks),
        "## Open assumptions by claim", *assumptions,
    ]
    files = {"HEADLINES.md": "\n\n".join(headlines_md) + "\n", "TRUST.md": "\n\n".join(trust_md) + "\n"}
    census = ", ".join(f"{total[k]} {k.lower()}" for k in (SHIPPING, SNAPSHOT, MODEL))
    return files, f"{count} pins across {len(suites)} suites: {census}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on missing or stale output")
    args = parser.parse_args()
    stale = False
    files, census = render()
    for filename, content in files.items():
        path = HERE / filename
        if args.check:
            if not path.is_file() or path.read_bytes() != content.encode():
                print(f"missing or stale: {filename}", file=sys.stderr)
                stale = True
        else:
            path.write_bytes(content.encode())
    if not stale:
        print("Claim tables " + ("match inputs" if args.check else "generated"))
        print(census)
    return int(stale)


if __name__ == "__main__":
    sys.exit(main())
