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
WIRE = ("Scalar cfg(aeneas), soft Keccak, Charon/Aeneas, cursor and ADRS models, "
        "approved primitives and wire codec. Not production lane slicing.")
CLAIMS = {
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
        ("MlDsaGateA.DecodeStrict.decode_sig_strict", "Model: Signature::decode canonical injectivity (ML-DSA-44/65/87)",
         "MlDsaGateA.DecodeStrict.decodeSig", "Modeled byte decoder over valid ParamSet; proves canonical injectivity only: two byte strings that decode to the same Signature are equal. Round-trip bijectivity is pinned for the z component (tryEncodeZ_decodeZ, decodeZ_tryEncodeZ) and the public key (C32), not for the full signature. Not yet composed with extracted Rust or binary ELF."),
        ("MlDsaGateA.DecodeStrict.decode_pk_strict", "Model: VerifyingKey::decode strict bijectivity (ML-DSA-44/65/87)",
         "MlDsaGateA.DecodeStrict.decodePk", "Modeled byte decoder; proves exact-length acceptance, round-trip bijectivity and canonical injectivity. decodePk_accepts_eq_spec_fips204 proves only that Gate A decodePk and Spec.Fips204.decodePk accept the same byte strings and return the same rho; t1 agreement is not proved. decodeHint_eq_spec_hintBitUnpack proves the Gate A hint decoder has the same acceptance and decoded hint as Spec.Fips204.hintBitUnpack (k > 0). Gate A decodeSig also rejects ‖z‖∞ ≥ γ1 − β at decode time, while Spec.Fips204 performs that check in verify (checkZBound), so the two signature decoders intentionally differ in acceptance. Not yet composed with extracted Rust or binary ELF."),
        ("MlDsaGateA.BatchEqSingle.BatchPrimitives.batch_eq_single", "Model: verify_encoded_batch = map verify_encoded_single (orchestration model)",
         "MlDsaGateA.BatchEqSingle.BatchPrimitives.verifyEncodedBatch", "Orchestration model over abstract BatchPrimitives, arbitrary lane width W > 0, rho-dedup and chunking; proves elementwise equality to modeled single verify. ParShake256 (modeled by parSponge over an abstract absorb/squeeze), sample_in_ball_batch and the AVX-512 fused reduce_row are abstracted as equal to their scalar counterparts; none is proved against Rust or ELF. Undecodable public keys occur only in the raw-byte item model (the Rust API takes fixed-size EncodedVerifyingKey<P>). Not yet composed with extracted Rust or binary ELF."),
        ("MlDsaGateA.DispatchAgrees.dispatch_no_ud", "Model: x86_64 CpuProfile runtime dispatch #UD-freedom",
         "MlDsaGateA.DispatchAgrees.dispatchNoUD", "Valid x86_64 CpuProfile (CPUID + OSXSAVE/XCR0 invariants); proves dispatched ml-dsa backend instructions are permitted. Omits the keccak crate's own runtime dispatch (AVX2 backend needs avx2 + bmi1 + bmi2; AVX-512 backend needs avx2 + avx512f + avx512vl) used for ML-DSA hashing, and the compile-time keccak_backend cfg and runtime KECCAK_CPU_FEATURES overrides. Model of runtime detection, not linked to compiled binary."),
        ("MlDsaGateA.SpecLink.verify_agrees_spec_fips204", "Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)",
         "Spec.Fips204.verify", "Valid CpuProfiles p1, p2 and the hypothesis suite.Refines (Spec.Fips204.verify sp), which assumes every backend already equals Spec.Fips204.verify. Proves only that dispatch preserves this assumed refinement (backend consensus) and is #UD-free; no refinement of any Rust backend to Spec.Fips204.verify is proved."),
    ],
    "slh-dsa-gate-a": [
        ("SlhDsaGateA.decode_sig_strict", "Model: Signature::try_from strict bijectivity (all 12 FIPS 205 sets)",
         "SlhDsaGateA.decodeSig", "Modeled byte decoder over all 12 ParamIds; proves exact-length acceptance, round-trip bijectivity, and canonical injectivity (linked to Spec.Fips205.decodeSig by decodeSig_eq_spec_fips205). Not yet composed with extracted Rust or binary ELF."),
        ("SlhDsaGateA.decode_pk_strict", "Model: VerifyingKey::try_from strict bijectivity (all 12 FIPS 205 sets)",
         "SlhDsaGateA.decodePk", "Modeled byte decoder over all 12 ParamIds; proves exact-length acceptance and canonical injectivity (linked to Spec.Fips205.decodePk by decodePk_eq_spec_fips205). Not yet composed with extracted Rust or binary ELF."),
        ("SlhDsaGateA.batch_eq_single", "Model: lane-sliced verify_batch = map verify_single (all 12 sets, orchestration model)",
         "SlhDsaGateA.verifyBatchBytes", "Orchestration model over an abstract SlhOracle, arbitrary lane width and batch length with compaction, counting-sorted WOTS+ chains, and lockstep T_k; proves elementwise equality to modeled single verify. Undecodable keys/signatures occur only in the raw-byte item model (the Rust batch API takes typed VerifyingKey and Signature values). Not yet composed with extracted Rust or binary ELF."),
        ("SlhDsaGateA.dispatch_no_ud", "Model: keccak / SHA-256 / SHA-512 runtime dispatch #UD-freedom",
         "SlhDsaGateA.insnAllowed", "Valid CpuProfile (x86_64 CPUID + OSXSAVE/XCR0, aarch64 HWCAP). Proves every instruction class of the selected keccak 0.2.4, sha2 0.11.0 SHA-256 and SHA-512 backends (plus the architecture baseline) satisfies the independent insnAllowed predicate; dispatch_no_ud_with_override covers every KECCAK_CPU_FEATURES value and os_disabled_xcr0_would_ud witnesses #UD when XCR0 state is OS-disabled. Does not model the compile-time keccak_backend cfg or sha2 compile-time target_feature builds (the ML-DSA counterpart, C34, also omits keccak BMI1/BMI2 dispatch and KECCAK_CPU_FEATURES). Model of runtime detection, not linked to compiled binary."),
        ("SlhDsaGateA.verify_agrees_spec_fips205", "Model: dispatch preserves an assumed Spec refinement (no Rust refinement proved)",
         "Spec.Fips205.verify", "Valid CpuProfile plus two assumptions: impls.Sound (every hash-backend configuration equals the all-soft oracle) and that the all-soft model verifier equals Spec.Fips205.verify. Proves only that dispatch preserves this assumed refinement and is #UD-free; no refinement of the Rust verifier to Spec.Fips205.verify is proved."),
    ],
    "ml-dsa-gate-b": [
        ("MlDsaGateB.SignCorrect.sign_correct", "Model: FIPS 204 sign_internal -> verify_internal (ML-DSA-44/65/87)",
         "Spec.Fips204.verifyInternal", "Executable FIPS 204 Spec proof across ML-DSA-44/65/87; loop termination is an explicit hypothesis (signInternal ... = some sig). Spec.Fips204 bounds the signing loop by a fuel argument (instantiated in C43 as rustAttempts = 16384/13107/9362 for ML-DSA-44/65/87) and every rejection sampler by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Proved via NTT ring isomorphism, rounding identities (UseHint/MakeHint, HighBits stability), norm bounds and pk/sk/sig codec round-trips; non-vacuity witnesses pinned for all 3 sets (nonvacuous_mlDsa44/65/87). Standalone Spec proof, not linked to compiled binary."),
        ("MlDsaGateB.RefinesFips.keygen_refines_fips", "Model: SigningKey::from_seed = Spec.Fips204.keyGenInternal",
         "Spec.Fips204.keyGenInternal", "Functional model of ml-dsa/src/signing.rs and lib.rs keygen for ML-DSA-44/65/87; abstracts Keccak/SHAKE co-scheduling, NTT/Montgomery backends, samplers and byte encoders as equal to Spec.Fips204. The Spec rejection samplers (RejNTTPoly, RejBoundedPoly) are bounded by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 algorithms and the Rust sampler fallback loops are unbounded. Not yet composed with extracted Rust or ELF."),
        ("MlDsaGateB.RefinesFips.sign_refines_fips", "Model: sign_deterministic = Spec.Fips204.signDeterministic (seed-derived keys)",
         "Spec.Fips204.signDeterministic", "Functional model of ml-dsa/src/signing.rs try_raw_sign_mu (exact early-abort check order, branch-free u32 lane ops, signing_nonces without u16 wrap) on seed-derived keys (||s2|| <= eta from ExpandS; imported from_expanded keys are out of scope). Abstracts Keccak/SHAKE, NTT/Montgomery, magic-constant high_bits, samplers and encoders as equal to Spec.Fips204. Two fuel bounds: signDeterministic runs with fuel rustAttempts = 16384/13107/9362 (ML-DSA-44/65/87), the length of the Rust signing_nonces kappa schedule, with exhaustion modeled as none (the Rust Err path); the Spec rejection samplers (RejNTTPoly, RejBoundedPoly, SampleInBall) are bounded by defaultSampleFuel = 65536 iterations, whereas the FIPS 204 Algorithm 7 loop and the Rust sampler fallback loops are unbounded. Not yet composed with extracted Rust or ELF."),
    ],
    "slh-dsa-gate-b": [
        ("SlhDsaGateB.sign_correct_all12", "Model: FIPS 205 sign_internal -> verify_internal (all 12 sets)",
         "Spec.Fips205.verifyInternal", "Executable FIPS 205 Spec proof across all 12 shipped SHA2/SHAKE parameter sets; proved via WOTS+ chain composition, XMSS/FORS Merkle reconstruction, d-layer hypertree induction and codec round-trips with zero hash assumptions. Standalone Spec proof, not linked to compiled binary."),
        ("SlhDsaGateB.keygen_refines_fips", "Model: SigningKey::from_seed = Spec.Fips205.keyGenInternal (all 12 sets)",
         "Spec.Fips205.keyGenInternal", "Functional model of slh-dsa/src/signing_key.rs keygen across all 12 parameter sets; abstracts per-backend tweakable hash primitives and u16/u32/u64 address packing as equal to Spec.Fips205. Not yet composed with extracted Rust or ELF."),
        ("SlhDsaGateB.sign_refines_fips", "Model: try_sign_with_context = Spec.Fips205.sign (all 12 sets)",
         "Spec.Fips205.sign", "Functional model of slh-dsa/src/signing_key.rs, wots.rs, xmss.rs, fors.rs and hypertree.rs (including subtree batching and 3-level auth fast path) across all 12 sets; abstracts backend tweakable hash primitives, base_2b/checksum and integer widths as equal to Spec.Fips205. Not yet composed with extracted Rust or ELF."),
        ("SlhDsaGateB.cached_sign_eq_plain", "Model: try_sign_with_cache_and_context = plain sign (honest cache)",
         "SlhDsaGateB.Rust.trySignWithContext", "Functional model of slh-dsa/src/cache.rs precompute_hypertree and lookup_auth_and_root; proves byte-exact equivalence to plain signing for every layer count layers <= D (the range allowed by assert!(layers <= P::D) in cache.rs precompute; the model omits the assert and the theorem holds for every layers value) when the cache is honestly precomputed from the same key. Same hash-primitive abstraction as sign_refines_fips."),
        ("SlhDsaGateB.parallel_sign_eq_plain", "Model: try_sign_parallel_with_context = plain sign (all 12 sets)",
         "SlhDsaGateB.Rust.trySignWithContext", "Functional model of slh-dsa/src/parallel_sign.rs (job construction, WOTS+ chain table, ordered reassembly); proves byte-exact equivalence to sequential signing assuming Rayon par_iter().map().collect() preserves order and same hash-primitive abstraction."),
        ("SlhDsaGateB.cache_ok_verifies", "Model: arbitrary well-formed cache never yields invalid signature",
         "Spec.Fips205.verify", "For ANY HypertreeCache satisfying LookupWF (N-byte nodes, enforced by Rust types), any Ok signature returned by try_sign_with_cache_and_context verifies under Spec.Fips205.verify; an accepted top-layer path climbs from the real WOTS+ leaf to PK.root (cache_top_binding). See C50 for the exact check below the top layer."),
        ("SlhDsaGateB.cache_alt_lower_layer_accepted", "Model: layers >= 2 cache with a modified self-consistent lower layer passes the cached-signing check (all 12 sets)",
         "SlhDsaGateB.Rust.trySignWithCacheAndContext", "Concrete instance across all 12 sets: below the top layer, ht_sign_with_cache (slh-dsa/src/hypertree.rs) checks computed == cached_root, binding each lower cached layer to its own stored root rather than to pk_root. An arbitrary LookupWF cache bound to (pk_seed, pk_root) with one modified layer-(D-2) auth node and a matching stored root satisfies the check: try_sign_with_cache_and_context returns Ok, the signature verifies under Spec.Fips205.verify, and its bytes differ from plain signing (via the modified auth node). Scope: in slh-dsa/src/cache.rs, HypertreeCache.layer_trees is private and only constructed by precompute; top-layer uniqueness (cache_top_binding) requires collision / second-preimage resistance of H, which is not formalized here."),
    ],
}

# Conservative attribution by statement subject, not by suite directory.
# Count only direct row functions and selected single-function harness exports,
# and symbol-specific ELF results (including trace and non-vacuity statements).
def subject(suite, name, statement):
    if suite == "ml-dsa-extracted-snapshot":
        return SNAPSHOT
    if suite == "slh-dsa-extracted" and not name.startswith("SlhDsaExtracted.StackEquiv."):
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
        if sid in {"slh-dsa-awslc-equiv", "slh-dsa-rustcrypto"}:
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
    note = "Generated for this freeze branch (`pq/freeze-phase-a-b`) by `python3 -I -B proofs/claims.py`. Edit the inputs, not this file."
    headlines_md = [
        "# Proof headlines", note,
        f"**{count} pinned theorems across {len(suites)} suites.** Counts are entries in "
        "the statement files listed in [suites.json](suites.json), not independent guarantees, functions or fresh build results.",
        table(["Suite → statements", "Pins", SHIPPING, SNAPSHOT, MODEL], summaries),
        "Shipping-linked means a selected kernel, its thin harness export, or its specific ELF fixture "
        "(including trace and witness pins), not an application binary. See `subject` in [claims.py](claims.py) "
        "and the two [ML](../ml-dsa/proofs/SOUNDNESS.md) and [SLH](../slh-dsa/proofs/SOUNDNESS.md) ledgers. "
        "Snapshot includes historical ML and the scalar SLH translation, never production verification. "
        "Modeled / support includes bridge lemmas, harness-only transforms, standalone fixtures, games, "
        "shared Spec KATs, Gate A verifier/decoder/dispatch models, Gate B signing correctness, keygen/sign "
        "refinement, cache and parallel signing models, and the SLH StackEquiv model.",
        "## Claim map",
        "Follow each ID for open assumptions. Targets use the actual Lean names, not invented `Spec.*` aliases. "
        "The row uses `mathInvNtt256` and `fipsUseHint`; `fipsUseHint_eq_spec` connects it to "
        "[Spec.RoundingCoeff](../ml-dsa/proofs/lean/Spec/RoundingCoeff.lean). "
        "Local ELF specifications and game bounds are not FIPS bridges.",
        table(["Open assumptions", "Scope", "Rust symbol or subject", "Spec / target", "Pinned theorem", "Suite", "con-ron"], headlines),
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
        f"[Claim map](HEADLINES.md) · con-ron: **{STATUS}** for every claim. "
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
        "A dash means no manifest extraction step, not a proof of source correspondence. "
        "The SLH scalar check regenerates a selected configuration. On this freeze branch, `ml-dsa-extracted-snapshot` "
        "only replays committed Lean: 0/10 patch 0035 hunks are needed for that replay because it invokes no translator. "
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
