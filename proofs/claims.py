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
        checks.append([link, ", ".join(suite["needs"]), check, sha256((ROOT / path).read_bytes()).hexdigest()[:16]])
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
        "Modeled / support includes bridge lemmas, harness-only transforms, standalone fixtures, games and "
        "the SLH StackEquiv model.",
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
