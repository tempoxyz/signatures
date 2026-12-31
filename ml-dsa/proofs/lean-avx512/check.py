#!/usr/bin/env python3
"""Fail-closed verifier for Aeneas-extracted AVX-512F ML-DSA NTT kernel proofs."""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
VERIFY_STATEMENTS = ROOT.parent / "scripts" / "verify_statements.py"
STATEMENTS_SPEC = ROOT / "statements.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*axiom\b",
    r"\bnative_decide\b",
    r"\bbv_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bLean\.trustCompiler\b",
    r"\bunsafe\b",
]
THEOREMS = [
    "MlDsaAvx512.montgomery_new_loop_8380417",
    "MlDsaAvx512.avx512_Q_spec",
    "MlDsaAvx512.canonical_centered_lane_spec",
    "MlDsaAvx512.canonical_lane_spec",
    "MlDsaAvx512.reduce_lane_spec",
    "MlDsaAvx512.pack_montgomery_halves_lane_spec",
    "MlDsaAvx512.montgomery_reduce_lane_spec",
    "MlDsaAvx512.mul_splat_lane_spec",
    "MlDsaAvx512.butterfly_splat_lane_spec",
    "MlDsaAvx512.inv_butterfly_splat_lane_spec",
    "MlDsaAvx512.transpose_8x8_regs_equiv_serial",
    "MlDsaAvx512.shake128_init_8_lanes_spec",
    "MlDsaAvx512.shake128_init_1_serial_spec",
    "MlDsaAvx512.parallel_expand_a_8_equiv_serial",
    "MlDsaAvx512.fwd_short_pair_equiv_scalar",
    "MlDsaAvx512.inv_short_pair_equiv_scalar",
    "MlDsaAvx512.avx512_ntt_256_equiv_scalar",
    "MlDsaAvx512.avx512_ntt_inverse_256_equiv_scalar",
    "MlDsaAvx512.keccakF1600_fips202_kat",
    "MlDsaAvx512.keccakF1600_8x_lane_spec",
    "MlDsaAvx512.parallel_expand_a_8_keccak_equiv_serial",
    "MlDsaAvx512.parallel_expand_a_8_keccak8x_equiv_serial",
    "MlDsaAvx512.mlDsa_twiddle_inv",
    "MlDsaAvx512.shoupMulLane_bounds_and_mod",
    "MlDsaAvx512.reduceLane_bounds_and_mod",
    "MlDsaAvx512.canonicalCenteredLane_bounds_and_mod",
    "MlDsaAvx512.canonicalLane_bounds_and_mod",
    "MlDsaAvx512.avx512_butterfly_splat_algebraic_spec",
    "MlDsaAvx512.avx512_inv_butterfly_splat_algebraic_spec",
    "MlDsaAvx512.avx512_reduce_algebraic_spec",
    "MlDsaAvx512.avx512_canonical_centered_algebraic_spec",
    "MlDsaAvx512.avx512_canonical_algebraic_spec",
    "MlDsaAvx512.mathInvNtt256_mathFwdNtt256",
    "MlDsaAvx512.mathFwdNtt256_mathInvNtt256",
    "MlDsaAvx512.scalarFwdNtt256_concrete_bounds_and_mod",
    "MlDsaAvx512.scalarInvNtt256_concrete_bounds_and_mod",
    "MlDsaAvx512.avx512_ntt_256_concrete_spec",
    "MlDsaAvx512.avx512_ntt_inverse_256_concrete_spec",
    "MlDsaAvx512.avx512_ntt_roundtrip_concrete",
    "MlDsaAvx512.avx512_ntt_roundtrip_canonical_eq",
    "MlDsaAvx512.avx512_inv_fwd_ntt_roundtrip_concrete",
    "MlDsaAvx512.scalarFwdNtt256_eq_canonReduce_unreduced",
    "MlDsaAvx512.scalarFwdNtt256Unreduced_canonReduce_concrete_spec",
    "MlDsaAvx512.avx512_use_hint_16_total",
    "MlDsaAvx512.avx512_dot_minus_montgomery16_col_total",
    "MlDsaAvx512.avx512_dot_minus_montgomery16_col_spec",
    "MlDsaAvx512.avx512_use_hint_16_spec",
    "MlDsaAvx512.avx512_fused_verify_row_spec",
    "MlDsaAvx512.mlDsaZLong_inv_spec",
    "MlDsaAvx512.mlDsaZbLong_inv_spec",
    "MlDsaAvx512.scalarUseHintLane_eq_fips204",
    "MlDsaAvx512.encode_w1_eq_fips204",
    "MlDsaAvx512.avx512_use_hint_16_fips204",
    "MlDsaAvx512.verifyInv_range",
    "MlDsaAvx512.avx512_fused_verify_row_concrete",
    "MlDsaAvx512.avx512_fused_verify_row_fips204",
    "MlDsaAvx512.fipsUseHint_eq_spec",
    "MlDsaAvx512.scalarDotMinusPoly_range",
    "MlDsaAvx512.verify_row_accept_zero",
    "MlDsaAvx512.verify_row_reject_zero",
]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return "\n".join(line.split("--", 1)[0] for line in src.splitlines())


def scan_forbidden() -> None:
    files = sorted(
        list((ROOT / "MlDsaAvx512").rglob("*.lean"))
        + list((ROOT / "MlDsaExtractAvx512").rglob("*.lean"))
        + [ROOT / "MlDsaAvx512.lean", ROOT / "MlDsaExtractAvx512.lean"]
        + [ROOT.parent / "lean" / "Spec" / "RoundingCoeff.lean"]
    )
    if not files:
        raise SystemExit("FAIL: no Lean source files found")
    for p in files:
        cleaned = strip_comments(p.read_text(encoding="utf-8"))
        for pat in FORBIDDEN:
            if re.search(pat, cleaned, flags=re.MULTILINE):
                raise SystemExit(f"FAIL: forbidden token matching {pat!r} in {p.relative_to(ROOT.parent)}")
    print(f"PASS forbidden token scan: clean ({len(files)} files)")


def run_build() -> None:
    res = subprocess.run(["lake", "build"], cwd=ROOT, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit("FAIL: lake build")
    print("PASS lake build: ok")


def audit_axioms() -> None:
    if not STATEMENTS_SPEC.is_file():
        raise SystemExit(f"FAIL: missing pinned statements spec: {STATEMENTS_SPEC}")
    if not VERIFY_STATEMENTS.is_file():
        raise SystemExit(f"FAIL: missing statement verifier: {VERIFY_STATEMENTS}")
    spec = json.loads(STATEMENTS_SPEC.read_text(encoding="utf-8"))
    pinned = set(spec.get("theorems", {}).keys())
    missing = [t for t in THEOREMS if t not in pinned]
    if missing:
        raise SystemExit(f"FAIL: statements.json missing headline theorems: {missing}")
    cmd = [
        sys.executable,
        "-I",
        "-B",
        str(VERIFY_STATEMENTS),
        "--project",
        str(ROOT),
        "--module",
        "MlDsaAvx512",
        "--spec",
        str(STATEMENTS_SPEC),
        "--require-cone-hashes",
    ]
    for ax in sorted(ALLOWED_AXIOMS):
        cmd.extend(["--allow-axiom", ax])
    res = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit("FAIL: statement-pinning and axiom audit failed")
    print(f"PASS statement-pinning & axiom audit: all {len(THEOREMS)} theorems pinned and use only {sorted(ALLOWED_AXIOMS)}")


def check_extraction_drift() -> None:
    extract_sh = ROOT.parent / "extract-avx512" / "extract.sh"
    charon = ROOT.parent / ".tools" / "aeneas" / "charon" / "bin" / "charon"
    aeneas = ROOT.parent / ".tools" / "aeneas" / "bin" / "aeneas"
    if not extract_sh.is_file():
        raise SystemExit(f"FAIL: missing {extract_sh}")
    if not (charon.is_file() and aeneas.is_file()):
        raise SystemExit(f"FAIL: Charon ({charon}) or Aeneas ({aeneas}) missing; extraction drift check is mandatory")
    res = subprocess.run(["bash", str(extract_sh), "--check"], cwd=ROOT, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit("FAIL: extract-avx512/extract.sh --check detected drift")
    print("PASS extraction drift check: MlDsaExtractAvx512 matches fresh Charon + Aeneas extraction")


def main() -> None:
    check_extraction_drift()
    scan_forbidden()
    run_build()
    audit_axioms()


if __name__ == "__main__":
    main()
