#!/usr/bin/env python3
"""Fail-closed verifier for Aeneas-extracted AVX-512F ML-DSA NTT kernel proofs."""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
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
]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return "\n".join(line.split("--", 1)[0] for line in src.splitlines())


def scan_forbidden() -> None:
    files = sorted(
        list((ROOT / "MlDsaAvx512").rglob("*.lean"))
        + list((ROOT / "MlDsaExtractAvx512").rglob("*.lean"))
        + [ROOT / "MlDsaAvx512.lean", ROOT / "MlDsaExtractAvx512.lean"]
    )
    if not files:
        raise SystemExit("FAIL: no Lean source files found")
    for p in files:
        cleaned = strip_comments(p.read_text(encoding="utf-8"))
        for pat in FORBIDDEN:
            if re.search(pat, cleaned, flags=re.MULTILINE):
                raise SystemExit(f"FAIL: forbidden token matching {pat!r} in {p.relative_to(ROOT)}")
    print(f"PASS forbidden token scan: clean ({len(files)} files)")


def run_build() -> None:
    res = subprocess.run(["lake", "build"], cwd=ROOT, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit("FAIL: lake build")
    print("PASS lake build: ok")


def audit_axioms() -> None:
    script = "import MlDsaAvx512\n" + "\n".join(f"#print axioms {t}" for t in THEOREMS) + "\n"
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input=script,
        text=True,
        capture_output=True,
    )
    if res.returncode != 0:
        sys.stderr.write(res.stdout + res.stderr)
        raise SystemExit("FAIL: axiom audit lean invocation failed")
    out = res.stdout + res.stderr
    for t in THEOREMS:
        m = re.search(rf"'{re.escape(t)}' depends on axioms: \[(.*?)\]", out)
        if not m:
            raise SystemExit(f"FAIL: missing axiom line for {t}\n{out}")
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            raise SystemExit(f"FAIL: {t} uses disallowed axioms: {sorted(extra)}")
    print(f"PASS axiom audit: all {len(THEOREMS)} theorems use only {sorted(ALLOWED_AXIOMS)}")


def main() -> None:
    scan_forbidden()
    run_build()
    audit_axioms()


if __name__ == "__main__":
    main()
