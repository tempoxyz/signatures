#!/usr/bin/env python3
"""Combined local pre-push gate for tempoxyz/signatures (ml-dsa + slh-dsa + proofs).

Usage:
    python3 -I -B ml-dsa/proofs/scripts/pre_push_gate.py
"""
from __future__ import annotations

import os
import pathlib
import subprocess
import sys
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]


def run_step(name: str, cmd: list[str], extra_env: dict[str, str] | None = None, cwd: pathlib.Path = REPO_ROOT) -> None:
    t0 = time.monotonic()
    env = os.environ.copy()
    env["PATH"] = f"{pathlib.Path.home() / '.elan' / 'bin'}:{pathlib.Path.home() / '.cargo' / 'bin'}:{env.get('PATH', '')}"
    if extra_env:
        env.update(extra_env)
    print(f"=== {name} ===", flush=True)
    res = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        sys.stderr.write(res.stdout[-4000:] + "\n" + res.stderr[-4000:] + "\n")
        raise SystemExit(f"FAIL [{name}] (exit {res.returncode}, {dt:.1f}s)")
    print(f"PASS [{name}] ({dt:.1f}s)", flush=True)


def main() -> int:
    run_step("cargo fmt --check", ["cargo", "fmt", "-p", "ml-dsa", "-p", "slh-dsa", "--check"])
    run_step(
        "cargo clippy -D warnings",
        ["cargo", "clippy", "-p", "ml-dsa", "-p", "slh-dsa", "--all-targets", "--all-features", "--", "-D", "warnings"],
    )
    run_step(
        "ml-dsa AVX-512 differential & rigorous tests",
        [
            "cargo", "test", "-p", "ml-dsa", "--release",
            "--features", "alloc,proof-harness",
            "--test", "avx512_differential",
            "--test", "rigorous_verification",
        ],
        extra_env={"ML_DSA_REQUIRE_AVX512": "1", "RUSTFLAGS": "-Dwarnings"},
    )
    run_step(
        "slh-dsa release unit tests",
        ["cargo", "test", "-p", "slh-dsa", "--release", "--lib"],
        extra_env={"RUSTFLAGS": "-Dwarnings"},
    )
    run_step(
        "Miri multi-lane pointer test (-Zmiri-recursive-validation)",
        [
            "cargo", "+nightly", "miri", "test", "-p", "ml-dsa", "--lib",
            "sampling::parallel::tests::expand_a_multi_rho_rows_multilane_pointer_miri",
        ],
        extra_env={"MIRIFLAGS": "-Zmiri-recursive-validation", "RUSTFLAGS": ""},
    )
    run_step(
        "verify_statements.py negative self-tests",
        [sys.executable, "-I", "-B", "ml-dsa/proofs/scripts/test_verify_statements_negative.py"],
    )
    run_step(
        "ml-dsa/proofs/lean-avx512 (47 pinned)",
        [sys.executable, "-I", "-B", "ml-dsa/proofs/lean-avx512/check.py"],
    )
    run_step(
        "mldsa-avx512-x86 reproducible live ELF & CT (20 pinned)",
        [sys.executable, "-I", "-B", "ml-dsa/proofs/lean-bin-x86/mldsa-avx512-x86/check.py"],
        extra_env={"RUSTUP_TOOLCHAIN": "1.100.1"},
    )
    run_step(
        "mldsa-ntt-x86 reproducible live ELF & CT (36 pinned)",
        [sys.executable, "-I", "-B", "ml-dsa/proofs/lean-bin-x86/mldsa-ntt-x86/check.py"],
        extra_env={"RUSTUP_TOOLCHAIN": "1.100.1"},
    )
    run_step(
        "sail-x86-crosscheck (333 insns, 34 pinned)",
        [sys.executable, "-I", "-B", "ml-dsa/proofs/sail-x86-crosscheck/check_coverage.py"],
    )
    run_step(
        "slh-dsa/proofs/lean statement pinning (23 pinned)",
        [
            sys.executable, "-I", "-B", "ml-dsa/proofs/scripts/verify_statements.py",
            "--project", "slh-dsa/proofs/lean",
            "--spec", "slh-dsa/proofs/lean/statements.json",
            "--allow-axiom", "propext",
            "--allow-axiom", "Classical.choice",
            "--allow-axiom", "Quot.sound",
        ],
    )
    run_step(
        "slh-dsa/proofs/lean-extracted (live extract.sh --check + 86 pinned)",
        ["bash", "slh-dsa/proofs/lean-extracted/check.sh"],
    )
    print("\nALL PRE-PUSH GATES PASSED!", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
