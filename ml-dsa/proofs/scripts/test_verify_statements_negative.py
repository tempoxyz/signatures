#!/usr/bin/env python3
"""Negative & positive regression test suite for verify_statements.py.

Verifies fail-closed behavior in an isolated temporary Lean 4 Lake project:
  (a) valid theorem matching expected type passes verify_statements.py,
  (b) theorem weakened to True with trivial FAILS verify_statements.py,
  (c) theorem with altered type (extra hypothesis / different conclusion) FAILS verify_statements.py,
  (d) theorem using sorryAx OR a custom axiom FAILS verify_statements.py,
  (e) missing theorem FAILS verify_statements.py.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
VERIFY_SCRIPT = SCRIPTS_DIR / "verify_statements.py"
TOOLCHAIN_FILE = SCRIPTS_DIR.parent / "lean" / "lean-toolchain"

EXPECTED_TYPE = "∀ (n : Nat), n + 0 = n"

LAKEFILE_TOML = """name = "NegTest"
defaultTargets = ["NegTest"]

[[lean_lib]]
name = "NegTest"
"""

NEG_TEST_LEAN = """namespace NegTest

def helper (n : Nat) : Nat := n + 0

axiom custom_ax : ∀ (n : Nat), n + 0 = n

theorem valid_thm : ∀ (n : Nat), n + 0 = n :=
  Nat.add_zero

theorem helper_thm : ∀ (n : Nat), helper n = n :=
  fun n => Nat.add_zero n

theorem weakened_true : True :=
  trivial

theorem altered_type : ∀ (n : Nat), n = 0 → n + 0 = n :=
  fun n _ => Nat.add_zero n

theorem sorry_thm : ∀ (n : Nat), n + 0 = n := by
  sorry

theorem custom_axiom_thm : ∀ (n : Nat), n + 0 = n :=
  custom_ax

end NegTest
"""


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def _run_verify(project: Path, spec_path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [
            sys.executable,
            "-I",
            "-B",
            str(VERIFY_SCRIPT),
            "--project",
            str(project),
            "--module",
            "NegTest",
            "--spec",
            str(spec_path),
        ],
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )


def main() -> int:
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="verify_statements_neg_") as tmp:
        proj = Path(tmp) / "proj"
        proj.mkdir()
        (proj / "lean-toolchain").write_text(toolchain, encoding="utf-8")
        (proj / "lakefile.toml").write_text(LAKEFILE_TOML, encoding="utf-8")
        (proj / "NegTest.lean").write_text(NEG_TEST_LEAN, encoding="utf-8")

        build = subprocess.run(
            ["lake", "build"],
            cwd=str(proj),
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=120,
        )
        if build.returncode != 0:
            print(f"ERROR: failed to build temp NegTest project:\n{build.stdout}\n{build.stderr}", file=sys.stderr)
            return 1

        cases = [
            ("valid theorem passes", {"NegTest.valid_thm": EXPECTED_TYPE}, True, "PASS:"),
            ("weakened to True fails", {"NegTest.weakened_true": EXPECTED_TYPE}, False, "FAIL:"),
            ("altered type fails", {"NegTest.altered_type": EXPECTED_TYPE}, False, "FAIL:"),
            ("sorryAx fails", {"NegTest.sorry_thm": EXPECTED_TYPE}, False, "sorryAx"),
            ("custom axiom fails", {"NegTest.custom_axiom_thm": EXPECTED_TYPE}, False, "custom_ax"),
            ("missing theorem fails", {"NegTest.missing_thm": EXPECTED_TYPE}, False, "FAIL:"),
        ]

        for idx, (label, mapping, expect_ok, expected_substr) in enumerate(cases):
            spec_path = Path(tmp) / f"spec_{idx}.json"
            spec_path.write_text(json.dumps(mapping, indent=2), encoding="utf-8")
            proc = _run_verify(proj, spec_path)
            combined = proc.stdout + "\n" + proc.stderr
            actual_ok = proc.returncode == 0
            if actual_ok != expect_ok:
                print(
                    f"FAIL [{label}]: expected ok={expect_ok}, got exit={proc.returncode}\n"
                    f"stdout: {proc.stdout}\nstderr: {proc.stderr}",
                    file=sys.stderr,
                )
                return 1
            if expected_substr not in combined:
                print(
                    f"FAIL [{label}]: expected {expected_substr!r} in output:\n{combined}",
                    file=sys.stderr,
                )
                return 1
            print(f"OK [{label}] (exit={proc.returncode})")

        # (g) Definition-cone pinning: compute hash, verify pass, tamper helper def body -> FAIL,
        #     change only proof body (proof irrelevance) -> PASS.
        cone_spec = Path(tmp) / "spec_cone.json"
        cone_spec.write_text(
            json.dumps({"theorems": {"NegTest.helper_thm": "∀ (n : Nat), NegTest.helper n = n"}}, indent=2),
            encoding="utf-8",
        )
        upd = subprocess.run(
            [
                sys.executable, "-I", "-B", str(VERIFY_SCRIPT),
                "--project", str(proj), "--module", "NegTest",
                "--spec", str(cone_spec), "--update-cone-hashes",
            ],
            env=_lean_env(), capture_output=True, text=True, timeout=120,
        )
        if upd.returncode != 0:
            print(f"FAIL [update cone hashes]: {upd.stdout}\n{upd.stderr}", file=sys.stderr)
            return 1
        ok_cone = _run_verify(proj, cone_spec)
        if ok_cone.returncode != 0 or "definition-cone hash" not in ok_cone.stdout:
            print(f"FAIL [cone hash pass]: {ok_cone.stdout}\n{ok_cone.stderr}", file=sys.stderr)
            return 1
        print("OK [definition-cone hash matches] (exit=0)")

        # Proof-irrelevance test: change ONLY helper_thm's proof body -> cone hash must remain identical!
        lean_proof_changed = NEG_TEST_LEAN.replace(
            "fun n => Nat.add_zero n",
            "by intro n; simp [helper]",
        )
        (proj / "NegTest.lean").write_text(lean_proof_changed, encoding="utf-8")
        subprocess.run(["lake", "build"], cwd=str(proj), env=_lean_env(), check=True, capture_output=True, timeout=120)
        ok_irrel = _run_verify(proj, cone_spec)
        if ok_irrel.returncode != 0:
            print(f"FAIL [proof irrelevance]: {ok_irrel.stdout}\n{ok_irrel.stderr}", file=sys.stderr)
            return 1
        print("OK [proof-body edit preserves cone hash (proof irrelevance)] (exit=0)")

        # Negative control: change helper's body while keeping theorem type & proof valid -> MUST FAIL!
        lean_def_tampered = NEG_TEST_LEAN.replace(
            "def helper (n : Nat) : Nat := n + 0",
            "def helper (n : Nat) : Nat := 0 + n",
        ).replace(
            "fun n => Nat.add_zero n",
            "fun n => Nat.zero_add n",
        )
        (proj / "NegTest.lean").write_text(lean_def_tampered, encoding="utf-8")
        subprocess.run(["lake", "build"], cwd=str(proj), env=_lean_env(), check=True, capture_output=True, timeout=120)
        fail_tampered = _run_verify(proj, cone_spec)
        combined = fail_tampered.stdout + "\n" + fail_tampered.stderr
        if fail_tampered.returncode == 0 or "definition-cone hash mismatch" not in combined:
            print(f"FAIL [tampered helper def must fail]: exit={fail_tampered.returncode}\n{combined}", file=sys.stderr)
            return 1
        print("OK [tampered helper def fails cone hash check] (exit=1)")

    print("PASS: all negative and positive verify_statements.py tests passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
