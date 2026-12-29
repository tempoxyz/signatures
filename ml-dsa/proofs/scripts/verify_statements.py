#!/usr/bin/env python3
"""Fail-closed Lean 4 theorem statement-pinning and axiom verifier.

Unlike name-only axiom audits, this helper verifies BOTH:
  1. Exact statement pinning: `example : (<expected_type_expr>) := @<theorem_name>`
     elaborates cleanly in `lake env lean --stdin`, rejecting missing theorems,
     weakened statements (e.g. `True`), extra hypotheses, or altered conclusions.
  2. Axiom hygiene: `#print axioms <theorem_name>` succeeds for every pinned
     theorem and depends strictly on `allowed_axioms` (default:
     `{propext, Classical.choice, Quot.sound}`).

CLI usage:
    python3 -I -B verify_statements.py \
        --project /path/to/lean-project \
        --module MyModule \
        --spec statements.json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections.abc import Mapping, Sequence, Set as AbstractSet
from dataclasses import dataclass
from pathlib import Path

DEFAULT_ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")


@dataclass(frozen=True)
class VerificationResult:
    ok: bool
    checked: dict[str, list[str]]
    errors: list[str]
    stdout: str
    stderr: str
    returncode: int


def _validate_ident(kind: str, name: str) -> None:
    if not isinstance(name, str) or not _IDENT_RE.match(name):
        raise ValueError(f"Invalid Lean {kind} identifier: {name!r}")


def _normalize_modules(module: str | Sequence[str]) -> list[str]:
    if isinstance(module, str):
        modules = [module]
    else:
        modules = list(module)
    if not modules:
        raise ValueError("At least one Lean module is required")
    for mod in modules:
        _validate_ident("module", mod)
    return modules


def build_check_script(
    module: str | Sequence[str],
    expected: Mapping[str, str],
    opens: Sequence[str] = (),
) -> str:
    """Build a Lean 4 script that pins every theorem's type and prints its axioms."""
    modules = _normalize_modules(module)
    for ns in opens:
        _validate_ident("namespace", ns)
    if not expected:
        raise ValueError("expected theorem map must be non-empty (fail-closed)")

    lines: list[str] = [f"import {mod}" for mod in modules]
    if opens:
        lines.append("open " + " ".join(opens))
    lines.append("")

    for thm, type_expr in expected.items():
        _validate_ident("theorem", thm)
        if not isinstance(type_expr, str) or not type_expr.strip():
            raise ValueError(f"Empty expected type expression for {thm!r}")
        lines.append("section")
        lines.append(f"example : ({type_expr.strip()}) := @{thm}")
        lines.append("end")
        lines.append(f"#print axioms {thm}")
        lines.append("")

    return "\n".join(lines)


def _parse_axioms(stdout: str, theorem: str) -> set[str] | None:
    """Extract the exact axiom set printed by `#print axioms <theorem>`, or None if missing."""
    joined = re.sub(r"\s*\n\s+", " ", stdout)
    m_dep = re.search(
        rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",
        joined,
    )
    if m_dep:
        return {a.strip() for a in m_dep.group(1).split(",") if a.strip()}
    m_none = re.search(
        rf"'{re.escape(theorem)}' does not depend on any axioms",
        joined,
    )
    if m_none:
        return set()
    return None


def verify_statements(
    project_dir: str | os.PathLike[str],
    module: str | Sequence[str],
    expected: Mapping[str, str],
    *,
    allowed_axioms: AbstractSet[str] = DEFAULT_ALLOWED_AXIOMS,
    opens: Sequence[str] = (),
    timeout: float | None = 300.0,
) -> VerificationResult:
    """Verify exact theorem statements and axioms in a Lean 4 Lake project.

    Fails closed on any missing theorem, type mismatch, Lean elaboration error,
    missing `#print axioms` output, or non-standard axiom.
    """
    proj = Path(project_dir)
    if not proj.is_dir():
        return VerificationResult(
            ok=False,
            checked={},
            errors=[f"Lean project directory does not exist: {proj}"],
            stdout="",
            stderr="",
            returncode=-1,
        )

    try:
        script = build_check_script(module, expected, opens=opens)
    except ValueError as exc:
        return VerificationResult(
            ok=False,
            checked={},
            errors=[str(exc)],
            stdout="",
            stderr="",
            returncode=-1,
        )

    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(proj),
            env=env,
            input=script,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        return VerificationResult(
            ok=False,
            checked={},
            errors=[f"lake env lean --stdin timed out after {timeout}s"],
            stdout=exc.stdout or "" if isinstance(exc.stdout, str) else "",
            stderr=exc.stderr or "" if isinstance(exc.stderr, str) else "",
            returncode=-1,
        )
    except OSError as exc:
        return VerificationResult(
            ok=False,
            checked={},
            errors=[f"Failed to invoke lake: {exc}"],
            stdout="",
            stderr="",
            returncode=-1,
        )

    errors: list[str] = []
    checked: dict[str, list[str]] = {}
    allowed = set(allowed_axioms)

    if proc.returncode != 0:
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        error_lines = [
            ln
            for ln in combined.splitlines()
            if re.search(r"error(?:\([^)]*\))?:", ln) or "Type mismatch" in ln
        ]
        summary = "; ".join(error_lines[:6]) if error_lines else combined[-500:]
        errors.append(
            f"Lean statement/type check failed (exit {proc.returncode}): {summary}"
        )

    for thm in expected:
        axs = _parse_axioms(proc.stdout, thm)
        if axs is None:
            errors.append(f"{thm}: missing '#print axioms' output")
            continue
        extra = axs - allowed
        if extra:
            errors.append(f"{thm}: disallowed axioms {sorted(extra)}")
        else:
            checked[thm] = sorted(axs)

    ok = proc.returncode == 0 and not errors and len(checked) == len(expected)
    return VerificationResult(
        ok=ok,
        checked=checked,
        errors=errors,
        stdout=proc.stdout,
        stderr=proc.stderr,
        returncode=proc.returncode,
    )


def _load_spec(spec_path: Path) -> tuple[dict[str, str], list[str], list[str]]:
    raw = json.loads(spec_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("Spec JSON must be an object")
    if "theorems" in raw and isinstance(raw["theorems"], dict):
        theorems = raw["theorems"]
        opens = list(raw.get("opens", []))
        if "modules" in raw:
            if not isinstance(raw["modules"], list) or not all(
                isinstance(m, str) for m in raw["modules"]
            ):
                raise ValueError("Spec 'modules' must be a list of module names")
            modules = list(raw["modules"])
        elif raw.get("module"):
            modules = [raw["module"]]
        else:
            modules = []
        return theorems, opens, modules
    return raw, [], []


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-closed Lean 4 theorem statement-pinning and axiom verifier."
    )
    parser.add_argument("--project", required=True, help="Path to Lean Lake project directory")
    parser.add_argument(
        "--module",
        dest="modules",
        action="append",
        default=None,
        help="Lean module(s) to import (repeatable; overrides spec 'module'/'modules')",
    )
    parser.add_argument(
        "--spec",
        required=True,
        help="Path to JSON file mapping {theorem_name: expected_type_expr}",
    )
    parser.add_argument(
        "--open",
        dest="opens",
        action="append",
        default=[],
        help="Namespace(s) to open before checking statements (repeatable)",
    )
    parser.add_argument(
        "--allow-axiom",
        dest="allowed_axioms",
        action="append",
        default=None,
        help="Override allowed axiom set (repeatable; default: propext, Classical.choice, Quot.sound)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=300.0,
        help="Subprocess timeout in seconds (default: 300)",
    )
    parser.add_argument(
        "--json",
        dest="as_json",
        action="store_true",
        help="Print structured JSON result",
    )
    args = parser.parse_args(argv)

    theorems, spec_opens, spec_modules = _load_spec(Path(args.spec))
    modules = args.modules if args.modules else spec_modules
    if not modules:
        parser.error("--module is required when not specified in --spec JSON")
    mod_arg: str | Sequence[str] = modules[0] if len(modules) == 1 else modules
    mod_label = ", ".join(modules)
    opens = [*spec_opens, *args.opens]
    allowed = (
        frozenset(args.allowed_axioms)
        if args.allowed_axioms is not None
        else DEFAULT_ALLOWED_AXIOMS
    )

    res = verify_statements(
        args.project,
        mod_arg,
        theorems,
        allowed_axioms=allowed,
        opens=opens,
        timeout=args.timeout,
    )

    if args.as_json:
        print(
            json.dumps(
                {
                    "ok": res.ok,
                    "checked": res.checked,
                    "errors": res.errors,
                    "returncode": res.returncode,
                },
                indent=2,
            )
        )
    else:
        if res.ok:
            print(
                f"PASS: verified {len(res.checked)} theorem statement(s) and axioms in {mod_label}"
            )
            for thm, axs in res.checked.items():
                print(f"  {thm}: {axs}")
        else:
            print(f"FAIL: statement verification failed for {mod_label}", file=sys.stderr)
            for err in res.errors:
                print(f"  - {err}", file=sys.stderr)
    return 0 if res.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
