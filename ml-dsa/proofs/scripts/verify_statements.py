#!/usr/bin/env python3
"""Fail-closed Lean 4 theorem statement-pinning, definition-cone hashing, and axiom verifier.

Unlike name-only axiom audits, this helper verifies THREE things:
  1. Exact statement pinning: `example : (<expected_type_expr>) := @<theorem_name>`
     elaborates cleanly in `lake env lean --stdin`, rejecting missing theorems,
     weakened statements (e.g. `True`), extra hypotheses, or altered conclusions.
  2. Transitive definition-cone hashing (VLean-style term addresses): traverses the
     kernel `Environment` from every pinned theorem's type through every reachable
     `def`, `opaque`, `inductive`, `ctor`, `rec`, `quot`, `axiom`, and referenced
     declaration type (omitting theorem proof bodies by proof irrelevance), computing
     a deterministic SHA-256 digest over the exact kernel `Expr`s. When `cone_hashes`
     are present in `statements.json` (or `--require-cone-hashes` is passed), any
     silent change to a helper `def` in the dependency cone fails closed even if the
     theorem's printed type string is unchanged.
  3. Axiom hygiene: `#print axioms <theorem_name>` succeeds for every pinned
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
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Mapping, Sequence, Set as AbstractSet
from dataclasses import dataclass, field
from pathlib import Path

DEFAULT_ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9₀-₉_']*(?:\.[A-Za-z_][A-Za-z0-9₀-₉_']*)*$")

_LEAN_CONE_HASHER = r'''
namespace _VerifyStatementsCone
open Lean

private partial def encodeLevel : Level → String
  | .zero => "Z"
  | .succ l => "(S " ++ encodeLevel l ++ ")"
  | .max l1 l2 => "(M " ++ encodeLevel l1 ++ " " ++ encodeLevel l2 ++ ")"
  | .imax l1 l2 => "(I " ++ encodeLevel l1 ++ " " ++ encodeLevel l2 ++ ")"
  | .param n => "(P " ++ n.toString ++ ")"
  | .mvar m => "(MV " ++ m.name.toString ++ ")"

private def encodeBinderInfo : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

private partial def encodeExpr : Expr → String
  | .bvar i => "(B " ++ toString i ++ ")"
  | .fvar f => "(F " ++ f.name.toString ++ ")"
  | .mvar m => "(V " ++ m.name.toString ++ ")"
  | .sort l => "(U " ++ encodeLevel l ++ ")"
  | .const n ls =>
    "(C " ++ n.toString ++ " [" ++ String.intercalate "," (ls.map encodeLevel) ++ "])"
  | .app f a => "(A " ++ encodeExpr f ++ " " ++ encodeExpr a ++ ")"
  | .lam _ ty b bi =>
    "(L " ++ encodeBinderInfo bi ++ " " ++ encodeExpr ty ++ " " ++ encodeExpr b ++ ")"
  | .forallE _ ty b bi =>
    "(Pi " ++ encodeBinderInfo bi ++ " " ++ encodeExpr ty ++ " " ++ encodeExpr b ++ ")"
  | .letE _ ty v b nd =>
    "(Let " ++ (if nd then "1" else "0") ++ " " ++ encodeExpr ty ++ " " ++ encodeExpr v ++ " " ++ encodeExpr b ++ ")"
  | .lit (.natVal n) => "(Nat " ++ toString n ++ ")"
  | .lit (.strVal s) => "(Str " ++ reprStr s ++ ")"
  | .mdata _ e => encodeExpr e
  | .proj n i e => "(Pr " ++ n.toString ++ " " ++ toString i ++ " " ++ encodeExpr e ++ ")"

private def encodeParams (ps : List Name) : String :=
  "[" ++ String.intercalate "," (ps.map Name.toString) ++ "]"

private def directDepsAndRecord (env : Environment) (n : Name) : (Array Name × String) :=
  match env.find? n with
  | none => (#[], "MISSING|" ++ n.toString)
  | some (.defnInfo v) =>
    let deps := v.type.getUsedConstants ++ v.value.getUsedConstants
    let recStr := "DEF|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type ++ "|" ++ encodeExpr v.value
    (deps, recStr)
  | some (.opaqueInfo v) =>
    let deps := v.type.getUsedConstants ++ v.value.getUsedConstants
    let recStr := "OPAQUE|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type ++ "|" ++ encodeExpr v.value
    (deps, recStr)
  | some (.axiomInfo v) =>
    let deps := v.type.getUsedConstants
    let recStr := "AXIOM|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type
    (deps, recStr)
  | some (.thmInfo v) =>
    -- Proof irrelevance: pin theorem type, omit proof body.
    let deps := v.type.getUsedConstants
    let recStr := "THM|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type
    (deps, recStr)
  | some (.inductInfo v) =>
    let deps := v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray
    let recStr := "IND|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ toString v.numParams ++ "|" ++ toString v.numIndices ++ "|" ++ encodeExpr v.type ++ "|" ++ encodeParams v.ctors
    (deps, recStr)
  | some (.ctorInfo v) =>
    let deps := v.type.getUsedConstants.push v.induct
    let recStr := "CTOR|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ v.induct.toString ++ "|" ++ toString v.cidx ++ "|" ++ toString v.numParams ++ "|" ++ toString v.numFields ++ "|" ++ encodeExpr v.type
    (deps, recStr)
  | some (.recInfo v) =>
    let deps := v.type.getUsedConstants ++ v.all.toArray
    let recStr := "REC|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type
    (deps, recStr)
  | some (.quotInfo v) =>
    let deps := v.type.getUsedConstants
    let recStr := "QUOT|" ++ n.toString ++ "|" ++ encodeParams v.levelParams ++ "|" ++ encodeExpr v.type
    (deps, recStr)

private partial def collectCone (env : Environment) (work : List Name) (visited : NameSet) : NameSet :=
  match work with
  | [] => visited
  | n :: rest =>
    if visited.contains n then
      collectCone env rest visited
    else
      let visited' := visited.insert n
      let (deps, _) := directDepsAndRecord env n
      collectCone env (deps.toList ++ rest) visited'

def dumpCones (outPath : System.FilePath) (thms : List Name) : MetaM Unit := do
  let env ← getEnv
  let mut allVisited : NameSet := {}
  let mut lines : Array String := #[]
  for thm in thms do
    match env.find? thm with
    | none =>
      lines := lines.push ("ROOT_MISSING " ++ thm.toString)
    | some info =>
      let rootRec := "ROOT|" ++ thm.toString ++ "|" ++ encodeParams info.levelParams ++ "|" ++ encodeExpr info.type
      let cone := collectCone env info.type.getUsedConstants.toList {}
      let depsSorted := (cone.toList.map Name.toString).mergeSort (· ≤ ·)
      for n in cone.toList do
        allVisited := allVisited.insert n
      lines := lines.push ("ROOT " ++ thm.toString ++ " " ++ rootRec)
      lines := lines.push ("CONE " ++ thm.toString ++ " " ++ String.intercalate " " depsSorted)
  let allSorted := (allVisited.toList).mergeSort (fun a b => a.toString ≤ b.toString)
  for n in allSorted do
    let (_, recStr) := directDepsAndRecord env n
    lines := lines.push ("DECL " ++ n.toString ++ " " ++ recStr)
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")

end _VerifyStatementsCone
'''


@dataclass(frozen=True)
class VerificationResult:
    ok: bool
    checked: dict[str, list[str]]
    errors: list[str]
    stdout: str
    stderr: str
    returncode: int
    cone_hashes: dict[str, str] = field(default_factory=dict)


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
    cone_dump_path: Path | None = None,
) -> str:
    """Build a Lean 4 script that pins every theorem's type, prints its axioms, and dumps definition cones."""
    modules = _normalize_modules(module)
    for ns in opens:
        _validate_ident("namespace", ns)
    if not expected:
        raise ValueError("expected theorem map must be non-empty (fail-closed)")

    lines: list[str] = [f"import {mod}" for mod in modules]
    if cone_dump_path is not None:
        lines.append("import Lean")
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

    if cone_dump_path is not None:
        lines.append(_LEAN_CONE_HASHER)
        thm_list = ", ".join(f"{chr(96)}{thm}" for thm in expected)
        escaped_path = str(cone_dump_path).replace("\\", "\\\\").replace('"', '\\"')
        lines.append(
            f'run_meta _VerifyStatementsCone.dumpCones "{escaped_path}" [{thm_list}]'
        )
        lines.append("")

    return "\n".join(lines)


def _compute_cone_hashes(dump_path: Path) -> dict[str, str]:
    """Compute SHA-256 transitive definition-cone digests from the Lean cone dump."""
    if not dump_path.is_file():
        return {}
    decl_hashes: dict[str, str] = {}
    root_records: dict[str, str] = {}
    cone_deps: dict[str, list[str]] = {}

    for line in dump_path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        if line.startswith("DECL "):
            _, name, rec = line.split(" ", 2)
            decl_hashes[name] = hashlib.sha256(rec.encode("utf-8")).hexdigest()
        elif line.startswith("ROOT "):
            _, name, rec = line.split(" ", 2)
            root_records[name] = rec
        elif line.startswith("CONE "):
            parts = line.split(" ")
            name = parts[1]
            cone_deps[name] = [d for d in parts[2:] if d]

    out: dict[str, str] = {}
    for thm, root_rec in root_records.items():
        h = hashlib.sha256()
        h.update(root_rec.encode("utf-8"))
        h.update(b"\n")
        for dep in cone_deps.get(thm, []):
            dep_h = decl_hashes.get(dep, "MISSING")
            h.update(f"{dep}:{dep_h}\n".encode("utf-8"))
        out[thm] = h.hexdigest()
    return out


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
    expected_cone_hashes: Mapping[str, str] | None = None,
    require_cone_hashes: bool = False,
    compute_cones: bool = True,
    timeout: float | None = 300.0,
) -> VerificationResult:
    """Verify exact theorem statements, definition-cone hashes, and axioms in a Lean 4 Lake project.

    Fails closed on any missing theorem, type mismatch, Lean elaboration error,
    missing `#print axioms` output, non-standard axiom, or definition-cone hash mismatch.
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

    need_cones = compute_cones or bool(expected_cone_hashes) or require_cone_hashes
    tmp_ctx = tempfile.TemporaryDirectory(prefix="verify_statements_cone_") if need_cones else None
    cone_dump_path = Path(tmp_ctx.name) / "cones.txt" if tmp_ctx is not None else None

    try:
        try:
            script = build_check_script(
                module, expected, opens=opens, cone_dump_path=cone_dump_path
            )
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

        cone_hashes = (
            _compute_cone_hashes(cone_dump_path)
            if cone_dump_path is not None
            else {}
        )
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()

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

    if expected_cone_hashes is not None or require_cone_hashes:
        pinned = expected_cone_hashes or {}
        for thm in expected:
            actual_h = cone_hashes.get(thm)
            expected_h = pinned.get(thm)
            if expected_h is None:
                errors.append(f"{thm}: missing pinned definition-cone hash")
            elif actual_h is None:
                errors.append(f"{thm}: failed to compute definition-cone hash")
            elif actual_h != expected_h:
                errors.append(
                    f"{thm}: definition-cone hash mismatch "
                    f"(expected {expected_h[:16]}..., got {actual_h[:16]}...)"
                )

    ok = proc.returncode == 0 and not errors and len(checked) == len(expected)
    return VerificationResult(
        ok=ok,
        checked=checked,
        errors=errors,
        stdout=proc.stdout,
        stderr=proc.stderr,
        returncode=proc.returncode,
        cone_hashes=cone_hashes,
    )


def _load_spec(
    spec_path: Path,
) -> tuple[dict[str, str], list[str], list[str], dict[str, str] | None]:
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
        cone_hashes = raw.get("cone_hashes")
        if cone_hashes is not None and (
            not isinstance(cone_hashes, dict)
            or not all(isinstance(k, str) and isinstance(v, str) for k, v in cone_hashes.items())
        ):
            raise ValueError("Spec 'cone_hashes' must be a mapping of {theorem: sha256_hex}")
        return theorems, opens, modules, cone_hashes
    return raw, [], [], None


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-closed Lean 4 theorem statement-pinning, definition-cone hashing, and axiom verifier."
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
        "--require-cone-hashes",
        action="store_true",
        help="Fail if 'cone_hashes' is missing from --spec JSON",
    )
    parser.add_argument(
        "--update-cone-hashes",
        action="store_true",
        help="Compute transitive definition-cone SHA-256 hashes and write them into --spec JSON",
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

    spec_path = Path(args.spec)
    theorems, spec_opens, spec_modules, spec_cone_hashes = _load_spec(spec_path)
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
        expected_cone_hashes=None if args.update_cone_hashes else spec_cone_hashes,
        require_cone_hashes=args.require_cone_hashes and not args.update_cone_hashes,
        compute_cones=True,
        timeout=args.timeout,
    )

    if args.update_cone_hashes:
        if not res.ok:
            print(f"FAIL: cannot update cone hashes because statement verification failed for {mod_label}", file=sys.stderr)
            for err in res.errors:
                print(f"  - {err}", file=sys.stderr)
            return 1
        raw = json.loads(spec_path.read_text(encoding="utf-8"))
        if "theorems" not in raw:
            raw = {"theorems": raw}
        raw["cone_hashes"] = {k: res.cone_hashes[k] for k in theorems}
        spec_path.write_text(json.dumps(raw, indent=2) + "\n", encoding="utf-8")
        print(f"UPDATED: wrote {len(raw['cone_hashes'])} definition-cone SHA-256 hash(es) to {spec_path}")
        return 0

    if args.as_json:
        print(
            json.dumps(
                {
                    "ok": res.ok,
                    "checked": res.checked,
                    "cone_hashes": res.cone_hashes,
                    "errors": res.errors,
                    "returncode": res.returncode,
                },
                indent=2,
            )
        )
    else:
        if res.ok:
            cone_note = (
                f" + {len(spec_cone_hashes)} pinned definition-cone hash(es)"
                if spec_cone_hashes
                else ""
            )
            print(
                f"PASS: verified {len(res.checked)} theorem statement(s){cone_note} and axioms in {mod_label}"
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
