#!/usr/bin/env python3
"""Fail-closed repository linter for the PQC formal verification end state."""

from __future__ import annotations

import json
import os
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REQUIRED_ML_DSA_THEOREMS = [
    "verify_refines_fips204",
    "scalar_backend_refines",
    "avx2_backend_refines",
    "avx512_backend_refines",
    "verify_agrees",
    "decode_strict",
    "batch_eq_single",
    "keygen_refines_fips204",
    "sign_refines_fips204",
    "sign_then_verify",
]

REQUIRED_SLH_DSA_THEOREMS = [
    "verify_refines_fips205",
    "f_many_refines",
    "h_many_refines",
    "t_many_refines",
    "chains_refines",
    "keccak_lanes",
    "backend_refines",
    "verify_agrees",
    "decode_strict",
    "batch_eq_single",
    "keygen_refines_fips205",
    "sign_refines_fips205",
    "parallel_sign_eq_sign",
    "sign_then_verify",
]


class ViolationLedger:
    def __init__(self) -> None:
        self.by_cat: dict[str, list[str]] = defaultdict(list)

    def add(self, cat: str, msg: str) -> None:
        self.by_cat[cat].append(msg)

    @property
    def total(self) -> int:
        return sum(len(v) for v in self.by_cat.values())


def iter_repo_files(subdirs: list[str] | None = None):
    skip_dirs = {".git", ".lake", "target", "node_modules", ".tools", "__pycache__"}
    roots = [ROOT / d for d in subdirs] if subdirs else [ROOT]
    for base in roots:
        if not base.exists():
            continue
        for dp, dns, fns in os.walk(base):
            dns[:] = [d for d in dns if d not in skip_dirs]
            for fn in fns:
                yield Path(dp) / fn


def check_one_source_one_body(v: ViolationLedger) -> None:
    cfg_aeneas_re = re.compile(r"cfg\s*\(\s*(?:not\s*\(\s*)?aeneas\b|--cfg\s+aeneas\b|check-cfg=cfg\(aeneas\)")
    for p in iter_repo_files():
        if p.resolve() == Path(__file__).resolve():
            continue
        if p.suffix in {".png", ".jpg", ".o", ".a", ".olean", ".bin", ".json", ".lock", ".pdf"}:
            continue
        try:
            txt = p.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        rel = p.relative_to(ROOT).as_posix()
        for lineno, line in enumerate(txt.splitlines(), 1):
            if cfg_aeneas_re.search(line):
                v.add("1.1 cfg(aeneas) forbidden", f"{rel}:{lineno}: {line.strip()[:120]}")

    for p in iter_repo_files(["ml-dsa/proofs", "slh-dsa/proofs", "proofs"]):
        if p.name != "extract.sh":
            continue
        rel = p.relative_to(ROOT).as_posix()
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for lineno, line in enumerate(txt.splitlines(), 1):
            s = line.strip()
            if s.startswith("#"):
                continue
            if re.search(r"--cfg\s+(keccak_backend|ml_dsa_backend|aeneas)", s):
                v.add("1.2 non-release extraction cfg", f"{rel}:{lineno}: {s[:120]}")
            if re.search(r"\b(normalize|select|entry)\.py\b", s):
                v.add("1.3 generated Lean post-processed", f"{rel}:{lineno}: {s[:120]}")
            if "--opaque" in s and any(k in s for k in ("ml_dsa::", "slh_dsa::", "keccak::")):
                v.add("1.4 shipping fn marked --opaque", f"{rel}:{lineno}: {s[:120]}")
            if "$SCRIPT_DIR" in s and "SCRIPT_DIR=" not in txt:
                v.add("1.5 broken extract.sh var", f"{rel}:{lineno}: unbound $SCRIPT_DIR")
            if "/var/tmp/" in s:
                v.add("1.5 shared /var/tmp target dir", f"{rel}:{lineno}: {s[:120]}")

    for crate in ("ml-dsa", "slh-dsa"):
        for p in iter_repo_files([f"{crate}/src"]):
            if p.suffix != ".rs":
                continue
            rel = p.relative_to(ROOT).as_posix()
            lines = p.read_text(encoding="utf-8", errors="ignore").splitlines()
            for idx, line in enumerate(lines, 1):
                if 'feature = "proof-harness"' in line:
                    window = "\n".join(lines[idx - 1 : idx + 3])
                    if rel.endswith("/src/lib.rs") and "pub mod proof_harness" in window:
                        body_lines = len(lines) - idx
                        v.add(
                            "1.6 proof-harness bloated",
                            f"{rel}:{idx}: pub mod proof_harness spans ~{body_lines} lines (must be one-line calls into shipping fns)",
                        )
                    else:
                        v.add("1.6 proof-harness gate in src", f"{rel}:{idx}: {line.strip()[:120]}")

    arith_re = re.compile(r"(?<![-=>!])(\+|\-|\*|/|%|<<|>>)(?![=>])")
    for crate in ("ml-dsa", "slh-dsa"):
        for p in iter_repo_files([f"{crate}/src"]):
            if p.suffix != ".rs":
                continue
            rel = p.relative_to(ROOT).as_posix()
            lines = p.read_text(encoding="utf-8", errors="ignore").splitlines()
            unsafe_fn_count = sum(1 for l in lines if re.search(r"\bunsafe\s+fn\b", l))
            unsafe_blk_count = sum(1 for l in lines if re.search(r"\bunsafe\s*\{", l))
            if unsafe_fn_count or unsafe_blk_count:
                arith_hits = 0
                in_unsafe = False
                depth = 0
                for l in lines:
                    code = l.split("//", 1)[0]
                    if not in_unsafe and re.search(r"\bunsafe\s*(fn\b|\{)", code):
                        in_unsafe = True
                        depth = code.count("{") - code.count("}")
                    elif in_unsafe:
                        depth += code.count("{") - code.count("}")
                        if arith_re.search(code) and "_mm" not in code and "let " in code:
                            arith_hits += 1
                        if depth <= 0:
                            in_unsafe = False
                if arith_hits > 0:
                    v.add(
                        "1.7 unsafe shell contains arithmetic",
                        f"{rel}: {unsafe_fn_count} unsafe fn, {unsafe_blk_count} unsafe blocks, ~{arith_hits} arithmetic lines inside unsafe",
                    )


def check_spec_and_suites(v: ViolationLedger) -> None:
    suites_path = ROOT / "proofs/suites.json"
    if not suites_path.exists():
        v.add("2.1 suites.json missing", "proofs/suites.json does not exist")
        return

    suites_doc = json.loads(suites_path.read_text(encoding="utf-8"))
    suites = suites_doc.get("suites", [])
    registered_dirs = {os.path.normpath(s["project"]) for s in suites if "project" in s}

    lake_dirs = set()
    for p in iter_repo_files():
        if p.name in ("lakefile.toml", "lakefile.lean"):
            lake_dirs.add(os.path.normpath(p.parent.relative_to(ROOT).as_posix()))

    for missing in sorted(lake_dirs - registered_dirs):
        v.add("2.1 proof dir missing from suites.json", f"{missing} has a lakefile but is not in proofs/suites.json")

    for s in suites:
        scope = s.get("scope", "")
        if "snapshot" in s.get("id", "") or "snapshot" in scope.lower():
            v.add("2.2 historical snapshot suite", f"suite '{s['id']}' ({s.get('project')}): {scope or 'snapshot, not shipping code'}")

    ci_path = ROOT / ".github/workflows/proofs.yml"
    if ci_path.exists():
        ci_txt = ci_path.read_text(encoding="utf-8")
        if "acvp-kat" not in ci_txt:
            v.add("2.3 ACVP spec check missing from CI", ".github/workflows/proofs.yml does not run proofs/acvp-kat")
        if "proofs/lint.py" not in ci_txt:
            v.add("2.4 lint.py missing from CI", ".github/workflows/proofs.yml does not run proofs/lint.py as a required job")
    else:
        v.add("2.3 proofs.yml missing", ".github/workflows/proofs.yml not found")

    for p in iter_repo_files(["ml-dsa/proofs", "slh-dsa/proofs"]):
        if p.name == "Spec.lean" and "lean-bin-x86" not in p.as_posix():
            v.add("2.5 duplicate Spec library", f"{p.relative_to(ROOT).as_posix()} duplicates proofs/Spec")


def check_theorems(v: ViolationLedger) -> None:
    suites_path = ROOT / "proofs/suites.json"
    if not suites_path.exists():
        return
    suites = json.loads(suites_path.read_text(encoding="utf-8")).get("suites", [])

    all_pinned_names: set[str] = set()
    missing_source = 0
    missing_witness = 0
    missing_examples = 0
    missing_mutation = 0
    missing_cone = 0
    total_pinned = 0

    for s in suites:
        stmt_rel = s.get("statements")
        if not stmt_rel or not (ROOT / stmt_rel).exists():
            v.add("3.1 missing statements.json", f"suite '{s['id']}' has no statements.json at {stmt_rel}")
            continue
        doc = json.loads((ROOT / stmt_rel).read_text(encoding="utf-8"))
        cones = doc.get("cones") or doc.get("cone_hashes") or doc.get("definition_cones") or {}
        entries = doc.get("theorems") or doc.get("statements") or []
        if isinstance(entries, dict):
            # verify_statements.py requires theorem values to remain exact Lean type
            # strings. Read only evidence fields from the parallel name-keyed map;
            # it cannot override a pin's name, type or definition-cone hash.
            metadata = doc.get("theorem_metadata", {})
            if not isinstance(metadata, dict) or (metadata and not s.get("evidence_check")):
                v.add("3.1 invalid theorem metadata", f"{stmt_rel}: expected a theorem map with a registered evidence check")
                metadata = {}
            evidence = {"source_span", "witness", "examples", "mutation_kill"}
            pins = {k: {"name": k, **(val if isinstance(val, dict) else {})} for k, val in entries.items()}
            for name, fields in metadata.items():
                if name not in pins or not isinstance(fields, dict) or fields.keys() - evidence:
                    v.add("3.1 invalid theorem metadata", f"{stmt_rel}: unexpected metadata for {name}")
                    continue
                pins[name].update(fields)
            entries = pins.values()
        for e in entries:
            if not isinstance(e, dict):
                continue
            total_pinned += 1
            name = e.get("name") or e.get("theorem") or ""
            all_pinned_names.add(name)
            all_pinned_names.add(name.split(".")[-1])
            if not e.get("cone_sha256") and not e.get("def_cone_sha256") and not e.get("hash") and not cones.get(name):
                missing_cone += 1
            if not e.get("source_span") and not e.get("source"):
                missing_source += 1
            if not e.get("witness"):
                missing_witness += 1
            if not e.get("examples"):
                missing_examples += 1
            if not e.get("mutation_kill") and not e.get("mutation"):
                missing_mutation += 1

    if missing_source:
        v.add("3.2 theorem metadata: Source span", f"{missing_source}/{total_pinned} pinned theorems lack a resolved Source: span in ml-dsa/src or slh-dsa/src")
    if missing_witness:
        v.add("3.3 theorem metadata: concrete witness", f"{missing_witness}/{total_pinned} pinned theorems lack a concrete hypothesis witness")
    if missing_examples:
        v.add("3.4 theorem metadata: accept/reject examples", f"{missing_examples}/{total_pinned} pinned theorems lack accepting/rejecting examples")
    if missing_mutation:
        v.add("3.5 theorem metadata: mutation kill", f"{missing_mutation}/{total_pinned} pinned theorems lack a recorded subject-mutation kill")
    if missing_cone:
        v.add("3.6 theorem metadata: cone pin", f"{missing_cone}/{total_pinned} pinned theorems lack a cone hash")

    for req in REQUIRED_ML_DSA_THEOREMS:
        if not any(req in n for n in all_pinned_names):
            v.add("3.7 missing ML-DSA end-state theorem", f"{req} (for ML-DSA-44/65/87 on extracted shipping code)")

    for req in REQUIRED_SLH_DSA_THEOREMS:
        if not any(req in n for n in all_pinned_names):
            v.add("3.8 missing SLH-DSA end-state theorem", f"{req} (for SHAKE-128s + Tempo parameter sets on extracted shipping code)")


def main() -> int:
    v = ViolationLedger()
    check_one_source_one_body(v)
    check_spec_and_suites(v)
    check_theorems(v)

    if v.total == 0:
        print("PASS proofs/lint.py: 0 violations")
        return 0

    print(f"FAIL proofs/lint.py: {v.total} violation(s) across {len(v.by_cat)} categories\n")
    for cat in sorted(v.by_cat):
        items = v.by_cat[cat]
        print(f"## {cat} ({len(items)})")
        for item in items[:25]:
            print(f"  - {item}")
        if len(items) > 25:
            print(f"  ... and {len(items) - 25} more")
        print()
    return 1


if __name__ == "__main__":
    sys.exit(main())
