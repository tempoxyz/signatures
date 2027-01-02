#!/usr/bin/env python3
"""Unified fail-closed quality gate for all Lean 4 formal proof suites.

Single source of truth used identically locally and in .github/workflows/proofs.yml.

Usage:
    python3 -I -B proofs/gate.py --list
    python3 -I -B proofs/gate.py --suite <id>
    python3 -I -B proofs/gate.py --all
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = pathlib.Path(__file__).resolve().parent / "suites.json"
VERIFY_STATEMENTS = REPO_ROOT / "ml-dsa" / "proofs" / "scripts" / "verify_statements.py"

FORBIDDEN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|ofReduceNat|skipKernelTC|addDeclWithoutChecking|addDeclCore|trustCompiler|implemented_by|extern)\b"
    r"|^\s*(private\s+|protected\s+|noncomputable\s+)*(axiom|opaque)\s",
    re.M,
)


def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 line (-- ...) and nested block (/- ... -/) comments
    while respecting string literals ("..."), char literals ('...'), and
    guillemet-escaped identifiers («...») so a literal "/-" or "--" cannot
    mask subsequent tokens.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0:
            ch = src[i]
            # Double-quoted string literal
            if ch == '"':
                out.append(ch)
                i += 1
                while i < n:
                    c = src[i]
                    out.append(c)
                    i += 1
                    if c == "\\" and i < n:
                        out.append(src[i])
                        i += 1
                    elif c == '"':
                        break
                continue
            # Guillemet-escaped identifier «...»
            if ch == "«":
                out.append(ch)
                i += 1
                while i < n:
                    c = src[i]
                    out.append(c)
                    i += 1
                    if c == "»":
                        break
                continue
            # Char literal (only when not trailing an identifier like x')
            if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
                if i + 1 < n and src[i + 1] == "\\":
                    end = i + 2
                    while end < n and src[end] != "'" and src[end] != "\n" and end - i <= 12:
                        end += 1
                    if end < n and src[end] == "'":
                        out.append(src[i : end + 1])
                        i = end + 1
                        continue
                elif i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                    out.append(src[i : i + 3])
                    i += 3
                    continue
            if src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
                continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def run_cmd(cmd: list[str], cwd: pathlib.Path) -> None:
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", "").split(":"):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")
    print(f"+ ({cwd.relative_to(REPO_ROOT) if cwd != REPO_ROOT else '.'}) {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=cwd, env=env)
    if res.returncode != 0:
        raise SystemExit(f"FAIL: command exited {res.returncode}: {' '.join(cmd)}")


def check_forbidden(scan_paths: list[str]) -> None:
    files: list[pathlib.Path] = []
    for rel in scan_paths:
        p = REPO_ROOT / rel
        if p.is_file() and p.suffix == ".lean":
            files.append(p)
        elif p.is_dir():
            for dirpath, dirs, fns in os.walk(p):
                dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git"))
                for fn in sorted(fns):
                    if fn.endswith(".lean"):
                        files.append(pathlib.Path(dirpath) / fn)
    if not files:
        raise SystemExit(f"FAIL: no .lean files found under {scan_paths}")
    errors: list[str] = []
    for p in files:
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        m = FORBIDDEN_RE.search(cleaned)
        if m:
            errors.append(f"{p.relative_to(REPO_ROOT)}: {m.group(0).strip()!r}")
    if errors:
        for e in errors:
            print(f"ERROR: forbidden token: {e}", file=sys.stderr)
        raise SystemExit("FAIL: forbidden token audit")
    print(f"PASS forbidden-token audit: {len(files)} files clean", flush=True)


def check_janus_pin(pin: dict) -> None:
    janus_dir = REPO_ROOT / pin["dir"]
    patch_path = REPO_ROOT / pin["patch"]
    if not janus_dir.exists():
        raise SystemExit(f"FAIL: Janus directory missing: {janus_dir}")
    if not patch_path.is_file():
        raise SystemExit(f"FAIL: Janus patch missing: {patch_path}")
    actual_patch_sha = hashlib.sha256(patch_path.read_bytes()).hexdigest()
    if actual_patch_sha != pin["patch_sha256"]:
        raise SystemExit(
            f"FAIL: Janus patch SHA-256 mismatch: got {actual_patch_sha}, expected {pin['patch_sha256']}"
        )
    r_ancestor = subprocess.run(
        ["git", "-C", str(janus_dir), "merge-base", "--is-ancestor", pin["rev"], "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    if r_ancestor.returncode != 0:
        raise SystemExit(f"FAIL: Janus checkout is not based on pinned rev {pin['rev']}")
    r_diff = subprocess.run(
        ["git", "-C", str(janus_dir), "diff", pin["rev"]],
        capture_output=True,
        text=True,
        check=False,
    )
    if r_diff.returncode != 0 or r_diff.stdout != patch_path.read_text(encoding="utf-8"):
        raise SystemExit(
            f"FAIL: Janus diff against {pin['rev'][:12]} does not match pinned patch {pin['patch']} byte-for-byte"
        )
    print(f"PASS Janus pin: base {pin['rev'][:12]} + exact patch sha256={actual_patch_sha[:12]}", flush=True)


def verify_statements(suite: dict, allowed_axioms: list[str]) -> None:
    project = REPO_ROOT / suite["project"]
    spec = REPO_ROOT / suite["statements"]
    cmd = [
        sys.executable,
        "-I",
        "-B",
        str(VERIFY_STATEMENTS),
        "--project",
        str(project),
        "--spec",
        str(spec),
        "--require-cone-hashes",
    ]
    if suite.get("module"):
        cmd.extend(["--module", suite["module"]])
    for ax in allowed_axioms:
        cmd.extend(["--allow-axiom", ax])
    run_cmd(cmd, cwd=REPO_ROOT)


def run_suite(suite: dict, manifest: dict) -> None:
    print(f"\n========== SUITE: {suite['id']} ==========", flush=True)
    if suite.get("scope"):
        print(suite["scope"], flush=True)
    if suite.get("check_janus"):
        check_janus_pin(manifest["janus_pin"])
    check_forbidden(suite["scan_paths"])
    if suite.get("extract_check"):
        run_cmd(suite["extract_check"], cwd=REPO_ROOT)
    if suite.get("runner"):
        run_cmd(suite["runner"], cwd=REPO_ROOT)
    else:
        project = REPO_ROOT / suite["project"]
        targets = suite.get("lake_targets") or []
        run_cmd(["lake", "build", *targets], cwd=project)
    verify_statements(suite, manifest["allowed_axioms"])
    if suite.get("evidence_check"):
        run_cmd(suite["evidence_check"], cwd=REPO_ROOT)
    print(f"PASS SUITE: {suite['id']}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Unified Lean 4 formal proof quality gate")
    parser.add_argument("--list", action="store_true", help="List suite IDs in JSON")
    parser.add_argument("--suite", action="append", default=[], help="Suite ID to run (repeatable)")
    parser.add_argument("--all", action="store_true", help="Run all suites in manifest order")
    args = parser.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    by_id = {s["id"]: s for s in manifest["suites"]}

    if args.list:
        print(json.dumps([s["id"] for s in manifest["suites"]]))
        return

    selected = list(by_id.keys()) if args.all else args.suite
    if not selected:
        parser.error("specify --suite <id>, --all, or --list")
    for sid in selected:
        if sid not in by_id:
            raise SystemExit(f"ERROR: unknown suite {sid!r}; available: {sorted(by_id)}")

    for sid in selected:
        run_suite(by_id[sid], manifest)


if __name__ == "__main__":
    main()
