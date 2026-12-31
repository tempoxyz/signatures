#!/usr/bin/env python3
"""Re-check the zero-dependency Lean proof suites with independent kernel checkers.

Two checkers are supported, each run over the full import closure of the
suite's root module (the suite's own modules, `Spec`, and Lean's `Init`):

* ``leanchecker --fresh ROOT`` (ships with the Lean toolchain): replays every
  constant of the closure into an empty environment with Lean's C++ kernel.
* ``con-ron --olean --search-path=DIRS -- ROOT`` (leanprover/con-ron, pinned
  below): an external Lean kernel checker written in Rust, a port of
  con-leche, reading the ``.olean`` files directly.  The argument list is
  exactly the one con-ron's ``main_oleans`` theorem is stated for: verified
  mode, no ``--allow-axioms`` (non-standard axioms are declined), no
  ``--constant`` filter, no ``--olean-version`` override.

In addition, every theorem pinned in the suite's ``statements.json`` must be
present in the checked closure and be a ``theorem`` declaration:

* a Lean-side lookup (``lake env lean --run``) confirms each pinned name is a
  ``theorem`` in the environment imported from ROOT, and
* with con-ron, a second run with ``--constant=NAME`` for every pinned name
  confirms con-ron itself finds and re-checks each of them (a name missing
  from the closure exits 3).

Statement text, definition-cone hashes and the axiom allow-list are checked by
``ml-dsa/proofs/scripts/verify_statements.py`` (run from ``proofs/gate.py``);
this script adds independent kernel re-checking on top of that.

con-ron is fetched at the pinned commit and built with ``cargo build
--release --locked`` into a work directory (``--work-dir``, default
``$CON_RON_WORK_DIR`` or ``<tmp>/con-ron-<rev12>``), unless ``--con-ron-bin``
points at an already-built binary.

Usage:
    python3 -I -B proofs/verify_second_kernel.py --list
    python3 -I -B proofs/verify_second_kernel.py --suite spec --checker both
    python3 -I -B proofs/verify_second_kernel.py --all --checker con-ron
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from typing import NoReturn

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_PATH = pathlib.Path(__file__).resolve().parent / "suites.json"

CON_RON_REPO = "https://github.com/leanprover/con-ron"
CON_RON_REV = "20a52eab22c5addb379ae7371a95243bcca929c3"

# Suites whose Lean projects have no external Lake dependencies (``needs: []``
# in suites.json).  Only these are supported here.
SUPPORTED_SUITES = (
    "spec",
    "ml-dsa-gate-a",
    "slh-dsa-gate-a",
    "ml-dsa-gate-b",
    "slh-dsa-gate-b",
)

_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_ACCEPT_RE = re.compile(r"con-ron: accepted \d+ declarations \(--verified\)")


def log(msg: str) -> None:
    print(msg, flush=True)


def fail(msg: str) -> NoReturn:
    raise SystemExit(f"FAIL: {msg}")


def lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if elan_bin not in env.get("PATH", "").split(":"):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")
    return env


def run(cmd: list[str], cwd: pathlib.Path, env: dict[str, str] | None = None,
        capture: bool = False) -> subprocess.CompletedProcess:
    try:
        shown = cwd.relative_to(REPO_ROOT)
    except ValueError:
        shown = cwd
    log(f"+ ({shown}) {' '.join(cmd)}")
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env if env is not None else lean_env(),
        text=True,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
        check=False,
    )


# --------------------------------------------------------------------------
# Suites
# --------------------------------------------------------------------------


def load_suites() -> dict[str, dict]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    by_id = {s["id"]: s for s in manifest["suites"]}
    for sid in SUPPORTED_SUITES:
        suite = by_id.get(sid)
        if suite is None:
            fail(f"suite {sid!r} missing from {MANIFEST_PATH.name}")
        if suite.get("needs"):
            fail(f"suite {sid!r} has external dependencies {suite['needs']}; not supported")
        if not suite.get("module"):
            fail(f"suite {sid!r} has no root 'module' in {MANIFEST_PATH.name}")
    return {sid: by_id[sid] for sid in SUPPORTED_SUITES}


def pinned_theorems(suite: dict) -> list[str]:
    raw = json.loads((REPO_ROOT / suite["statements"]).read_text(encoding="utf-8"))
    theorems = raw.get("theorems") if isinstance(raw, dict) else None
    if not isinstance(theorems, dict) or not theorems:
        fail(f"{suite['statements']}: no pinned theorems")
    names = list(theorems)
    bad = [n for n in names if not _NAME_RE.match(n)]
    if bad:
        fail(f"{suite['statements']}: unsupported theorem names {bad}")
    return names


def lean_path(project: pathlib.Path) -> str:
    res = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, capture=True)
    out = res.stdout.strip()
    if res.returncode != 0 or not out:
        fail(f"could not read LEAN_PATH in {project}:\n{res.stdout}")
    return out.splitlines()[-1]


# --------------------------------------------------------------------------
# Pinned-theorem presence (Lean-side lookup in the closure of the root)
# --------------------------------------------------------------------------

_PRESENCE_TEMPLATE = """\
import Lean
open Lean

def rootModule : Name := `{root}

def pinned : Array String := #[
{names}
]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{{ module := rootModule }}] {{}} fun env => do
    let mut bad : Nat := 0
    for s in pinned do
      match env.find? s.toName with
      | some (.thmInfo _) => pure ()
      | some _ =>
        IO.eprintln s!"not a theorem: {{s}}"
        bad := bad + 1
      | none =>
        IO.eprintln s!"missing from the closure of {{rootModule}}: {{s}}"
        bad := bad + 1
    if bad == 0 then
      IO.println s!"all {{pinned.size}} pinned theorems are theorems in the closure of {{rootModule}}"
    return (if bad == 0 then 0 else 1)
"""


def check_presence(suite: dict, names: list[str]) -> None:
    project = REPO_ROOT / suite["project"]
    src = _PRESENCE_TEMPLATE.format(
        root=suite["module"],
        names=",\n".join("  " + json.dumps(n) for n in names),
    )
    with tempfile.TemporaryDirectory(prefix="verify-second-kernel-") as td:
        f = pathlib.Path(td) / "PinnedPresence.lean"
        f.write_text(src, encoding="utf-8")
        res = run(["lake", "env", "lean", "--run", str(f)], cwd=project, capture=True)
    sys.stdout.write(res.stdout)
    if res.returncode != 0:
        fail(f"{suite['id']}: pinned theorem presence check exited {res.returncode}")


# --------------------------------------------------------------------------
# Checkers
# --------------------------------------------------------------------------


def run_leanchecker(suite: dict) -> float:
    project = REPO_ROOT / suite["project"]
    t0 = time.monotonic()
    res = run(["lake", "env", "leanchecker", "--fresh", suite["module"]], cwd=project)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        fail(f"{suite['id']}: leanchecker --fresh exited {res.returncode}")
    log(f"PASS leanchecker --fresh {suite['module']} ({dt:.1f}s)")
    return dt


def ensure_con_ron(work_dir: pathlib.Path) -> pathlib.Path:
    src = work_dir / "src"
    target = work_dir / "target"
    env = os.environ.copy()
    if not (src / ".git").is_dir():
        src.mkdir(parents=True, exist_ok=True)
        for cmd in (
            ["git", "init", "-q"],
            ["git", "remote", "add", "origin", CON_RON_REPO],
            ["git", "fetch", "-q", "--depth", "1", "origin", CON_RON_REV],
            ["git", "-c", "advice.detachedHead=false", "checkout", "-q", "FETCH_HEAD"],
        ):
            if run(cmd, cwd=src, env=env).returncode != 0:
                fail(f"could not fetch con-ron {CON_RON_REV}")
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=src, capture_output=True,
                          text=True, check=False).stdout.strip()
    if head != CON_RON_REV:
        fail(f"con-ron checkout at {head or '?'}, expected pinned {CON_RON_REV}")
    dirty = subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=src,
                           capture_output=True, text=True, check=False).stdout.strip()
    if dirty:
        fail(f"con-ron checkout {src} has local modifications:\n{dirty}")
    env["CARGO_TARGET_DIR"] = str(target)
    if run(["cargo", "build", "--release", "--locked", "--bin", "con-ron"], cwd=src,
           env=env).returncode != 0:
        fail("cargo build of con-ron failed")
    binary = target / "release" / "con-ron"
    if not binary.is_file():
        fail(f"con-ron binary not found at {binary}")
    log(f"con-ron {CON_RON_REV} built at {binary}")
    return binary


def run_con_ron(suite: dict, binary: pathlib.Path, names: list[str]) -> float:
    project = REPO_ROOT / suite["project"]
    search_path = lean_path(project)
    root = suite["module"]

    # 1. The whole closure, with exactly main_oleans' argument shape.
    t0 = time.monotonic()
    res = run([str(binary), "--olean", f"--search-path={search_path}", "--", root],
              cwd=project, capture=True)
    dt = time.monotonic() - t0
    sys.stdout.write(res.stdout)
    lines = res.stdout.strip().splitlines()
    if res.returncode != 0 or not lines or not _ACCEPT_RE.fullmatch(lines[-1]):
        fail(f"{suite['id']}: con-ron exited {res.returncode} on the closure of {root}")
    log(f"PASS con-ron --olean {root} ({dt:.1f}s)")

    # 2. Every pinned theorem by name: con-ron must find each one in the closure.
    res = run([str(binary), "--olean", f"--search-path={search_path}",
               *[f"--constant={n}" for n in names], "--", root],
              cwd=project, capture=True)
    sys.stdout.write(res.stdout)
    lines = res.stdout.strip().splitlines()
    if res.returncode != 0 or not lines or not _ACCEPT_RE.fullmatch(lines[-1]):
        fail(f"{suite['id']}: con-ron --constant run over {len(names)} pinned theorems "
             f"exited {res.returncode}")
    log(f"PASS con-ron found and re-checked all {len(names)} pinned theorems")
    return dt


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--list", action="store_true", help="list supported suite IDs")
    parser.add_argument("--suite", action="append", default=[], help="suite ID (repeatable)")
    parser.add_argument("--all", action="store_true", help="every supported suite")
    parser.add_argument("--checker", choices=["leanchecker", "con-ron", "both"], default="both")
    parser.add_argument("--no-build", action="store_true",
                        help="skip lake build (the .olean files must already be built)")
    parser.add_argument("--con-ron-bin", type=pathlib.Path,
                        help=f"use this con-ron binary (built from {CON_RON_REV[:12]})")
    parser.add_argument("--work-dir", type=pathlib.Path,
                        default=pathlib.Path(os.environ.get(
                            "CON_RON_WORK_DIR",
                            str(pathlib.Path(tempfile.gettempdir()) / f"con-ron-{CON_RON_REV[:12]}"))),
                        help="where to fetch and build con-ron (default: $CON_RON_WORK_DIR "
                             "or <tmp>/con-ron-<rev12>)")
    parser.add_argument("--summary-json", type=pathlib.Path,
                        help="write per-suite timings and verdicts to this file")
    args = parser.parse_args()

    suites = load_suites()
    if args.list:
        print(json.dumps(list(suites)))
        return
    selected = list(suites) if args.all else args.suite
    if not selected:
        parser.error("specify --suite <id>, --all, or --list")
    for sid in selected:
        if sid not in suites:
            parser.error(f"unsupported suite {sid!r}; supported: {list(suites)}")

    use_lc = args.checker in ("leanchecker", "both")
    use_cr = args.checker in ("con-ron", "both")
    binary: pathlib.Path | None = None
    if use_cr:
        binary = args.con_ron_bin.resolve() if args.con_ron_bin else ensure_con_ron(args.work_dir)
        if not binary.is_file():
            fail(f"con-ron binary {binary} not found")

    summary: dict = {"con_ron_rev": CON_RON_REV if use_cr else None, "suites": {}}
    for sid in selected:
        suite = suites[sid]
        project = REPO_ROOT / suite["project"]
        log(f"\n========== {sid} (root {suite['module']}) ==========")
        names = pinned_theorems(suite)
        if not args.no_build:
            if run(["lake", "build", *suite.get("lake_targets", [])], cwd=project).returncode != 0:
                fail(f"{sid}: lake build failed")
        check_presence(suite, names)
        entry: dict = {"root": suite["module"], "pinned_theorems": len(names)}
        if use_lc:
            entry["leanchecker_fresh_s"] = round(run_leanchecker(suite), 1)
        if use_cr:
            assert binary is not None
            entry["con_ron_s"] = round(run_con_ron(suite, binary, names), 1)
        summary["suites"][sid] = entry
        log(f"PASS {sid}")

    log("\nsuite            pinned  leanchecker --fresh  con-ron")
    for sid, e in summary["suites"].items():
        lc = f"{e['leanchecker_fresh_s']:.1f}s" if "leanchecker_fresh_s" in e else "-"
        cr = f"{e['con_ron_s']:.1f}s" if "con_ron_s" in e else "-"
        log(f"{sid:<16} {e['pinned_theorems']:>6}  {lc:>19}  {cr:>7}")
    if args.summary_json:
        args.summary_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
