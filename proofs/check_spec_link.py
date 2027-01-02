#!/usr/bin/env python3
"""Automated statement-link and hygiene checker for the shared zero-dependency proofs/Spec/ package.

Verifies (fail-closed):
  1. proofs/Spec/ contains all required FIPS 202/204/205 specification & KAT modules.
  2. proofs/Spec/ has zero forbidden proof tokens, axioms, opaques, compiler overrides,
     or unsafe/partial definitions.
  3. proofs/Spec/ has zero external Lake dependencies (no [[require]] in lakefile.toml,
     no packages in lake-manifest.json, no external packagesDir).
  4. proofs/Spec/lean-toolchain matches ml-dsa/proofs/lean/lean-toolchain, and every suite
     that requires the shared Spec package pins the identical lean-toolchain.
  5. proofs/Spec/statements.json pins theorems with complete SHA-256 cone hashes.
  6. Every proof suite in the repository configured to import the shared Spec package
     (via [[require]] or lake-manifest.json) resolves to the exact same canonical
     proofs/Spec/ directory (no forked/divergent copies or external URLs).
     With --strict-legacy, also fails on any legacy local [[lean_lib]] name = "Spec".

Usage:
    python3 -I -B proofs/check_spec_link.py
    python3 -I -B proofs/check_spec_link.py --strict-legacy
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import sys
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC_DIR = (REPO_ROOT / "proofs" / "Spec").resolve()
MLDSA_TOOLCHAIN = REPO_ROOT / "ml-dsa" / "proofs" / "lean" / "lean-toolchain"

REQUIRED_MODULES = [
    "Spec.lean",
    "Spec/Keccak.lean",
    "Spec/Ntt.lean",
    "Spec/Rounding.lean",
    "Spec/Fips204.lean",
    "Spec/Fips205.lean",
    "Spec/Kats.lean",
]

FORBIDDEN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|ofReduceNat|skipKernelTC|addDeclWithoutChecking|addDeclCore|trustCompiler)\b"
    r"|@\[[^\]]*\b(implemented_by|extern|export|csimp)\b[^\]]*\]"
    r"|\b(implemented_by|extern)\b"
    r"|^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:axiom|opaque|unsafe|partial|builtin_initialize|initialize)\b",
    re.M,
)

SKIP_DIRS = {".lake", ".git", ".tools", "target", "thirdparty", "node_modules"}
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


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


def check_spec_structure(errors: list[str]) -> list[pathlib.Path]:
    if not SPEC_DIR.is_dir():
        errors.append(f"Shared Spec package directory missing: {SPEC_DIR}")
        return []

    for rel in ["lakefile.toml", "lean-toolchain", "statements.json", *REQUIRED_MODULES]:
        p = SPEC_DIR / rel
        if not p.is_file() or p.stat().st_size == 0:
            errors.append(f"Required proofs/Spec file missing or empty: proofs/Spec/{rel}")

    lean_files: list[pathlib.Path] = []
    for dirpath, dirs, files in os.walk(SPEC_DIR):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(files):
            if fn.endswith(".lean"):
                lean_files.append(pathlib.Path(dirpath) / fn)

    if not lean_files:
        errors.append("No .lean files found under proofs/Spec/")

    return lean_files


def check_forbidden_tokens(lean_files: list[pathlib.Path], errors: list[str]) -> None:
    for p in lean_files:
        cleaned = strip_lean_comments(p.read_text(encoding="utf-8"))
        for m in FORBIDDEN_RE.finditer(cleaned):
            rel = p.relative_to(REPO_ROOT).as_posix()
            errors.append(f"Forbidden token in {rel}: {m.group(0).strip()!r}")


def check_zero_external_deps(errors: list[str]) -> None:
    lakefile = SPEC_DIR / "lakefile.toml"
    if not lakefile.is_file():
        return
    try:
        cfg = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Failed to parse proofs/Spec/lakefile.toml: {exc}")
        return

    requires = cfg.get("require", [])
    if requires:
        errors.append(
            f"proofs/Spec/lakefile.toml must have zero external Lake dependencies, found [[require]]: {requires!r}"
        )

    if "packagesDir" in cfg:
        errors.append(
            f"proofs/Spec/lakefile.toml must not reference external packagesDir: {cfg['packagesDir']!r}"
        )

    libs = cfg.get("lean_lib", [])
    lib_names = [lib.get("name") for lib in libs if isinstance(lib, dict)]
    if "Spec" not in lib_names:
        errors.append("proofs/Spec/lakefile.toml must declare [[lean_lib]] name = 'Spec'")

    manifest = SPEC_DIR / "lake-manifest.json"
    if manifest.is_file():
        try:
            mdata = json.loads(manifest.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"Failed to parse proofs/Spec/lake-manifest.json: {exc}")
            return
        pkgs = mdata.get("packages", [])
        if pkgs:
            errors.append(
                f"proofs/Spec/lake-manifest.json must have zero external packages, found: {pkgs!r}"
            )


def check_toolchain(errors: list[str]) -> None:
    spec_tc = SPEC_DIR / "lean-toolchain"
    if not spec_tc.is_file():
        errors.append("proofs/Spec/lean-toolchain missing")
        return
    actual = spec_tc.read_text(encoding="utf-8").strip()
    if not actual:
        errors.append("proofs/Spec/lean-toolchain is empty")
        return
    if MLDSA_TOOLCHAIN.is_file():
        expected = MLDSA_TOOLCHAIN.read_text(encoding="utf-8").strip()
        if actual != expected:
            errors.append(
                f"proofs/Spec/lean-toolchain ({actual!r}) does not match "
                f"ml-dsa/proofs/lean/lean-toolchain ({expected!r})"
            )


def check_linked_suite_toolchains(linked_suites: list[str], errors: list[str]) -> None:
    """Every suite that requires the shared Spec package must pin the identical toolchain."""
    spec_tc = SPEC_DIR / "lean-toolchain"
    if not spec_tc.is_file():
        return
    expected = spec_tc.read_text(encoding="utf-8").strip()
    for rel_proj in linked_suites:
        tc = REPO_ROOT / rel_proj / "lean-toolchain"
        if not tc.is_file():
            errors.append(
                f"{rel_proj} requires proofs/Spec but has no lean-toolchain "
                f"(expected {expected!r})"
            )
            continue
        actual = tc.read_text(encoding="utf-8").strip()
        if actual != expected:
            errors.append(
                f"{rel_proj}/lean-toolchain ({actual!r}) does not match "
                f"proofs/Spec/lean-toolchain ({expected!r})"
            )


def check_statements_json(errors: list[str]) -> int:
    st_path = SPEC_DIR / "statements.json"
    if not st_path.is_file():
        return 0
    try:
        data = json.loads(st_path.read_text(encoding="utf-8"))
    except Exception as exc:
        errors.append(f"Failed to parse proofs/Spec/statements.json: {exc}")
        return 0

    theorems = data.get("theorems")
    if not isinstance(theorems, dict) or not theorems:
        errors.append("proofs/Spec/statements.json must define a non-empty 'theorems' object")
        return 0

    cone_hashes = data.get("cone_hashes")
    if not isinstance(cone_hashes, dict):
        errors.append("proofs/Spec/statements.json missing 'cone_hashes' object")
        return len(theorems)

    for thm in theorems:
        h = cone_hashes.get(thm)
        if not isinstance(h, str) or not HEX64_RE.match(h):
            errors.append(f"proofs/Spec/statements.json missing/invalid SHA-256 cone hash for {thm!r}")

    return len(theorems)


def discover_lakefiles() -> list[pathlib.Path]:
    found: list[pathlib.Path] = []
    for dirpath, dirs, files in os.walk(REPO_ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        if "lakefile.toml" in files:
            found.append(pathlib.Path(dirpath) / "lakefile.toml")
    return sorted(found)


def check_suite_spec_links(errors: list[str], strict_legacy: bool) -> tuple[list[str], list[str]]:
    linked_suites: list[str] = []
    legacy_local_specs: list[str] = []

    for lf in discover_lakefiles():
        proj_dir = lf.parent.resolve()
        if proj_dir == SPEC_DIR:
            continue

        rel_proj = proj_dir.relative_to(REPO_ROOT).as_posix()
        try:
            cfg = tomllib.loads(lf.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"Failed to parse {rel_proj}/lakefile.toml: {exc}")
            continue

        # 1. Check [[require]] dependencies targeting Spec
        for req in cfg.get("require", []):
            if not isinstance(req, dict):
                continue
            rname = str(req.get("name", ""))
            rpath = req.get("path")
            points_to_spec_name = rname.lower() == "spec"
            points_to_spec_path = (
                isinstance(rpath, str) and pathlib.Path(rpath).name.lower() == "spec"
            )
            if points_to_spec_name or points_to_spec_path:
                if not isinstance(rpath, str):
                    errors.append(
                        f"{rel_proj}/lakefile.toml requires Spec without local path (got {req!r}); "
                        f"must resolve to proofs/Spec"
                    )
                    continue
                resolved = (proj_dir / rpath).resolve()
                if resolved != SPEC_DIR:
                    errors.append(
                        f"{rel_proj}/lakefile.toml Spec requirement resolves to {resolved}, "
                        f"expected canonical {SPEC_DIR}"
                    )
                else:
                    linked_suites.append(rel_proj)

        # 2. Check sibling lake-manifest.json for any Spec package resolution
        manifest_path = proj_dir / "lake-manifest.json"
        if manifest_path.is_file():
            try:
                mdata = json.loads(manifest_path.read_text(encoding="utf-8"))
            except Exception as exc:
                errors.append(f"Failed to parse {rel_proj}/lake-manifest.json: {exc}")
                mdata = {}
            for pkg in mdata.get("packages", []):
                if not isinstance(pkg, dict):
                    continue
                pname = str(pkg.get("name", ""))
                if pname.lower() == "spec":
                    if pkg.get("type") != "path" or not isinstance(pkg.get("dir"), str):
                        errors.append(
                            f"{rel_proj}/lake-manifest.json Spec entry is not a local path: {pkg!r}"
                        )
                        continue
                    resolved = (proj_dir / pkg["dir"]).resolve()
                    if resolved != SPEC_DIR:
                        errors.append(
                            f"{rel_proj}/lake-manifest.json Spec entry resolves to {resolved}, "
                            f"expected canonical {SPEC_DIR}"
                        )
                    elif rel_proj not in linked_suites:
                        linked_suites.append(rel_proj)

        # 3. Check [[lean_lib]] name = "Spec" declarations
        for lib in cfg.get("lean_lib", []):
            if not isinstance(lib, dict) or lib.get("name") != "Spec":
                continue
            src_dir = lib.get("srcDir")
            target = (proj_dir / src_dir).resolve() if isinstance(src_dir, str) else proj_dir
            if target == SPEC_DIR:
                if rel_proj not in linked_suites:
                    linked_suites.append(rel_proj)
            else:
                legacy_local_specs.append(f"{rel_proj} -> {target.relative_to(REPO_ROOT).as_posix()}")
                if strict_legacy:
                    errors.append(
                        f"{rel_proj}/lakefile.toml defines non-canonical [[lean_lib]] Spec at "
                        f"{target.relative_to(REPO_ROOT).as_posix()} (expected proofs/Spec)"
                    )

    return linked_suites, legacy_local_specs


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify proofs/Spec/ hygiene, zero external Lake deps, and suite Spec linkage."
    )
    parser.add_argument(
        "--strict-legacy",
        action="store_true",
        help="Also fail if any legacy suite still defines a local [[lean_lib]] Spec outside proofs/Spec/",
    )
    args = parser.parse_args()

    errors: list[str] = []
    lean_files = check_spec_structure(errors)
    check_forbidden_tokens(lean_files, errors)
    check_zero_external_deps(errors)
    check_toolchain(errors)
    theorem_count = check_statements_json(errors)
    linked_suites, legacy_local_specs = check_suite_spec_links(errors, strict_legacy=args.strict_legacy)
    check_linked_suite_toolchains(linked_suites, errors)

    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        print(f"FAIL: check_spec_link found {len(errors)} error(s).", file=sys.stderr)
        return 1

    print(f"PASS proofs/Spec/ structure & forbidden-token audit: {len(lean_files)} .lean files clean")
    print(
        "PASS proofs/Spec/ zero external Lake dependencies & toolchain match "
        f"({len(linked_suites)} Spec-linked suite toolchain(s) identical)"
    )
    print(f"PASS proofs/Spec/ statements.json: {theorem_count} pinned theorem(s) with SHA-256 cone hashes")
    print(
        f"PASS suite Spec package link check: {len(linked_suites)} suite(s) linked to proofs/Spec"
        + (f" ({len(legacy_local_specs)} legacy local Spec lib(s) noted)" if legacy_local_specs else "")
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
