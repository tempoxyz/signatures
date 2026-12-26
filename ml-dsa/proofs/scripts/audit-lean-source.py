#!/usr/bin/env python3
"""Static Lean 4 proof-hygiene auditor for ml-dsa/proofs/lean.

Checks (after stripping nested /- ... -/ and -- comments):
1. Zero forbidden proof tokens: sorry, sorryAx, admit, native_decide, bv_decide,
   ofReduceBool, skipKernelTC, custom axiom/opaque.
2. Zero compiler-override attributes or unsafe definitions: implemented_by,
   extern, export, csimp, initialize, builtin_initialize, unsafe.
3. Import boundary discipline:
   - Spec/ and Spec.lean must not import MlDsa or Ct (specs stay proof-free).
   - Ct/Model.lean must not import Ct.Theorems.
"""
import os
import re
import sys


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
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


FORBIDDEN_PROOF = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC)\b"
    r"|^\s*(private\s+)?(axiom|opaque)\s",
    re.M,
)

FORBIDDEN_OVERRIDES = re.compile(
    r"@\[[^\]]*\b(implemented_by|extern|export|csimp)\b[^\]]*\]"
    r"|^\s*(private\s+|protected\s+)?(unsafe\s+|builtin_initialize\b|initialize\b)",
    re.M,
)

IMPORT_LINE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)


def audit_tree(lean_root: str) -> list[str]:
    errors: list[str] = []
    roots = ["Spec", "Spec.lean", "MlDsa", "MlDsa.lean", "Ct", "Ct.lean"]
    paths: list[str] = []
    for r in roots:
        full = os.path.join(lean_root, r)
        if os.path.isfile(full):
            paths.append(full)
        elif os.path.isdir(full):
            for dirpath, dirs, files in os.walk(full):
                dirs[:] = [d for d in dirs if d not in (".lake", ".git")]
                for fn in sorted(files):
                    if fn.endswith(".lean"):
                        paths.append(os.path.join(dirpath, fn))

    for p in paths:
        rel = os.path.relpath(p, lean_root).replace(os.sep, "/")
        raw = open(p, encoding="utf-8").read()
        src = strip_lean_comments(raw)

        m = FORBIDDEN_PROOF.search(src)
        if m:
            errors.append(f"{rel}: forbidden proof token / axiom: {m.group(0).strip()!r}")

        m2 = FORBIDDEN_OVERRIDES.search(src)
        if m2:
            errors.append(f"{rel}: forbidden compiler override / unsafe: {m2.group(0).strip()!r}")

        imports = IMPORT_LINE.findall(src)
        if rel == "Spec.lean" or rel.startswith("Spec/"):
            for imp in imports:
                if imp == "MlDsa" or imp.startswith("MlDsa.") or imp == "Ct" or imp.startswith("Ct."):
                    errors.append(f"{rel}: import boundary violation (Spec cannot import {imp})")
        if rel == "Ct/Model.lean":
            for imp in imports:
                if imp == "Ct.Theorems" or imp.startswith("Ct.Theorems."):
                    errors.append(f"{rel}: import boundary violation (Ct/Model cannot import {imp})")

    return errors


def main() -> int:
    lean_root = sys.argv[1] if len(sys.argv) > 1 else "lean"
    errs = audit_tree(lean_root)
    if errs:
        for e in errs:
            print("ERROR:", e, file=sys.stderr)
        return 1
    print(f"OK: {lean_root} passed forbidden-token, compiler-override, and import-boundary checks.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
