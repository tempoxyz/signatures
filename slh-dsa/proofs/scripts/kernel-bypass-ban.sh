#!/usr/bin/env bash
# Fail on any construct that lets a declaration into the environment without the kernel checking
# it, or that trusts compiled code in a proof: skipKernelTC, addDeclWithoutChecking / addDeclCore,
# ofReduceBool / ofReduceNat, implemented_by, extern, unsafe. Comments are stripped first using a
# string- and nesting-aware Lean scanner so quoted "/-" or "--" cannot mask subsequent code.
# usage: scripts/kernel-bypass-ban.sh <dir-or-file>...
set -euo pipefail
python3 - "$@" <<'PY'
import os
import re
import sys

BANNED = re.compile(
    r"skipKernelTC|addDeclWithoutChecking|addDeclCore|ofReduceBool|ofReduceNat"
    r"|implemented_by|@\[[^\]]*\bextern\b|attribute\s*\[[^\]]*\bextern\b|\bunsafe\b"
)

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        elif depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                depth += 1
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and i + 1 < n and src[i + 1] == "-":
                depth = 1
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

files = []
for arg in sys.argv[1:]:
    if os.path.isfile(arg):
        if arg.endswith(".lean"):
            files.append(arg)
    else:
        for dirpath, dirnames, filenames in os.walk(arg):
            dirnames[:] = sorted(d for d in dirnames if d != ".lake")
            for fn in sorted(filenames):
                if fn.endswith(".lean"):
                    files.append(os.path.join(dirpath, fn))
files.sort()

bad = []
for path in files:
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        cleaned = strip_lean_comments(f.read())
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if BANNED.search(line):
            bad.append(f"{path}:{lineno}: {line}")

if bad:
    print("FAIL: kernel bypass or trusted-compiler escape:")
    print("\n".join(bad))
    sys.exit(1)

print(f"kernel-bypass ban: {len(files)} files clean")
PY
