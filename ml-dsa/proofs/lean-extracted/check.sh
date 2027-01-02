#!/bin/sh
# Self-contained verification for ml-dsa/proofs/lean-extracted/:
# 1. Ensures pinned Aeneas + patches 0001..0032 are ready under ../.tools/aeneas.
# 2. Fails closed unless Charon+Aeneas are present and ../scripts/extract.sh --check exits 0.
# 3. Scans MlDsaExtracted for forbidden tokens (comment-stripped).
# 4. Builds MlDsaExtracted with lake build.
# 5. Runs Audit.lean and verifies every #print axioms line uses only standard Lean axioms.
# 6. Verifies exact theorem statement pinning via ../scripts/verify_statements.py.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

if [ ! -f ../.tools/aeneas/backends/lean/Aeneas/Std/Mono.lean ] \
   || [ ! -d ../.tools/aeneas/backends/lean/Aeneas/Std/CoreArch ]; then
  sh ../scripts/setup-aeneas-lean.sh
fi

CHARON_BIN="${CHARON:-../.tools/aeneas/charon/bin/charon}"
AENEAS_BIN="${AENEAS:-../.tools/aeneas/bin/aeneas}"
if [ ! -x "$CHARON_BIN" ] || [ ! -x "$AENEAS_BIN" ]; then
  echo "ERROR: Charon ($CHARON_BIN) or Aeneas ($AENEAS_BIN) not found; extraction drift check is mandatory." >&2
  exit 1
fi
echo "=== 0. Verifying extraction drift (../scripts/extract.sh --check) ==="
bash ../scripts/extract.sh --check

echo "=== 1. Scanning lean-extracted for forbidden tokens ==="
python3 -I - <<'PY'
import os, re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if src[i:i+2] == '/-':
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return ''.join(out)

FORBIDDEN = re.compile(
    r'\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC)\b|^\s*(private\s+)?(axiom|opaque)\s',
    re.M,
)
bad = []
for root in ['MlDsaExtracted', 'MlDsaExtracted.lean', 'Audit.lean']:
    paths = [root] if os.path.isfile(root) else [
        os.path.join(r, fn)
        for r, dirs, files in os.walk(root)
        for fn in sorted(files)
        if fn.endswith('.lean')
    ]
    for p in paths:
        src = strip_lean_comments(open(p, encoding='utf-8').read())
        if FORBIDDEN.search(src):
            bad.append(p)
if bad:
    sys.exit("ERROR: Found forbidden token in: " + ", ".join(bad))
print("OK: Zero forbidden tokens in lean-extracted.")
PY

echo "=== 2. Building MlDsaExtracted ==="
lake build

echo "=== 3. Running Audit.lean and auditing #print axioms ==="
audit_out=$(mktemp)
trap 'rm -f "$audit_out"' EXIT
lake env lean Audit.lean > "$audit_out" 2>&1
cat "$audit_out"

python3 -I - Audit.lean "$audit_out" <<'PY'
import re, sys

audit_src = open(sys.argv[1], encoding='utf-8').read()
expected = re.findall(r'^#print axioms\s+(\S+)', audit_src, re.M)
raw = open(sys.argv[2], encoding='utf-8').read()

if re.search(r'^[^\n]*\berror:', raw, re.M | re.I) or 'sorryAx' in raw:
    sys.exit("ERROR: Audit.lean reported an error or sorryAx")

# Join wrapped #print axioms lines into single logical entries.
joined = re.sub(r'\s*\n\s+', ' ', raw)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

seen = {}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", joined):
    seen[m.group(1)] = set()
for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", joined):
    axioms = {a.strip() for a in m.group(2).split(',') if a.strip()}
    bad = sorted(axioms - allowed)
    if bad:
        sys.exit(f"ERROR: {m.group(1)} uses disallowed axioms: {bad}")
    seen[m.group(1)] = axioms

missing = [t for t in expected if t not in seen]
if missing:
    sys.exit(f"ERROR: Missing audited theorems in Audit.lean output: {missing}")

print(f"PASS: lean-extracted ({len(expected)} theorems audited; only standard axioms).")
PY

echo "=== 4. Verifying exact theorem statement pinning (verify_statements.py) ==="
python3 -I -B - Audit.lean statements.json <<'PY'
import json, re, sys
audit_thms = re.findall(r'^#print axioms\s+(\S+)', open(sys.argv[1], encoding='utf-8').read(), re.M)
spec = json.loads(open(sys.argv[2], encoding='utf-8').read())
pinned = set(spec.get('theorems', spec).keys())
missing = [t for t in audit_thms if t not in pinned]
if missing:
    sys.exit(f"ERROR: statements.json missing theorems from Audit.lean: {missing}")
print(f"OK: statements.json covers all {len(audit_thms)} theorems in Audit.lean.")
PY
python3 -I -B ../scripts/verify_statements.py --project . --spec statements.json
