#!/usr/bin/env bash
# Self-contained gate for slh-dsa/proofs/lean-extracted (live RustCrypto slh-dsa
# Charon+Aeneas Lean 4 extraction and audited proofs).
#
# 1. Applies aeneas-patches/0001..0032*.patch to pinned Aeneas in ../.tools/aeneas (if needed);
# 1b. Fails closed unless Charon+Aeneas binaries are present and ../scripts/extract.sh --check exits 0;
# 2. Scans SlhDsaExtracted/ for forbidden tokens and kernel bypasses;
# 3. Builds SlhDsaExtracted with Lake (0 errors, 0 sorry warnings);
# 4. Audits #print axioms on all theorems in Audit.lean strictly within
#    {propext, Classical.choice, Quot.sound};
# 5. Verifies exact theorem statement pinning via ml-dsa/proofs/scripts/verify_statements.py.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOFS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

echo "== 1. Ensure patched Aeneas Lean library is present =="
if [ ! -d "$PROOFS_DIR/.tools/aeneas/backends/lean" ]; then
  "$PROOFS_DIR/scripts/setup-aeneas-lean.sh"
elif [ ! -L "$PROOFS_DIR/.tools/aeneas" ]; then
  "$PROOFS_DIR/scripts/setup-aeneas-lean.sh"
else
  echo "using existing .tools/aeneas ($(git -C "$PROOFS_DIR/.tools/aeneas" rev-parse --short HEAD))"
fi

cd "$SCRIPT_DIR"

CHARON_BIN="${CHARON:-$PROOFS_DIR/.tools/aeneas/charon/bin/charon}"
AENEAS_BIN="${AENEAS:-$PROOFS_DIR/.tools/aeneas/bin/aeneas}"
if [ ! -x "$CHARON_BIN" ] || [ ! -x "$AENEAS_BIN" ]; then
  echo "FAIL: Charon ($CHARON_BIN) or Aeneas ($AENEAS_BIN) not found; extraction drift check is mandatory." >&2
  exit 1
fi
echo "== 1b. Extraction drift check (../scripts/extract.sh --check) =="
bash "$PROOFS_DIR/scripts/extract.sh" --check

echo "== 2. Forbidden constructs & kernel-bypass ban =="
"$PROOFS_DIR/scripts/kernel-bypass-ban.sh" SlhDsaExtracted SlhDsaExtracted.lean Audit.lean
if grep -rnwE "sorry|sorryAx|admit|native_decide|bv_decide" SlhDsaExtracted SlhDsaExtracted.lean \
   || grep -rnE "^[[:space:]]*(private |protected |noncomputable )*(axiom|opaque) " SlhDsaExtracted SlhDsaExtracted.lean; then
  echo "FAIL: forbidden construct found in SlhDsaExtracted" >&2
  exit 1
fi

echo "== 3. lake build =="
build_log="$(mktemp)"
trap 'rm -f "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
if grep -q "declaration uses 'sorry'" "$build_log"; then
  echo "FAIL: sorry warning in build log" >&2
  exit 1
fi

echo "== 4. Axiom audit (Audit.lean) =="
ax_out="$(lake env lean Audit.lean 2>&1)"
echo "$ax_out"
python3 -I - Audit.lean "$ax_out" <<'PY'
import re, sys

audit_path, out = sys.argv[1], sys.argv[2]
allowed = {"propext", "Classical.choice", "Quot.sound"}

with open(audit_path, "r", encoding="utf-8") as f:
    expected = [
        m.group(1)
        for line in f
        for m in [re.match(r"^\s*#print\s+axioms\s+(\S+)", line)]
        if m
    ]

if not expected:
    sys.exit("FAIL: no #print axioms directives found in Audit.lean")

joined = []
for line in out.splitlines():
    if re.match(r"^'[^']+' (depends on axioms:|does not depend on any axioms)", line):
        joined.append(line)
    elif joined and not line.startswith("'") and line.strip():
        joined[-1] += " " + line.strip()
    elif line.strip():
        joined.append(line)

parsed = {}
for line in joined:
    m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
    if m:
        parsed[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        continue
    nm = re.match(r"^'([^']+)' does not depend on any axioms$", line)
    if nm:
        parsed[nm.group(1)] = set()
        continue
    if "depends on axioms" in line:
        sys.exit(f"FAIL: unparseable axiom line: {line}")

missing = [t for t in expected if t not in parsed]
bad = {t: sorted(parsed[t] - allowed) for t in expected if t in parsed and not (parsed[t] <= allowed)}
if missing or bad:
    sys.exit(f"FAIL: missing={missing}, disallowed={bad}")

print(f"PASS: all {len(expected)} extracted theorems use only propext, Classical.choice, Quot.sound")
PY

echo "== 5. Exact theorem statement pinning (verify_statements.py) =="
VERIFY_STMT="$PROOFS_DIR/../../ml-dsa/proofs/scripts/verify_statements.py"
python3 -I -B - Audit.lean statements.json <<'PY'
import json, re, sys
audit_thms = re.findall(r'^\s*#print\s+axioms\s+(\S+)', open(sys.argv[1], encoding='utf-8').read(), re.M)
spec = json.loads(open(sys.argv[2], encoding='utf-8').read())
pinned = set(spec.get('theorems', spec).keys())
missing = [t for t in audit_thms if t not in pinned]
if missing:
    sys.exit(f"FAIL: statements.json missing theorems from Audit.lean: {missing}")
print(f"OK: statements.json covers all {len(audit_thms)} theorems in Audit.lean.")
PY
python3 -I -B "$VERIFY_STMT" \
  --project . \
  --spec statements.json \
  --allow-axiom propext \
  --allow-axiom Classical.choice \
  --allow-axiom Quot.sound
