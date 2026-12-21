#!/usr/bin/env bash
# Self-contained verification gate for slh-dsa-aker/proofs (Charon + Aeneas Lean 4 extraction
# and refinement theorems directly on extracted slh-dsa-aker-core source code).
#
# 1. Ensures patched Aeneas Lean library is present via slh-dsa/proofs/scripts/setup-aeneas-lean.sh;
# 2. Verifies fresh Charon + Aeneas extraction matches checked-in AkerExtracted/{Types,Funs}.lean
#    (fails closed when CI=true if CHARON or AENEAS is unavailable);
# 3. Verifies kernel-bypass ban and forbidden tokens (sorry, sorryAx, admit, native_decide,
#    bv_decide, axiom, opaque);
# 4. Builds AkerExtracted with Lake (0 errors, 0 sorry warnings);
# 5. Audits #print axioms on all headline theorems in Audit.lean strictly within
#    {propext, Classical.choice, Quot.sound}.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$SCRIPT_DIR/lean"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
SLH_PROOFS_DIR="$REPO_ROOT/slh-dsa/proofs"
export PATH="$HOME/.elan/bin:$PATH"

CHARON="${CHARON:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/bin/aeneas}"

echo "== 1. Ensure patched Aeneas Lean library is present =="
if [ ! -d "$SLH_PROOFS_DIR/.tools/aeneas/backends/lean" ]; then
  "$SLH_PROOFS_DIR/scripts/setup-aeneas-lean.sh"
elif [ ! -L "$SLH_PROOFS_DIR/.tools/aeneas" ]; then
  "$SLH_PROOFS_DIR/scripts/setup-aeneas-lean.sh"
else
  echo "using existing slh-dsa/proofs/.tools/aeneas ($(git -C "$SLH_PROOFS_DIR/.tools/aeneas" rev-parse --short HEAD))"
fi

echo "== 2. Verify fresh Charon + Aeneas extraction matches checked-in Lean =="
if [ -x "$CHARON" ] && [ -x "$AENEAS" ]; then
  CHARON="$CHARON" AENEAS="$AENEAS" "$SCRIPT_DIR/extract.sh" --check
elif [ "${CI:-}" = "true" ]; then
  echo "FAIL: CI=true requires executable CHARON ($CHARON) and AENEAS ($AENEAS)" >&2
  exit 1
else
  echo "WARN: CHARON ($CHARON) or AENEAS ($AENEAS) not found; skipping extraction check (set CI=true to fail closed)" >&2
fi

cd "$LEAN_DIR"

echo "== 3. Forbidden constructs & kernel-bypass ban =="
"$SLH_PROOFS_DIR/scripts/kernel-bypass-ban.sh" AkerExtracted AkerExtracted.lean Audit.lean
if grep -rnwE "sorry|sorryAx|admit|native_decide|bv_decide" AkerExtracted AkerExtracted.lean Audit.lean \
   || grep -rnE "^[[:space:]]*(private |protected |noncomputable )*(axiom|opaque) " AkerExtracted AkerExtracted.lean Audit.lean; then
  echo "FAIL: forbidden construct found in AkerExtracted" >&2
  exit 1
fi

echo "== 4. lake build =="
build_log="$(mktemp)"
trap 'rm -f "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
if grep -q "declaration uses 'sorry'" "$build_log"; then
  echo "FAIL: sorry warning in build log" >&2
  exit 1
fi

echo "== 5. Axiom audit (Audit.lean) =="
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
