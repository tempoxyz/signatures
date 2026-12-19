#!/usr/bin/env bash
# Verification gate for ml-dsa-pebble/proofs:
# 1. Ensure shared patched Aeneas Lean library is present (via slh-dsa/proofs/scripts/setup-aeneas-lean.sh)
# 2. Fresh Charon + Aeneas extraction diff check when CHARON and AENEAS binaries are installed (mandatory in CI)
# 3. Kernel-bypass ban (shared slh-dsa/proofs/scripts/kernel-bypass-ban.sh) & forbidden construct scan
# 4. lake build on PebbleExtracted (Types, Funs, Spec, Proofs) with zero sorry warnings
# 5. #print axioms audit on every headline theorem strictly within {propext, Classical.choice, Quot.sound}
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
SHARED_PROOFS="$REPO_ROOT/slh-dsa/proofs"
AENEAS_LEAN_DIR="$SHARED_PROOFS/.tools/aeneas/backends/lean"
export PATH="$HOME/.elan/bin:$PATH"

echo "== 1. Ensure patched Aeneas Lean library is present =="
if [ ! -d "$AENEAS_LEAN_DIR" ]; then
  "$SHARED_PROOFS/scripts/setup-aeneas-lean.sh"
fi

cd "$SCRIPT_DIR"

CHARON="${CHARON:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/bin/aeneas}"
if [ -x "$CHARON" ] && [ -x "$AENEAS" ]; then
  echo "== 2. Verify Charon + Aeneas extraction matches core/ byte-for-byte =="
  CHARON="$CHARON" AENEAS="$AENEAS" ./extract.sh --check
elif [ "${CI:-}" = "true" ]; then
  echo "FAIL: CHARON ($CHARON) or AENEAS ($AENEAS) binary missing in CI; refusing to skip extraction diff check." >&2
  exit 1
else
  echo "== 2. Skipping Charon + Aeneas extraction diff check (CHARON/AENEAS binaries not installed) =="
fi

echo "== 3. Kernel-bypass ban & forbidden constructs scan =="
"$SHARED_PROOFS/scripts/kernel-bypass-ban.sh" PebbleExtracted PebbleExtracted.lean Audit.lean
if grep -rnwE "sorry|sorryAx|admit|native_decide|bv_decide" PebbleExtracted PebbleExtracted.lean Audit.lean \
   || grep -rnE "^[[:space:]]*(private |protected |noncomputable )*(axiom|opaque) " PebbleExtracted PebbleExtracted.lean Audit.lean; then
  echo "FAIL: forbidden construct found in ml-dsa-pebble/proofs" >&2
  exit 1
fi
echo "PASS: zero sorry/sorryAx/admit/native_decide/bv_decide/axiom/opaque."

echo "== 4. lake build PebbleExtracted =="
build_log="$(mktemp)"
trap 'rm -f "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
if grep -q "declaration uses 'sorry'" "$build_log"; then
  echo "FAIL: sorry warning detected in lake build output" >&2
  exit 1
fi
echo "PASS: lake build succeeded with zero sorry warnings."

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

print(f"PASS: all {len(expected)} extracted theorems depend ONLY on a subset of {{propext, Classical.choice, Quot.sound}}")
PY

echo "OK: all ml-dsa-pebble formal verification checks passed."
