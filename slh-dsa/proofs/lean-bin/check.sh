#!/bin/sh
# lean-bin checks: build, forbidden tokens, and the axioms of every checked theorem.
set -eu
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake build
if grep -rnwE "sorry|admit|native_decide|bv_decide" KeccakBin KeccakBin.lean Harness \
   || grep -rnE "^[[:space:]]*(axiom|opaque) " KeccakBin Harness; then
  echo "FOUND sorry/axiom/native_decide/bv_decide"; exit 1
fi
out=$(lake env lean Audit.lean 2>&1) || { echo "$out"; echo "Audit.lean failed to elaborate"; exit 1; }
python3 -I - Audit.lean "$out" <<'PY'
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
    sys.exit("axiom audit failed: no #print axioms directives found in Audit.lean")

# Join continuation lines wrapped by Lean's formatter before parsing.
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
        sys.exit(f"axiom audit failed: unparseable axiom line: {line}")

missing = [t for t in expected if t not in parsed]
bad = {t: sorted(parsed[t] - allowed) for t in expected if t in parsed and not (parsed[t] <= allowed)}
if missing or bad:
    print(out)
    sys.exit(f"axiom audit failed: missing={missing}, disallowed={bad}")

print(f"ok: {len(expected)} theorems use only propext, Classical.choice, Quot.sound")
PY
