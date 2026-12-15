#!/bin/sh
# lean-bin checks: build, forbidden tokens, and the axioms of every checked theorem.
set -eu
cd "$(dirname "$0")"
lake build
if grep -rnwE "sorry|admit|native_decide|bv_decide" KeccakBin KeccakBin.lean Harness \
   || grep -rnE "^[[:space:]]*(axiom|opaque) " KeccakBin Harness; then
  echo "FOUND sorry/axiom/native_decide/bv_decide"; exit 1
fi
out=$(lake env lean Audit.lean 2>&1) || { echo "$out"; echo "Audit.lean failed to elaborate"; exit 1; }
n=$(grep -c "^#print axioms" Audit.lean)
seen=$(echo "$out" | grep -c "depends on axioms\|does not depend on any axioms" || true)
bad=$(echo "$out" | grep -o "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
  | sed 's/^ *//' | grep -vxE "propext|Classical.choice|Quot.sound" || true)
if [ "$seen" != "$n" ] || [ -n "$bad" ]; then
  echo "$out"; echo "axiom audit failed: $seen of $n reported; other axioms: $bad"; exit 1
fi
echo "ok: $n theorems use only propext, Classical.choice, Quot.sound"
