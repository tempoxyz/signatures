#!/usr/bin/env bash
# Hand AArch64 model (lean-binary/RpqBinary/Model.lean) vs. the official Sail Arm model.
# See lean-binary/sail/README.md.  Exit status: 0 = all checks agree, nonzero otherwise.
#   REGEN=1      regenerate the sliced Sail model and its Lean translation first (needs sail 0.20.3)
#   STATES=N     random states per instruction word (default 200)
#   SEED=N       RNG seed
#   MUTANTS=N    states per mutant in the self-test (default 20; 0 skips it)
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
S="$ROOT/sail"
B="$S/bridge"
export PATH="$HOME/.elan/bin:$PATH"
echo "== hand model copy is byte-identical to lean-binary/RpqBinary/Model.lean"
cmp "$ROOT/RpqBinary/Model.lean" "$B/RpqBinary/Model.lean"
if [ "${REGEN:-0}" = 1 ]; then
  echo "== regenerating Sail slice + Lean translation"
  "$S/sail/gen.sh"
fi
echo "== instruction words of the verified functions"
python3 "$S/sail/gen_words.py" "$S/sail/objdump.txt" "$B/Bridge/Words.lean"
cd "$B"
lake build Bridge.Words RpqBinary >/dev/null
echo "== per-word simulation theorems (generated from the hand decoder's view of each word)"
dump=$(mktemp)
trap 'rm -f "$dump"' EXIT
lake env lean DumpDecode.lean > "$dump"
python3 "$S/sail/gen_proofs.py" "$dump" "$B/Bridge"
echo "== building the Sail model (Armv9Bridge), the bridge and the proofs"
if ! lake build > "$dump.log" 2>&1; then
  grep -E "error" -A5 "$dump.log" | head -60; rm -f "$dump.log"; echo "FAIL: build"; exit 1
fi
rm -f "$dump.log"
echo "== proofs: axioms"
lake env lean Axioms.lean > "$dump"
echo "  $(grep -c . "$dump") theorems; distinct axiom sets:"
sed -E 's/sim_[0-9a-f]{8}/sim_<word>/' "$dump" | sort | uniq -c | sed 's/^ */  /'
if grep -vqE "^'Bridge\.sim_[0-9a-f]{8}' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$" "$dump"; then
  echo "FAIL: unexpected axiom output"; exit 1
fi
if grep -rnE "\bsorry\b|native_decide|bv_decide|^axiom |admit" "$B/Bridge" --include=*.lean; then
  echo "FAIL: forbidden construct in bridge sources"; exit 1
fi
echo "== differential test (hand exec vs. Sail bridge_step)"
"$B/.lake/build/bin/difftest" "${STATES:-200}" "${SEED:-88172645463325252}"
if [ "${MUTANTS:-20}" != 0 ]; then
  echo "== differential-test self-test: every mutated hand result must be caught"
  "$B/.lake/build/bin/difftest" "${MUTANTS:-20}" 7 mutate
fi
echo "OK"
