#!/usr/bin/env bash
# Rebuild the four decoder roots from production Rust.
set -euo pipefail
case "$#:${1-}" in
  0:|1:--check) ;;
  *) echo "Usage: $0 [--check]" >&2; exit 2 ;;
esac
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
proofs=$(cd .. && pwd)
out="$proofs/lean-gate-a/SlhDsaGateA"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$SCRIPT_DIR/target}"
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mir="$tmp/slh_dsa_gate_a.llbc"
"$CHARON" cargo --monomorphize --no-dedup-serialized-ast --start-from-pub \
  --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls \
  --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
  --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
  --unbind-item-vars --deallocate-all-locals \
  --include slh_dsa --include signature \
  --dest-file "$mir" -- --lib --locked --release
"$AENEAS" -backend lean -core-arch -feature-gates -split-files -no-progress-bar \
  -print-error-emitters -sequential -dest "$tmp/out" "$mir"
python3 -I -B normalize.py "$tmp/out"
for f in Types.lean Funs.lean; do
  if [[ ${1-} == --check ]]; then
    diff -u "$out/$f" "$tmp/out/$f"
  else
    cp "$tmp/out/$f" "$out"
  fi
done
echo "SLH-DSA Gate A: checked SHAKE-128s and SHA2-128s key and signature decoders."
