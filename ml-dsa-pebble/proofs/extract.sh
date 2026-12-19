#!/usr/bin/env bash
# Reproducible Charon + Aeneas extraction of ml-dsa-pebble/core into PebbleExtracted/{Types,Funs}.lean.
# Usage:
#   ./extract.sh           # regenerate in place
#   ./extract.sh --check   # regenerate into tmpdir and verify byte-for-byte match
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
CORE_DIR="$(cd "$SCRIPT_DIR/../core" && pwd)"
OUT_DIR="$SCRIPT_DIR/PebbleExtracted"

CHARON="${CHARON:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/bin/aeneas}"

if [ ! -x "$CHARON" ] || [ ! -x "$AENEAS" ]; then
  echo "ERROR: Charon ($CHARON) or Aeneas ($AENEAS) not found" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

(
  cd "$CORE_DIR"
  "$CHARON" cargo --preset=aeneas --dest-file "$TMP_DIR/ml_dsa_pebble_core.llbc" -- --lib > "$TMP_DIR/charon.log" 2>&1
) || { cat "$TMP_DIR/charon.log" >&2; exit 1; }

"$AENEAS" -backend lean -dest "$TMP_DIR/out" -split-files "$TMP_DIR/ml_dsa_pebble_core.llbc" > "$TMP_DIR/aeneas.log" 2>&1   || { cat "$TMP_DIR/aeneas.log" >&2; exit 1; }

if grep -q "Error" "$TMP_DIR/aeneas.log"; then
  grep -a "Error" -A2 "$TMP_DIR/aeneas.log" >&2
  exit 1
fi

if ls "$TMP_DIR"/out/*External* >/dev/null 2>&1; then
  echo "ERROR: unexpected External declarations in extraction" >&2
  cat "$TMP_DIR"/out/*External* >&2
  exit 1
fi

sed -i 's/^public import MlDsaPebbleCore.Types$/public import PebbleExtracted.Types/' "$TMP_DIR/out/Funs.lean"

if grep -rnE "^[[:space:]]*(private |protected |noncomputable )*(axiom|opaque) " "$TMP_DIR/out"/*.lean; then
  echo "ERROR: opaque/axiom declarations found in extraction" >&2
  exit 1
fi

case "${1:-}" in
  --check)
    diff -u "$OUT_DIR/Types.lean" "$TMP_DIR/out/Types.lean"
    diff -u "$OUT_DIR/Funs.lean" "$TMP_DIR/out/Funs.lean"
    echo "PASS: PebbleExtracted/{Types,Funs}.lean matches fresh Charon + Aeneas extraction."
    ;;
  "")
    mkdir -p "$OUT_DIR"
    cp "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean" "$OUT_DIR/"
    echo "Updated $OUT_DIR/{Types,Funs}.lean"
    ;;
  *)
    echo "usage: $0 [--check]" >&2
    exit 2
    ;;
esac
