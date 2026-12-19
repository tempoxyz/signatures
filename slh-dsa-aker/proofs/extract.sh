#!/usr/bin/env bash
# Regenerate Lean 4 translation of slh-dsa-aker-core via Charon + Aeneas.
# Usage:
#   bash slh-dsa-aker/proofs/extract.sh          # regenerate AkerExtracted/{Types,Funs}.lean
#   bash slh-dsa-aker/proofs/extract.sh --check  # re-extract into tmpdir and verify exact match
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
AKER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$AKER_DIR/.." && pwd)"
CORE_DIR="$AKER_DIR/core"
OUT_DIR="$SCRIPT_DIR/lean/AkerExtracted"

CHARON="${CHARON:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$REPO_ROOT/slh-dsa/proofs/.tools/aeneas/bin/aeneas}"

if [ ! -x "$CHARON" ] || [ ! -x "$AENEAS" ]; then
  echo "ERROR: Charon ($CHARON) or Aeneas ($AENEAS) not found or not executable." >&2
  echo "Set CHARON and AENEAS or install them under $REPO_ROOT/slh-dsa/proofs/.tools/aeneas/{charon/bin/charon,bin/aeneas}." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

(
  cd "$CORE_DIR"
  "$CHARON" cargo --preset=aeneas --dest-file "$TMP_DIR/slh_dsa_aker_core.llbc" -- --lib
) >"$TMP_DIR/charon.log" 2>&1 || { cat "$TMP_DIR/charon.log"; exit 1; }

"$AENEAS" -backend lean -namespace slh_dsa_aker_core -dest "$TMP_DIR/out" -split-files "$TMP_DIR/slh_dsa_aker_core.llbc" >"$TMP_DIR/aeneas.log" 2>&1 || { cat "$TMP_DIR/aeneas.log"; exit 1; }

if grep -qE 'Error|partial file' "$TMP_DIR/aeneas.log"; then
  grep -E 'Error|partial' "$TMP_DIR/aeneas.log" >&2
  echo "ERROR: Aeneas extraction incomplete" >&2
  exit 1
fi

if [ -f "$TMP_DIR/out/FunsExternal_Template.lean" ]; then
  bad_ext=$(grep -E '^(axiom|opaque) ' "$TMP_DIR/out/FunsExternal_Template.lean" | grep -v 'zeroize.Zeroize.Blanket.zeroize' || true)
  if [ -n "$bad_ext" ]; then
    echo "ERROR: unexpected opaque/axiom external functions:" >&2
    echo "$bad_ext" >&2
    exit 1
  fi
fi

# Align imports to AkerExtracted and bind zeroize traits to Aeneas.Std.Zeroize
# (which is already provided computably in the patched Aeneas Lean library).
python3 - "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean" <<'PY'
import re, sys

types_p, funs_p = sys.argv[1], sys.argv[2]

types = open(types_p).read()
# Remove duplicate zeroize trait declarations already provided by Aeneas.Std.Zeroize
types = re.sub(
    r'/-- Trait declaration: \[zeroize::(?:Zeroize|ZeroizeOnDrop|DefaultIsZeroes)\].*?where(?:\n  [^\n]*)*\n\n',
    '',
    types,
    flags=re.S,
)
open(types_p, 'w').write(types)

funs = open(funs_p).read()
funs = re.sub(r'^public import (?:SlhDsaAkerCore|AkerCore).Types$', 'public import AkerExtracted.Types', funs, flags=re.M)
funs = re.sub(r'^public import (?:SlhDsaAkerCore|AkerCore)\.FunsExternal\n', '', funs, flags=re.M)
# Remove duplicate U64.Insts.ZeroizeDefaultIsZeroes already provided by Aeneas.Std.Zeroize
funs = re.sub(
    r'/-- Trait implementation: \[zeroize::\{impl zeroize::DefaultIsZeroes for u64\}\].*?\n\}\n\n',
    '',
    funs,
    flags=re.S,
)
open(funs_p, 'w').write(funs)
PY

if [ "${1:-}" = "--check" ]; then
  diff -u "$OUT_DIR/Types.lean" "$TMP_DIR/out/Types.lean"
  diff -u "$OUT_DIR/Funs.lean" "$TMP_DIR/out/Funs.lean"
  echo "OK: AkerExtracted/{Types,Funs}.lean matches fresh Charon + Aeneas extraction."
else
  mkdir -p "$OUT_DIR"
  cp "$TMP_DIR/out/Types.lean" "$OUT_DIR/Types.lean"
  cp "$TMP_DIR/out/Funs.lean" "$OUT_DIR/Funs.lean"
  echo "Extracted slh-dsa-aker-core to $OUT_DIR/{Types,Funs}.lean"
fi
