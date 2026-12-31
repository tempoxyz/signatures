#!/usr/bin/env bash
# Reproducible Charon + Aeneas Lean 4 extraction for slh-dsa/proofs/extract-harness.
# Pinned Aeneas base: 2e3d4488280bb8a95411db81019a7854a784861f + aeneas-patches/0001..0034.
# Usage:
#   ./slh-dsa/proofs/scripts/extract.sh            # regenerate SlhDsaExtracted/{Types,Funs}.lean
#   ./slh-dsa/proofs/scripts/extract.sh --check    # regenerate into tmpdir and fail on diff
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOFS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
HARNESS_DIR="$PROOFS_DIR/extract-harness"
OUT_DIR="$PROOFS_DIR/lean-extracted/SlhDsaExtracted"

CHARON="${CHARON:-$PROOFS_DIR/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$PROOFS_DIR/.tools/aeneas/bin/aeneas}"

if [ ! -x "$CHARON" ] || [ ! -x "$AENEAS" ]; then
  echo "ERROR: Charon ($CHARON) or Aeneas ($AENEAS) not found. Set CHARON/AENEAS or build .tools/aeneas." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

(
  cd "$HARNESS_DIR"
  RUSTFLAGS='--cfg keccak_backend="soft" --cfg aeneas' "$CHARON" cargo \
    --monomorphize \
    --start-from-pub \
    --lift-associated-types '*' \
    --treat-box-as-builtin \
    --reconstruct-fallible-operations \
    --reconstruct-panic-calls \
    --reconstruct-asserts \
    --reconstruct-matches \
    --hide-marker-traits \
    --hide-allocator \
    --remove-unused-self-clauses \
    --remove-adt-clauses \
    --unbind-item-vars \
    --deallocate-all-locals \
    --include slh_dsa --include keccak --include shake --include signature --include digest \
    --opaque ctutils \
    --opaque sponge_cursor \
    --dest-file "$TMP_DIR/slh_dsa_extract_harness.llbc" \
    -- --lib
)

"$AENEAS" -backend lean -core-arch -feature-gates -split-files -dest "$TMP_DIR/out" "$TMP_DIR/slh_dsa_extract_harness.llbc"

# Align module import prefix with SlhDsaExtracted, disambiguate shake.Shake, and normalize Source paths
REPO_ROOT="$(cd "$PROOFS_DIR/../.." && pwd)"
sed -i 's/SlhDsaExtractHarness\./SlhDsaExtracted./g' "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean"
sed -i 's/\([^.]\)shake\.Shake/\1_root_.slh_dsa_extract_harness.shake.Shake/g' "$TMP_DIR/out/Funs.lean"
python3 - "$REPO_ROOT" "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean" <<'PY'
import re, sys
repo_root = sys.argv[1].rstrip("/")
for p in sys.argv[2:]:
    s = open(p, encoding="utf-8").read()
    s = s.replace(repo_root + "/", "<repo>/")
    s = re.sub(r"Source: '[^']*?/registry/src/[^/]+/", "Source: '<cargo-registry>/", s)
    s = re.sub(r"Source: '[^']*?/git/checkouts/[^/]+/[^/]+/", "Source: '<cargo-git>/", s)
    open(p, "w", encoding="utf-8").write(s)
PY

# Aeneas emits Result.unwrap without the required explicit core.fmt.Debug argument;
# supply Unit.Insts.CoreFmtDebug (defined in FunsExternal.lean) for every call site.
sed -i 's/core\.result\.Result\.unwrap \([a-z][a-z_0-9]*\)$/core.result.Result.unwrap Unit.Insts.CoreFmtDebug \1/' "$TMP_DIR/out/Funs.lean"

if [ "${1:-}" = "--check" ]; then
  diff -u "$OUT_DIR/Types.lean" "$TMP_DIR/out/Types.lean"
  diff -u "$OUT_DIR/Funs.lean" "$TMP_DIR/out/Funs.lean"
  echo "OK: SlhDsaExtracted matches fresh Charon + Aeneas extraction."
else
  cp "$TMP_DIR/out/Types.lean" "$OUT_DIR/Types.lean"
  cp "$TMP_DIR/out/Funs.lean" "$OUT_DIR/Funs.lean"
  echo "Updated $OUT_DIR/{Types,Funs}.lean"
fi
