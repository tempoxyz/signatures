#!/usr/bin/env bash
# Reproducible Charon (--preset=aeneas) + Aeneas (-core-arch -feature-gates) extraction
# of live ml-dsa/src/ntt/avx512.rs kernels to ml-dsa/proofs/lean-avx512/MlDsaExtractAvx512/.
# Pinned Aeneas base: 2e3d4488280bb8a95411db81019a7854a784861f + aeneas-patches/0001..0033.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOFS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="$PROOFS_DIR/lean-avx512/MlDsaExtractAvx512"
CHARON="${CHARON:-$PROOFS_DIR/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$PROOFS_DIR/.tools/aeneas/bin/aeneas}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

(
  cd "$SCRIPT_DIR"
  RUSTFLAGS='--cfg keccak_backend="soft"' "$CHARON" cargo \
    --preset=aeneas \
    --start-from-pub \
    --include ml_dsa --include module_lattice \
    --dest-file "$TMP_DIR/ml_dsa_extract_avx512.llbc" \
    -- --lib
)

mkdir -p "$TMP_DIR/out" "$OUT_DIR"
"$AENEAS" -backend lean -core-arch -feature-gates -split-files -dest "$TMP_DIR/out" "$TMP_DIR/ml_dsa_extract_avx512.llbc"

REPO_ROOT="$(cd "$PROOFS_DIR/../.." && pwd)"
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

if [ "${1:-}" = "--check" ]; then
  diff -u "$OUT_DIR/Types.lean" "$TMP_DIR/out/Types.lean"
  diff -u "$OUT_DIR/Funs.lean" "$TMP_DIR/out/Funs.lean"
  echo "OK: MlDsaExtractAvx512 matches fresh Charon + Aeneas extraction."
else
  cp "$TMP_DIR/out/Types.lean" "$OUT_DIR/Types.lean"
  cp "$TMP_DIR/out/Funs.lean" "$OUT_DIR/Funs.lean"
  echo "Updated $OUT_DIR/{Types,Funs}.lean"
fi
