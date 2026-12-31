#!/usr/bin/env bash
# Reproducible Charon + Aeneas Lean 4 extraction for ml-dsa/proofs/extract-harness.
# Pinned Aeneas base: 2e3d4488280bb8a95411db81019a7854a784861f + aeneas-patches/0001..0035.
# Usage:
#   ./ml-dsa/proofs/scripts/extract.sh            # regenerate MlDsaExtracted/{Types,Funs}.lean
#   ./ml-dsa/proofs/scripts/extract.sh --check    # regenerate into tmpdir and fail on diff
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PROOFS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
HARNESS_DIR="$PROOFS_DIR/extract-harness"
OUT_DIR="$PROOFS_DIR/lean-extracted/MlDsaExtracted"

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
  RUSTFLAGS='--cfg keccak_backend="soft" --cfg ml_dsa_backend="scalar" --cfg aeneas' "$CHARON" cargo \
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
    --include ml_dsa --include module_lattice --include keccak --include shake --include digest --include signature \
    --opaque ctutils \
    --opaque sponge_cursor \
    --opaque ml_dsa::ntt::kernel::avx2_cpuid \
    --opaque ml_dsa::ntt::kernel::avx512_cpuid \
    --opaque ml_dsa::ntt::kernel::avx512 \
    --opaque ml_dsa::ntt::kernel::avx2 \
    --opaque ml_dsa::sampling::avx2_cpuid \
    --opaque ml_dsa::sampling::rejection::avx2 \
    --opaque ml_dsa::sampling::parallel \
    --opaque ml_dsa::ntt::avx512_ntt \
    --opaque 'ml_dsa::verifying::_::raw_verify_mu::verify_rows_cached_avx512' \
    --opaque 'ml_dsa::verifying::_::raw_verify_mu::verify_streaming_cached_avx512' \
    --opaque 'ml_dsa::verifying::_::verify_encoded_with_context::verify_rows_cold_avx512' \
    --opaque 'keccak::backends::soft::Backend::get_par_f1600_lanes' \
    --dest-file "$TMP_DIR/ml_dsa_extract_harness.llbc" \
    -- --lib
)

"$AENEAS" -backend lean -core-arch -feature-gates -split-files -dest "$TMP_DIR/out" "$TMP_DIR/ml_dsa_extract_harness.llbc"

# Align module import prefix with MlDsaExtracted and normalize machine-specific Source paths
REPO_ROOT="$(cd "$PROOFS_DIR/../.." && pwd)"
sed -i 's/MlDsaExtractHarness\./MlDsaExtracted./g' "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean"
python3 - "$REPO_ROOT" "$TMP_DIR/out/Types.lean" "$TMP_DIR/out/Funs.lean" <<'PY'
import re, sys
repo_root = sys.argv[1].rstrip("/")
for p in sys.argv[2:]:
    s = open(p, encoding="utf-8").read()
    s = s.replace(repo_root + "/", "<repo>/")
    s = re.sub(r"Source: '[^']*?/registry/src/[^/]+/", "Source: '<cargo-registry>/", s)
    s = re.sub(r"Source: '[^']*?/git/checkouts/[^/]+/[^/]+/", "Source: '<cargo-git>/", s)
    if p.endswith("Funs.lean"):
        s = s.replace(
            "def ArrayI328.Insts.CoreCloneClone : core.clone.Clone (Array Std.I32 8#usize)\n  := {\n}",
            "def ArrayI328.Insts.CoreCloneClone : core.clone.Clone (Array Std.I32 8#usize)\n  := {\n  clone := fun x => ok x\n}",
        )
    open(p, "w", encoding="utf-8").write(s)
PY

if [ "${1:-}" = "--check" ]; then
  diff -u "$OUT_DIR/Types.lean" "$TMP_DIR/out/Types.lean"
  diff -u "$OUT_DIR/Funs.lean" "$TMP_DIR/out/Funs.lean"
  echo "OK: MlDsaExtracted matches fresh Charon + Aeneas extraction."
else
  cp "$TMP_DIR/out/Types.lean" "$OUT_DIR/Types.lean"
  cp "$TMP_DIR/out/Funs.lean" "$OUT_DIR/Funs.lean"
  echo "Updated $OUT_DIR/{Types,Funs}.lean"
fi
