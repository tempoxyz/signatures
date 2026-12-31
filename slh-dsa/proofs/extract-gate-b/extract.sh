#!/usr/bin/env bash
# Regenerate the SHAKE-128s signing entrypoints, or compare in a fresh directory.
set -euo pipefail
case "$#:${1-}" in
  0:|1:--check) ;;
  *) echo "Usage: $0 [--check]" >&2; exit 2 ;;
esac
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
PROOFS_DIR="$(cd .. && pwd)"
OUT_DIR="$PROOFS_DIR/lean-gate-b/SlhDsaGateB"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$SCRIPT_DIR/target}"

CHARON="${CHARON:-$PROOFS_DIR/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$PROOFS_DIR/.tools/aeneas/bin/aeneas}"

if [ ! -x "$CHARON" ] || [ ! -x "$AENEAS" ]; then
  echo "ERROR: Charon ($CHARON) or Aeneas ($AENEAS) not found. Set CHARON/AENEAS or build .tools/aeneas." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

# The component cuts are explicit parameters in Lean; see lean-gate-b/TRUSTED.md.
(
  RUSTFLAGS='--cfg keccak_backend="soft"' "$CHARON" cargo \
    --monomorphize --no-dedup-serialized-ast \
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
    --include core::option::_::is_some_and \
    --include core::result::_::map_err \
    --opaque ctutils \
    --include sponge_cursor \
    --opaque sponge_cursor::_::absorb_u64_le \
    --opaque sponge_cursor::_::squeeze_read_u64_le \
    --opaque keccak::backends::soft::keccak_p \
    --opaque slh_dsa::xmss::XmssParams::xmss_subtree \
    --opaque slh_dsa::xmss::XmssParams::xmss_node_bottom_up \
    --opaque slh_dsa::xmss::XmssParams::xmss_auth_path \
    --opaque slh_dsa::wots::WotsParams::wots_sign \
    --opaque slh_dsa::wots::WotsParams::wots_pk_from_sig \
    --opaque slh_dsa::wots::WotsParams::wots_pk_gen_many \
    --opaque slh_dsa::fors::ForsParams::fors_subtree \
    --opaque slh_dsa::fors::ForsParams::fors_node_bottom_up \
    --opaque slh_dsa::fors::ForsParams::fors_pk_from_sig \
    --opaque slh_dsa::hashes::shake::_::h_many \
    --opaque slh_dsa::hashes::shake::_::h \
    --opaque slh_dsa::hashes::shake::_::f \
    --opaque slh_dsa::hashes::shake::_::prf_sk \
    --dest-file "$TMP_DIR/slh_dsa_gate_b.llbc" \
    -- --lib --locked
)

python3 -I -B vec_decls.py "$TMP_DIR/slh_dsa_gate_b.llbc"
"$AENEAS" -backend lean -print-error-emitters -no-progress-bar -sequential -core-arch -feature-gates -split-files -dest "$TMP_DIR/out" "$TMP_DIR/slh_dsa_gate_b.llbc"

python3 -I -B normalize.py "$TMP_DIR/out"
# Track even code outside the translated component boundary (including cfg alternatives).
(cd ../.. && find src -type f -name '*.rs' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) > "$TMP_DIR/src.sha256"
if [[ ${1-} == --check ]]; then
  diff -u src.sha256 "$TMP_DIR/src.sha256"
  for name in Types Funs; do
    diff -u "$OUT_DIR/$name.lean" "$TMP_DIR/out/$name.lean"
  done
  echo "Gate B entrypoints match fresh Charon + Aeneas output."
else
  cp "$TMP_DIR/out/"{Types,Funs}.lean "$OUT_DIR"
  cp "$TMP_DIR/src.sha256" .
fi
