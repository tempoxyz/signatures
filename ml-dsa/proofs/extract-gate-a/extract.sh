#!/usr/bin/env bash
# Rebuild the scalar decoder roots from production Rust.
set -euo pipefail
case "$#:${1-}" in
  0:|1:--check) ;;
  *) echo "Usage: $0 [--check]" >&2; exit 2 ;;
esac
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
proofs=$(cd .. && pwd)
out="$proofs/lean-gate-a/MlDsaGateA"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$SCRIPT_DIR/target}"
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mir="$tmp/ml_dsa_gate_a.llbc"
export RUSTFLAGS='--cfg keccak_backend="soft" --cfg ml_dsa_backend="scalar"'
"$CHARON" cargo --monomorphize --no-dedup-serialized-ast --start-from-pub \
  --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls \
  --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
  --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
  --unbind-item-vars --deallocate-all-locals \
  --include ml_dsa --include signature --include module_lattice \
  --opaque ml_dsa::encode::unpack_bounded \
  --opaque ml_dsa::sampling::expand_a_and_hash_tr \
  --opaque ml_dsa::verifying::_::precompute \
  --opaque ml_dsa::ntt::kernel::avx2_cpuid --opaque ml_dsa::ntt::kernel::avx512_cpuid \
  --opaque ml_dsa::encode::unpack_z_coeffs_avx512 --opaque ml_dsa::encode::decode_t1_poly_avx512 \
  --dest-file "$mir" -- --lib --locked
"$AENEAS" -backend lean -core-arch -feature-gates -split-files -lean-call-class -no-progress-bar \
  -print-error-emitters -sequential -dest "$tmp/out" "$mir"
python3 -I -B normalize.py "$tmp/out"
for f in Types.lean Funs.lean; do
  if [[ ${1-} == --check ]]; then
    diff -u "$out/$f" "$tmp/out/$f"
  else
    cp "$tmp/out/$f" "$out"
  fi
done
echo "ML-DSA Gate A: checked all three parameter sets."
