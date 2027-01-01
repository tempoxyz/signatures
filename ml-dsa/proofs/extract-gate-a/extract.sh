#!/usr/bin/env bash
# Rebuild scalar decoders, or probe verification with the full release call graph.
set -euo pipefail
case "$#:${1-}" in
  0:|1:--check|2:--probe) ;;
  *) echo "Usage: $0 [--check | --probe scalar|avx2|auto|batch]" >&2; exit 2 ;;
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
if [[ ${1-} == --probe ]]; then
  case "$2" in
    scalar|avx2|auto) set -- "$2" verify verify44 verify65 verify87 ;;
    batch) set -- auto batch batch batch65 batch87 ;;
    *) echo "Expected --probe scalar|avx2|auto|batch" >&2; exit 2 ;;
  esac
  source "$SCRIPT_DIR/release.sh"
  release_probe "$@"
  exit
fi
mir="$tmp/ml_dsa_gate_a.llbc"
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS='--cfg keccak_backend="soft" --cfg ml_dsa_backend="scalar"'
# Charon remaps Cargo home to /cargo. Give the local crate a stable path too.
RUSTFLAGS+=" --remap-path-prefix=$(cd "$proofs/../.." && pwd)=<repo>"
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast --start-from-pub \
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
  --dest-file "$mir" -- --lib --locked --release
"$AENEAS" -backend lean -core-arch -feature-gates -split-files -lean-call-class -lean-mono -no-progress-bar \
  -print-error-emitters -abort-on-error -sequential -dest "$tmp/out" "$mir"
units=("$tmp/out/"*.lean)
if [[ ${#units[@]} != 3 || ! -f "$tmp/out/Types.lean" || ! -f "$tmp/out/Funs.lean" ||
      ! -f "$tmp/out/FunsExternal_Template.lean" ]]; then
  echo "Unexpected decoder translation units" >&2
  exit 1
fi
# Check the release shift inventory without rewriting any generated terms.
awk -v RS=')' '
  /Std\.[[:alnum:]]+\.wrapping_sh[lr] [[:alnum:]_]+ \(IScalar\.hcast \.U32 [0-9]+#i32$/ { literals++ }
  /Std\.U32\.wrapping_shl 1#u32 \(UScalar\.cast \.U32[[:space:]]+typenum\.[[:alnum:]_.]+\.USIZE$/ { widths++ }
  /Std\.U64\.wrapping_sh[lr] (lo|hi|1#u64) \(UScalar\.cast \.U32 (bits|i10|i13|i20)$/ { offsets++ }
  END {
    if (literals != 11 || widths != 4 || offsets != 5) {
      print "Unexpected shift sites:", literals, widths, offsets > "/dev/stderr"
      exit 1
    }
  }
' "$tmp/out/Funs.lean"
for f in Types.lean Funs.lean; do
  if [[ ${1-} == --check ]]; then
    diff -u "$out/$f" "$tmp/out/$f"
  else
    cp "$tmp/out/$f" "$out"
  fi
done
echo "ML-DSA Gate A: checked all three parameter sets."
