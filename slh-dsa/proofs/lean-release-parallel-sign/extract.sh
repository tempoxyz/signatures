#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
proofs=$(cd .. && pwd)
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
case "$#:${1-}" in
    1:--check|0:) ;;
    *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d /tmp/slh-sign.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
cp -r ../extract-gate-b/{Cargo.toml,Cargo.lock,src} "$tmp/"
cd "$tmp"
unset RUSTFLAGS
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(realpath "$here/../../..")=<repo>"
export CARGO_TARGET_DIR="$tmp/target"
sed -i -e "s|path = \"../..\"|path = \"$(realpath "$here/../..")\"|" Cargo.toml
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast \
  --start-from 'crate::sign' --start-from 'crate::parallel_sign' \
  --include alloc::alloc::Global --start-from alloc::alloc::Global \
  --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts \
  --reconstruct-matches --hide-marker-traits --remove-unused-self-clauses \
  --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --include slh_dsa \
  --include rayon::slice::Iter --include rayon::iter::map::Map \
  --include signature --include shake --include digest --include keccak \
  --include sponge_cursor --include ctutils --dest-file "$tmp/release.llbc" \
  -- --lib --locked --release --features parallel
rm -rf "$CARGO_TARGET_DIR"
"$AENEAS" -lean-mono -lean-call-class -backend lean -core-arch -feature-gates -split-files \
  -no-progress-bar -print-error-emitters -abort-on-error -sequential \
  -dest "$tmp/Release" "$tmp/release.llbc"
rm -f release.llbc
grep -Eq "^def parallel_sign( |$)" Release/Funs.lean
grep -Eq "^def sign( |$)" Release/Funs.lean
for f in compute_layer_coords complete_auth_path collect_layer layer_root collect_subtrees \
    run_job try_sign_parallel_with_context build_jobs collect_fors assemble_hypertree \
    wots_sign_from_table wots_chain_table raw_slh_sign_internal try_sign_with_context \
    prf_msg h_msg fors_sign fors_pk_from_sig ht_sign xmss_sign wots_sign keccak_p_inline; do
    grep -Eq "^(  |def |nonrec def )[[:alnum:]_.]*\.$f(\.default)?( |$)" Release/Funs.lean
done
mkdir -p "$here/Release"
if [[ ${1-} = --check ]]; then
    (cd "$tmp" && sha256sum -c "$here/Release/extraction.sha256")
    cp Release/Types.lean Release/Funs.lean "$here/Release/"
else
    cp Release/Types.lean Release/Funs.lean "$here/Release/"
    (cd "$here" && sha256sum Release/Types.lean Release/Funs.lean > Release/extraction.sha256)
fi
