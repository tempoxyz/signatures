#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
proofs=$(cd .. && pwd)
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
case "${1-}" in
    --check|'') ;;
    *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r ../extract-gate-a/{Cargo.toml,Cargo.lock,src} "$tmp/"
cd "$tmp"
unset RUSTFLAGS
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(realpath "$here/../../..")=<repo>"
export CARGO_TARGET_DIR="$tmp/target"
sed -i -e "s|path = \"../..\"|path = \"$(realpath "$here/../..")\"|" Cargo.toml
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast \
  --start-from 'crate::batch_with_context' --start-from 'crate::verify' --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts \
  --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses \
  --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --include slh_dsa \
  --include signature --include shake --include digest --include keccak \
  --include sponge_cursor --include ctutils --dest-file "$tmp/release.llbc" \
  -- --lib --locked --release --features batch,verify
rm -rf "$tmp/target"
"$AENEAS" -lean-mono -backend lean -core-arch -feature-gates -split-files \
  -no-progress-bar -print-error-emitters -abort-on-error -sequential \
  -dest "$tmp/Release" "$tmp/release.llbc"
rm -f "$tmp/release.llbc"
grep -Eq "^def batch_with_context( |$)" Release/Funs.lean
grep -Eq "^def verify( |$)" Release/Funs.lean
for f in verify_batch_each_with_context verify_shake_batch_each run_group try_verify_with_context fors_pk_from_sig f_many h_many f_chains keccak_p_inline; do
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
