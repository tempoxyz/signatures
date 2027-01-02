#!/usr/bin/env bash
# Shared verify44 extraction. Invoked by the scalar-kernel and AVX2-dispatch packages.
set -euo pipefail
backend=$1; shift
case "$backend" in scalar|avx2) ;; *) exit 2 ;; esac
case "$#:${1-}" in 0:|1:--check) ;; *) echo "usage: ./extract.sh [--check]" >&2; exit 2 ;; esac
here=$PWD
tools=$(realpath ../.tools/aeneas)
charon=${CHARON:-"$tools/charon/bin/charon"}
aeneas=${AENEAS:-"$tools/bin/aeneas"}
if [[ -z ${SPONGES_DIR:-} ]]; then
  manifest=$(cargo metadata --locked --format-version 1 --manifest-path ../extract-gate-a/Cargo.toml |
    python3 -c 'import json,sys;print(next(p["manifest_path"] for p in json.load(sys.stdin)["packages"] if p["name"]=="keccak"))')
  SPONGES_DIR=$(dirname "$(dirname "$manifest")")
fi
sponges=$(realpath "$SPONGES_DIR")
test "$(git -C "$sponges" rev-parse HEAD)" = ff08932283cecfb1a9639ac307ca1691acea15e1
test -z "$(git -C "$sponges" status --porcelain --untracked-files=all -- keccak)"
extra=()
if [[ $backend == avx2 ]]; then extra+=(-lean-borrowed-stores); fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r ../extract-gate-a/{Cargo.toml,Cargo.lock,src} "$tmp/"
cd "$tmp"
unset RUSTFLAGS
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(realpath "$here/../../..")=<repo>"$'\x1f'"--remap-path-prefix=$sponges=<sponges>"
export CARGO_ENCODED_RUSTFLAGS+=$'\x1f'"--cfg=ml_dsa_backend=\"$backend\""
if [[ $backend == avx2 ]]; then
  export CARGO_ENCODED_RUSTFLAGS+=$'\x1f''-Ctarget-feature=+avx2,+bmi1,+bmi2,+popcnt'
fi
export CARGO_TARGET_DIR="$tmp/target"
sed -i -e "s|path = \"../..\"|path = \"$(realpath "$here/../..")\"|" \
  -e "s|^keccak = .*|keccak = { path = \"$sponges/keccak\" }|" Cargo.toml
cargo update --offline -p keccak
"$charon" cargo --sysroot default --monomorphize --no-dedup-serialized-ast \
  --start-from 'crate::verify44' --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts \
  --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses \
  --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --include ml_dsa --include module_lattice \
  --include signature --include shake --include digest --include keccak \
  --include sponge_cursor --include ctutils --dest-file "$tmp/release.llbc" \
  -- --lib --locked --release --features verify
"$aeneas" "${extra[@]}" -lean-mono -backend lean -core-arch -feature-gates -split-files \
  -no-progress-bar -print-error-emitters -abort-on-error -sequential \
  -dest "$tmp/Release" "$tmp/release.llbc"
for f in verify44 verify_encoded_with_context has_avx2 has_avx512 keccak_p_inline; do
    grep -Eq "^(nonrec )?def ([[:alnum:]_]+\.)*$f( |$)" Release/Funs.lean
done
mkdir -p "$here/Release"
for file in Types Funs; do
    if [[ ${1-} = --check ]]; then
        cmp "$here/Release/$file.lean" "Release/$file.lean"
    else
        cp "Release/$file.lean" "$here/Release/"
    fi
done
