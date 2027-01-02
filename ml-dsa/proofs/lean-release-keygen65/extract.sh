#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
proofs=$(realpath "$here/..")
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
cat > src/lib.rs <<'RS'
#![no_std]
use ml_dsa::{EncodedVerifyingKey, ExpandedSigningKeyBytes, Keypair, MlDsa65, Seed, SigningKey};

#[allow(deprecated)]
pub fn keygen65(seed: &Seed) -> (EncodedVerifyingKey<MlDsa65>, ExpandedSigningKeyBytes<MlDsa65>) {
    let key = SigningKey::<MlDsa65>::from_seed(seed);
    let expanded = key.expanded_key();
    (Keypair::verifying_key(expanded).encode(), expanded.to_expanded())
}
RS
unset RUSTFLAGS
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(realpath "$here/../../..")=<repo>"
export CARGO_ENCODED_RUSTFLAGS+=$'\x1f''--cfg=ml_dsa_backend="scalar"'
export CARGO_TARGET_DIR="$tmp/target"
sed -i "s|path = \"../..\"|path = \"$(realpath "$here/../..")\"|" Cargo.toml
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast \
  --start-from 'crate::keygen65' --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts \
  --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses \
  --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --include ml_dsa --include module_lattice \
  --include signature --include shake --include digest --include keccak \
  --include sponge_cursor --include ctutils --dest-file "$tmp/release.llbc" \
  -- --lib --locked --release
"$AENEAS" -lean-mono -backend lean -core-arch -feature-gates -split-files \
  -no-progress-bar -print-error-emitters -abort-on-error -sequential \
  -dest "$tmp/Release" "$tmp/release.llbc"
for f in keygen65 from_seed has_avx2 has_avx512 keccak_p_inline; do
    grep -Eq "^(nonrec )?def ([[:alnum:]_]+\.)*$f( |$)" Release/Funs.lean
done
mkdir -p "$here/Release"
for file in Types Funs; do
    if [[ ${1-} = --check ]]; then
        diff -u "$here/Release/$file.lean" "Release/$file.lean"
    else
        cp "Release/$file.lean" "$here/Release/"
    fi
done
