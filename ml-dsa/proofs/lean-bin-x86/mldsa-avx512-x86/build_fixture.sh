#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CARGO_BUILD_JOBS=1
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
if (( $# > 1 )); then echo "usage: $0 [target-directory]" >&2; exit 2; fi
target_dir="${1:-$PWD/fixture/target}"
repo_root="$(cd ../../.. && pwd)"
flags=(
  -C target-cpu=x86-64
  -C relocation-model=static
  -C link-arg=-nostdlib
  -C link-arg=-static
  -C link-arg=-no-pie
  -C link-arg=-Wl,--build-id=none
  "--remap-path-prefix=$HOME=/home/build"
  "--remap-path-prefix=$repo_root=/src"
  "--remap-path-prefix=$PWD=/mldsa-avx512-x86"
)
printf -v CARGO_ENCODED_RUSTFLAGS '%s\x1f' "${flags[@]}"
export CARGO_ENCODED_RUSTFLAGS="${CARGO_ENCODED_RUSTFLAGS%$'\x1f'}"
rustc_tmp="$(mktemp)"
trap 'rm -f "$rustc_tmp"' EXIT
rustc --version --verbose > "$rustc_tmp"
cmp compiler.txt "$rustc_tmp"
cargo build --offline --release --target x86_64-unknown-linux-gnu --manifest-path fixture/Cargo.toml --target-dir "$target_dir"
