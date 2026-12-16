#!/usr/bin/env bash
# Reproducible build of the freestanding x86-64 SLH-DSA harness ELF.
# usage: ./build.sh [target-directory]
set -euo pipefail
cd "$(dirname "$0")"
export CARGO_BUILD_JOBS=1
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
if (( $# > 1 )); then echo "usage: $0 [target-directory]" >&2; exit 2; fi
target_dir="${1:-$PWD/fixture/target}"
repo_root="$(cd ../.. && pwd)"
if [ ! -f "$repo_root/rust/Cargo.toml" ]; then
  echo "NOTE: slhdsa-harness is a pinned rust-pq baseline whose verified ELF bytes are checked into HarnessX86/Code.lean and Image.lean." >&2
  echo "Rebuilding requires an external rust-pq checkout at $repo_root/rust (with fixture/Cargo.toml uncommented)." >&2
  echo "For the live RustCrypto slh-dsa ELF rebuild & proof, run ../slhdsa-rustcrypto/check.py." >&2
  exit 1
fi
flags=(
  -C target-cpu=x86-64 -C target-feature=-avx,-avx2 -C relocation-model=static
  -C link-arg=-nostdlib -C link-arg=-static -C link-arg=-no-pie
  -C link-arg=-Wl,--build-id=none
  # rustc applies the last matching prefix: $PWD (this suite) inside $repo_root inside $HOME.
  "--remap-path-prefix=$HOME=/home/build" "--remap-path-prefix=$repo_root=/src"
  "--remap-path-prefix=$PWD=/rust-pq-x86"
)
printf -v CARGO_ENCODED_RUSTFLAGS '%s\x1f' "${flags[@]}"
export CARGO_ENCODED_RUSTFLAGS="${CARGO_ENCODED_RUSTFLAGS%$'\x1f'}"
mkdir -p artifacts
rustc +1.99.0 --version --verbose > artifacts/rustc.txt
cmp compiler.txt artifacts/rustc.txt
printf '%s\n' "${flags[@]}" > artifacts/flags.txt
cargo +1.99.0 build --locked --release --target x86_64-unknown-linux-gnu --manifest-path fixture/Cargo.toml --target-dir "$target_dir"
