#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -d "../rust" ]; then
  echo "NOTE: external rust-pq crate (../rust) not present in this repo." >&2
  echo "The verified pinned AArch64 ELF is checked in at bin/keccak-driver.elf." >&2
  exit 1
fi
export CARGO_BUILD_JOBS=1
(
  cd driver
  RUSTFLAGS="-C linker=rust-lld -C target-feature=+crt-static --remap-path-prefix=$HOME=/home/build --remap-path-prefix=$PWD=/src" \
    cargo build --release --locked --target aarch64-unknown-linux-musl
)
built=driver/target/aarch64-unknown-linux-musl/release/keccak-driver
expected=8a20c03b3bef14a3771af25a5ef400051e352426fc2fc6cac4f4fffb223b7494
actual=$(sha256sum "$built" | awk '{print $1}')
if [ "$actual" != "$expected" ]; then
  echo "keccak-driver ELF hash mismatch: expected $expected, got $actual" >&2
  exit 1
fi
cp "$built" bin/keccak-driver.elf
echo "OK: keccak-driver.elf ($actual)"
