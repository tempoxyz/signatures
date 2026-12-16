#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -d "../rust" ]; then
  echo "NOTE: external rust-pq crate (../rust) not present in this repo." >&2
  echo "The verified pinned AArch64 ELF is checked in at bin/slhdsa-harness.elf." >&2
  exit 1
fi
export CARGO_BUILD_JOBS=1
(
  cd elf-harness
  RUSTFLAGS="--remap-path-prefix=$HOME=/home/build --remap-path-prefix=$PWD=/src" \
    cargo build --release --locked
)
built=elf-harness/target/aarch64-unknown-none/release/slhdsa-harness
expected=ae89adf4a668b24dfdbc74ddb658ee3bd082a760f032a172e7fce7e8c09dc2f1
actual=$(sha256sum "$built" | awk '{print $1}')
if [ "$actual" != "$expected" ]; then
  echo "slhdsa-harness ELF hash mismatch: expected $expected, got $actual" >&2
  exit 1
fi
cp "$built" bin/slhdsa-harness.elf
echo "OK: slhdsa-harness.elf ($actual)"
