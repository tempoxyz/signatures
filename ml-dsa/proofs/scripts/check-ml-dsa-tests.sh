#!/bin/sh
# Run the complete ML-DSA Rust test matrix in release mode across feature configurations:
#   1. default features
#   2. --all-features
#   3. --no-default-features
set -eu

cd "$(dirname "$0")/../../.."
export CARGO_NET_GIT_FETCH_WITH_CLI=true

# Ensure Wycheproof submodule vectors are present.
if [ ! -f thirdparty/wycheproof/testvectors_v1/mldsa_44_verify_test.json ]; then
    echo "=== Initializing thirdparty/wycheproof submodule ==="
    git submodule update --init --depth 1 thirdparty/wycheproof
fi

echo "=== 1. Running ml-dsa tests (--release, default features) ==="
cargo test -p ml-dsa --release

echo "=== 2. Running ml-dsa tests (--release --all-features) ==="
cargo test -p ml-dsa --release --all-features

echo "=== 3. Running ml-dsa tests (--release --no-default-features) ==="
cargo test -p ml-dsa --release --no-default-features

echo "OK: Complete ml-dsa test matrix passed across default, --all-features, and --no-default-features."
