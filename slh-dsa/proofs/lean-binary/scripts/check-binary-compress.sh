#!/usr/bin/env bash
# Rebuild the compress harness, regenerate the verified machine code and re-check
# the Lean proof that it computes Spec.SHA256.compress. See lean-binary/README.md.
#   Needs: Rust with the aarch64-unknown-linux-gnu target, an aarch64 linker
#   (aarch64-linux-gnu-gcc when cross-building), python3, elan.
#   TARGET_DIR=...   cargo target directory (default: a fresh temporary one)
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
L=$ROOT/lean-binary
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
OUT=$(mktemp -d)
TD=${TARGET_DIR:-$OUT/target}
trap 'rm -rf "$OUT"' EXIT

echo "== release build of the harness (aarch64-unknown-linux-gnu)"
if [ "$(uname -m)" != aarch64 ] && [ -z "${CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER:-}" ]; then
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc
fi
cargo build --quiet --release --locked --manifest-path "$L/harness/Cargo.toml" \
  --target aarch64-unknown-linux-gnu --target-dir "$TD"
ELF=$TD/aarch64-unknown-linux-gnu/release/compress-harness

echo "== machine code is the one the proof is about"
(cd "$L" && lake build RpqBinary.Model >/dev/null)
python3 "$ROOT/scripts/binary-compress/gen.py" "$ELF" "$OUT/Program.lean" "$L"
if ! cmp -s "$OUT/Program.lean" "$L/RpqBinary/Program.lean"; then
  diff "$L/RpqBinary/Program.lean" "$OUT/Program.lean" | head -20
  echo "FAIL: regenerated Program.lean differs (rerun gen.py and fix the proof)"; exit 1
fi

echo "== no sorry / axiom / native_decide / bv_decide in proof sources"
if grep -nE "\bsorry\b|native_decide|\bbv_decide\b|^axiom |implemented_by" "$L"/RpqBinary/*.lean | grep -vE '^[^:]*:[0-9]+:No '; then
  echo "FAIL: forbidden construct"; exit 1
fi

echo "== lake build"
(cd "$L" && lake build 2>&1 | grep -E "error|Build completed")

echo "== axioms of the headline theorem"
printf 'import RpqBinary\n#print axioms RpqBinary.compress_portable_correct\n' > "$OUT/Ax.lean"
AX=$(cd "$L" && lake env lean "$OUT/Ax.lean")
echo "$AX"
if [ "$AX" != "'RpqBinary.compress_portable_correct' depends on axioms: [propext, Classical.choice, Quot.sound]" ]; then
  echo "FAIL: unexpected axioms"; exit 1
fi
echo "check-binary-compress: OK"
