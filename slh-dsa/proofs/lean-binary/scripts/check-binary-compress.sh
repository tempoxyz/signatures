#!/usr/bin/env bash
# Check the Lean 4 machine-code proof of the pinned rust-pq AArch64 binary
# (`slhdsa::sha256::compress_portable`, whose 247 instruction words are checked
# into RpqBinary/Program.lean). See lean-binary/README.md.
#
# Usage:
#   check-binary-compress.sh [--rebuild-elf]
#
# By default, verifies the checked-in RpqBinary/Program.lean (no forbidden tokens,
# `lake build`, strict multi-line `#print axioms`). Passing `--rebuild-elf` also
# rebuilds the pinned rust-pq AArch64 harness with pinned rustc 1.99.0, path
# remapping, and an AArch64 cross-linker (requires an external rust-pq checkout
# providing `../../rust` and `aarch64-linux-gnu-gcc` on non-AArch64 hosts).
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
L="$ROOT"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
OUT="$(mktemp -d)"
TD="${TARGET_DIR:-$OUT/target}"
trap 'rm -rf "$OUT"' EXIT

REBUILD=0
for arg in "$@"; do
  case "$arg" in
    --rebuild-elf) REBUILD=1 ;;
    *) echo "usage: $0 [--rebuild-elf]" >&2; exit 2 ;;
  esac
done

if [ "$REBUILD" = "1" ]; then
  if [ ! -d "$ROOT/../rust" ]; then
    echo "FAIL: --rebuild-elf requires the external rust-pq crate at $ROOT/../rust" >&2
    exit 1
  fi
  if [ "$(uname -m)" != aarch64 ] && [ -z "${CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER:-}" ]; then
    export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc
  fi
  if [ "$(uname -m)" != aarch64 ] && ! command -v "$CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER" >/dev/null 2>&1; then
    echo "FAIL: AArch64 cross-linker '$CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER' not found on $(uname -m)" >&2
    exit 1
  fi
  echo "== release build of the pinned rust-pq harness (rustc 1.99.0, aarch64-unknown-linux-gnu)"
  export CARGO_BUILD_JOBS=1
  RUSTFLAGS="--remap-path-prefix=$HOME=/home/build --remap-path-prefix=$ROOT=/src -C link-arg=-Wl,--build-id=none" \
    cargo +1.99.0 build --quiet --release --locked --manifest-path "$L/harness/Cargo.toml" \
      --target aarch64-unknown-linux-gnu --target-dir "$TD"
  ELF="$TD/aarch64-unknown-linux-gnu/release/compress-harness"

  echo "== machine code is the one the proof is about"
  (cd "$L" && lake build RpqBinary.Model >/dev/null)
  python3 -I "$SCRIPT_DIR/binary-compress/gen.py" "$ELF" "$OUT/Program.lean" "$L"
  if ! cmp -s "$OUT/Program.lean" "$L/RpqBinary/Program.lean"; then
    diff "$L/RpqBinary/Program.lean" "$OUT/Program.lean" | head -20
    echo "FAIL: regenerated Program.lean differs (rerun gen.py and fix the proof)"; exit 1
  fi
else
  echo "== pinned rust-pq AArch64 baseline: verifying checked-in RpqBinary/Program.lean"
  echo "   (pass --rebuild-elf with external rust-pq + aarch64-linux-gnu-gcc to rebuild the ELF)"
fi

echo "== no sorry / axiom / native_decide / bv_decide in proof sources"
if grep -nE "\bsorry\b|native_decide|\bbv_decide\b|^axiom |implemented_by" "$L"/RpqBinary/*.lean | grep -vE '^[^:]*:[0-9]+:No '; then
  echo "FAIL: forbidden construct"; exit 1
fi

echo "== lake build"
(cd "$L" && lake build 2>&1 | grep -E "error|Build completed")

echo "== axioms of the headline theorem"
printf 'import RpqBinary\n#print axioms RpqBinary.compress_portable_correct\n' > "$OUT/Ax.lean"
AX="$(cd "$L" && lake env lean "$OUT/Ax.lean" 2>&1)"
echo "$AX"
python3 -I - "$AX" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
m = re.search(r"'RpqBinary\.compress_portable_correct' depends on axioms: \[(.*?)\]", out, re.S)
nm = re.search(r"'RpqBinary\.compress_portable_correct' does not depend on any axioms", out)
if m:
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = sorted(axs - allowed)
    if extra:
        sys.exit(f"FAIL: unexpected axioms: {extra}")
elif not nm:
    sys.exit("FAIL: RpqBinary.compress_portable_correct missing from #print axioms output")
PY
echo "check-binary-compress: OK"
