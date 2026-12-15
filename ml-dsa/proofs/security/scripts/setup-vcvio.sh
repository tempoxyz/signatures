#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
REV="$(tr -d '[:space:]' < "$ROOT/vcvio.rev")"
mkdir -p "$ROOT/.tools"
if [ ! -e "$ROOT/.tools/VCVio-upstream" ]; then
  git clone https://github.com/Verified-zkEVM/VCVio.git "$ROOT/.tools/VCVio-upstream"
  git -C "$ROOT/.tools/VCVio-upstream" checkout "$REV"
  (cd "$ROOT/.tools/VCVio-upstream" && lake exe cache get)
fi
echo "VCVio ready at $ROOT/.tools/VCVio-upstream ($(git -C "$ROOT/.tools/VCVio-upstream" rev-parse HEAD))"
