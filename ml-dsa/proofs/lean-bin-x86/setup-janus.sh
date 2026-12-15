#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
JANUS_REV="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"
mkdir -p "$ROOT/.tools"
if [ ! -e "$ROOT/.tools/Janus" ]; then
  git clone https://github.com/Giulio2002/Janus.git "$ROOT/.tools/Janus"
  git -C "$ROOT/.tools/Janus" checkout "$JANUS_REV"
fi
echo "Janus ready at $ROOT/.tools/Janus ($(git -C "$ROOT/.tools/Janus" rev-parse HEAD))"
