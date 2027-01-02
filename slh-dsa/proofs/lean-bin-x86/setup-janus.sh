#!/usr/bin/env bash
# Clone/update and build the pinned Janus x86-64 ISA semantics into ../.tools/Janus.
set -euo pipefail
PROOFS_DIR="$(cd "$(dirname "$0")/.." && pwd)"
JANUS_DIR="$PROOFS_DIR/.tools/Janus"
JANUS_REPO="https://github.com/Giulio2002/Janus.git"
JANUS_REV="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"

export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$PROOFS_DIR/.tools"

if [ ! -e "$JANUS_DIR" ]; then
  git clone "$JANUS_REPO" "$JANUS_DIR"
fi

if ! git -C "$JANUS_DIR" cat-file -e "${JANUS_REV}^{commit}" 2>/dev/null; then
  git -C "$JANUS_DIR" fetch --quiet origin "$JANUS_REV"
fi
if [ "$(git -C "$JANUS_DIR" rev-parse HEAD)" != "$JANUS_REV" ]; then
  git -C "$JANUS_DIR" checkout --quiet "$JANUS_REV"
fi

(cd "$JANUS_DIR" && lake build Janus)
