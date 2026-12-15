#!/usr/bin/env bash
# Clone and build the pinned Janus x86-64 ISA semantics into ../.tools/Janus
# for fresh clones where slh-dsa/proofs/.tools/Janus is not yet present.
set -euo pipefail
PROOFS_DIR="$(cd "$(dirname "$0")/.." && pwd)"
JANUS_DIR="$PROOFS_DIR/.tools/Janus"
JANUS_REPO="https://github.com/Giulio2002/Janus.git"
JANUS_REV="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"

export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$PROOFS_DIR/.tools"

if [ ! -e "$JANUS_DIR" ]; then
  git clone "$JANUS_REPO" "$JANUS_DIR"
  git -C "$JANUS_DIR" checkout "$JANUS_REV"
fi

(cd "$JANUS_DIR" && lake build Janus)
