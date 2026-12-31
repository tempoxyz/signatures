#!/bin/sh
# Clone or verify pinned Janus (https://github.com/Giulio2002/Janus.git) in .tools/Janus
# and apply the local EVEX VSHUFPS/VSHUFPD + Lean v4.36.0 patch.
set -eu
cd "$(dirname "$0")/.."
url="https://github.com/Giulio2002/Janus.git"
rev="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"
patch="$PWD/scripts/janus-evex-v4.36.0.patch"
mkdir -p .tools

if [ ! -e .tools/Janus ]; then
  git clone --quiet "$url" .tools/Janus
fi

if [ ! -L .tools/Janus ]; then
  actual=$(git -C .tools/Janus rev-parse HEAD)
  if [ "$actual" != "$rev" ]; then
    git -C .tools/Janus fetch --quiet origin "$rev"
    git -C .tools/Janus checkout --quiet "$rev"
  fi
  if git -C .tools/Janus apply --reverse --check "$patch" 2>/dev/null; then
    : # patch already applied
  else
    git -C .tools/Janus apply "$patch"
  fi
fi

if ! grep -q '| shufps (imm : Nat)' .tools/Janus/Janus/Amd64/InstrEVEX.lean; then
  echo "ERROR: .tools/Janus is missing the VSHUFPS/VSHUFPD EVEX patch ($patch)" >&2
  exit 1
fi
if [ "$(tr -d '[:space:]' < .tools/Janus/lean-toolchain)" != "leanprover/lean4:v4.36.0" ]; then
  echo "ERROR: .tools/Janus/lean-toolchain is not leanprover/lean4:v4.36.0" >&2
  exit 1
fi
actual=$(git -C .tools/Janus rev-parse HEAD)
echo "Janus ready at $PWD/.tools/Janus ($actual + evex-v4.36.0 patch)"
