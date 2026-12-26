#!/bin/sh
# Clone or verify pinned Janus (https://github.com/Giulio2002/Janus.git) in .tools/Janus.
set -eu
cd "$(dirname "$0")/.."
url="https://github.com/Giulio2002/Janus.git"
rev="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"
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
fi

actual=$(git -C .tools/Janus rev-parse HEAD)
if [ "$actual" != "$rev" ]; then
  echo "ERROR: .tools/Janus is at $actual, expected pinned rev $rev" >&2
  exit 1
fi
echo "Janus ready at $PWD/.tools/Janus ($actual)"
