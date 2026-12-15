#!/bin/sh
# Clone pinned Janus into .tools/Janus for fresh CI clones.
set -eu
cd "$(dirname "$0")/.."
rev="119fcccaf1e89c5599a0507948c2ff8a45bd4e47"
mkdir -p .tools
if [ ! -d .tools/Janus/.git ]; then
  git clone --quiet https://github.com/tempoxyz/Janus.git .tools/Janus
fi
cd .tools/Janus
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
