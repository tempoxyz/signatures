#!/bin/sh
# Clone/update upstream Janus at the pinned commit into .tools/Janus for fresh CI clones.
set -eu
cd "$(dirname "$0")/.."
rev=119fcccaf1e89c5599a0507948c2ff8a45bd4e47
if [ ! -e .tools/Janus ]; then
  git clone --quiet https://github.com/Giulio2002/Janus.git .tools/Janus
fi
cd .tools/Janus
if ! git cat-file -e "${rev}^{commit}" 2>/dev/null; then
  git fetch --quiet origin "$rev"
fi
if [ "$(git rev-parse HEAD)" != "$rev" ]; then
  git checkout --quiet "$rev"
fi
