#!/bin/sh
# Clone upstream Janus at the pinned commit into .tools/Janus for fresh CI clones.
set -eu
cd "$(dirname "$0")/.."
rev=119fcccaf1e89c5599a0507948c2ff8a45bd4e47
if [ ! -d .tools/Janus/.git ]; then
  git clone --quiet https://github.com/Verified-zkEVM/Janus.git .tools/Janus
fi
cd .tools/Janus
if ! git cat-file -e "${rev}^{commit}" 2>/dev/null; then
  git fetch --quiet origin "$rev"
fi
git checkout --quiet "$rev"
