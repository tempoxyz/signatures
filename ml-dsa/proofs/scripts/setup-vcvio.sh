#!/bin/sh
# Fetch the pinned VCVio commit into .tools/VCVio-upstream for fresh CI clones.
set -eu
cd "$(dirname "$0")/.."
if [ -f vcvio.rev ]; then
  rev=$(tr -d '[:space:]' < vcvio.rev)
else
  rev="6924b5e880b4802677493ce9467a57871ff9d6fc"
fi
mkdir -p .tools
if [ ! -d .tools/VCVio-upstream/.git ]; then
  git clone --quiet https://github.com/Verified-zkEVM/VCVio.git .tools/VCVio-upstream
fi
cd .tools/VCVio-upstream
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
