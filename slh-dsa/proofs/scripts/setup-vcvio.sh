#!/bin/sh
# Fetch the VCVio commit named in vcvio.rev into .tools/VCVio-upstream (security/README.md).
set -eu
cd "$(dirname "$0")/.."
rev=$(tr -d '[:space:]' < vcvio.rev)
if [ ! -d .tools/VCVio-upstream/.git ]; then
  git clone --quiet https://github.com/Verified-zkEVM/VCVio.git .tools/VCVio-upstream
fi
cd .tools/VCVio-upstream
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
