#!/bin/sh
# Fetch or verify the pinned VCVio commit (vcvio.rev) in .tools/VCVio-upstream.
set -eu
cd "$(dirname "$0")/.."
rev=$(tr -d '[:space:]' < vcvio.rev)
mkdir -p .tools

if [ ! -e .tools/VCVio-upstream ]; then
  git clone --quiet https://github.com/Verified-zkEVM/VCVio.git .tools/VCVio-upstream
fi

if [ ! -L .tools/VCVio-upstream ]; then
  actual=$(git -C .tools/VCVio-upstream rev-parse HEAD)
  if [ "$actual" != "$rev" ]; then
    git -C .tools/VCVio-upstream fetch --quiet origin "$rev"
    git -C .tools/VCVio-upstream checkout --quiet "$rev"
  fi
fi

actual=$(git -C .tools/VCVio-upstream rev-parse HEAD)
if [ "$actual" != "$rev" ]; then
  echo "ERROR: .tools/VCVio-upstream is at $actual, expected pinned rev $rev (from vcvio.rev)" >&2
  exit 1
fi
echo "VCVio ready at $PWD/.tools/VCVio-upstream ($actual)"
