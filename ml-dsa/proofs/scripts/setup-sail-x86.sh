#!/bin/sh
# Clone or verify pinned shina-lab/sail-x86 in .tools/sail-x86.
set -eu
cd "$(dirname "$0")/.."
url="https://github.com/shina-lab/sail-x86.git"
rev=$(tr -d '[:space:]' < sail-x86-crosscheck/sail-x86.rev)
mkdir -p .tools

if [ ! -e .tools/sail-x86 ]; then
  git clone --quiet "$url" .tools/sail-x86
fi

if [ ! -L .tools/sail-x86 ]; then
  actual=$(git -C .tools/sail-x86 rev-parse HEAD)
  if [ "$actual" != "$rev" ]; then
    git -C .tools/sail-x86 fetch --quiet origin "$rev"
    git -C .tools/sail-x86 checkout --quiet "$rev"
  fi
fi

actual=$(git -C .tools/sail-x86 rev-parse HEAD)
if [ "$actual" != "$rev" ]; then
  echo "ERROR: .tools/sail-x86 is at $actual, expected pinned rev $rev" >&2
  exit 1
fi
echo "sail-x86 ready at $PWD/.tools/sail-x86 ($actual)"
