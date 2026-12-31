#!/bin/sh
# Clone upstream Aeneas at its pinned base commit into .tools/aeneas, apply
# the numbered aeneas-patches/ series, and build the Aeneas Lean stdlib.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
base_rev="2e3d4488280bb8a95411db81019a7854a784861f"
patch_dir="$PWD/aeneas-patches"
mkdir -p .tools

if [ ! -L .tools/aeneas ] && [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
  git -C .tools/aeneas fetch --quiet origin "$base_rev"
  git -C .tools/aeneas checkout --quiet "$base_rev"
fi

# If .tools/aeneas is a real clone still at the unpatched base commit, apply the patch series.
if [ ! -L .tools/aeneas ] && [ -d .tools/aeneas/.git ]; then
  head_rev=$(git -C .tools/aeneas rev-parse HEAD)
  if [ "$head_rev" = "$base_rev" ]; then
    git -C .tools/aeneas \
      -c user.name="alpharush" -c user.email="0xalpharush@protonmail.com" \
      am "$patch_dir"/00*.patch
  fi
fi

# Verify patched stdlib modules exist and build the Aeneas Lean stdlib.
if [ ! -f .tools/aeneas/backends/lean/Aeneas/Std/Mono.lean ] \
   || [ ! -d .tools/aeneas/backends/lean/Aeneas/Std/CoreArch ]; then
  echo "FAIL: ml-dsa/proofs/.tools/aeneas is missing patched Aeneas Lean stdlib modules (CoreArch / Mono)" >&2
  exit 1
fi

(cd .tools/aeneas/backends/lean && lake build)
