#!/bin/sh
# Clone upstream Aeneas Lean library into .tools/aeneas for fresh CI clones.
set -eu
cd "$(dirname "$0")/.."
rev="2e3d4488280bb8a95411db81019a7854a784861f"
mkdir -p .tools
if [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
fi
cd .tools/aeneas
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
