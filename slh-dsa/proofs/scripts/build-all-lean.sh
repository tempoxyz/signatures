#!/bin/sh
# Build every module of a Lean workspace (lean or lean-hw), not only its default targets,
# and fail if any declaration uses `sorry`.
set -eu
ws=${1:?usage: $0 lean|lean-hw}
cd "$(dirname "$0")/../$ws"
mods=$(mktemp)
log=$(mktemp)
trap 'rm -f "$mods" "$log"' EXIT
find -L . -name '*.lean' -not -path './.lake/*' -not -name 'lakefile.lean' -not -name '*_Template.lean' \
  | sed 's|^\./||; s|\.lean$||; s|/|.|g' | grep -vx 'ArmTest\|SpecTest' | sort -u > "$mods"
echo "$ws: building $(wc -l < "$mods") modules"
# shellcheck disable=SC2046
lake build $(cat "$mods") > "$log" 2>&1 || { grep -v '^trace' "$log" | grep -E -A20 '^error' | head -200; exit 1; }
if grep -n "declaration uses 'sorry'" "$log"; then
  echo "$ws: a declaration uses sorry" >&2
  exit 1
fi
tail -1 "$log"
