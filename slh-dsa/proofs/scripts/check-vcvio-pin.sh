#!/usr/bin/env bash
# Fail unless .tools/VCVio-upstream is a clean checkout of the commit in vcvio.rev, the one pin
# that scripts/setup-vcvio.sh fetches and the documentation refers to, and every permalink into
# VCVio in the tree is at that commit.
set -euo pipefail
cd "$(dirname "$0")/.."
rev=$(tr -d '[:space:]' < vcvio.rev)
[[ "$rev" =~ ^[0-9a-f]{40}$ ]] || { echo "FAIL: vcvio.rev is not a full commit id"; exit 1; }
head=$(git -C .tools/VCVio-upstream rev-parse HEAD 2>/dev/null || echo missing)
[ "$head" = "$rev" ] || { echo "FAIL: .tools/VCVio-upstream is at $head, vcvio.rev says $rev"; exit 1; }
dirty=$(git -C .tools/VCVio-upstream status --porcelain --untracked-files=no)
[ -z "$dirty" ] || { echo "FAIL: .tools/VCVio-upstream has local changes:"; echo "$dirty"; exit 1; }
stale=$(grep -rnoI --exclude-dir=.git --exclude-dir=.lake --exclude-dir=.tools --exclude-dir=target \
    --exclude-dir=status --exclude-dir=reports 'Verified-zkEVM/VCVio/\(blob\|tree\)/[0-9a-f]\{7,40\}' . |
  grep -v "/$rev\$" || true)
[ -z "$stale" ] || { echo "FAIL: permalinks into VCVio at another commit:"; echo "$stale"; exit 1; }
echo "VCVio pin: .tools/VCVio-upstream is a clean checkout of $rev; permalinks agree"
