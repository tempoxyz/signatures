#!/usr/bin/env bash
set -euo pipefail
case "$1" in lean-release-avx2|lean-release-avx2-dispatch) ;; *) exit 2 ;; esac
cd "$(dirname "$0")/../$1"
mkdir -p .lake
if [[ ! -e .lake/aeneas ]]; then ln -s ../../.tools/aeneas/backends/lean .lake/aeneas; fi
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
if [[ $1 == lean-release-avx2-dispatch ]]; then
  AENEAS_ROOT=$(realpath .lake/aeneas/../..) bash ../aeneas-patches/test-borrowed-stores.sh
fi
