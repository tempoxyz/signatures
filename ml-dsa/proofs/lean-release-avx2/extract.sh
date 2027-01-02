#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec bash ../extract-gate-a/verify44.sh scalar "$@"
