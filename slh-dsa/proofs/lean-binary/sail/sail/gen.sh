#!/usr/bin/env bash
# Regenerate the sliced sail-arm model and its Lean translation.
#   SAIL_ARM: sail-arm checkout (commit 329d500), default ~/work/sail-arm
#   needs: sail 0.20.3 (e9e7eb3) in opam switch "sail"
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
SAIL_ARM=${SAIL_ARM:-$HOME/work/sail-arm}
S=$SAIL_ARM/arm-v9.4-a/src
eval "$(opam env --switch=sail)"
cd "$here"
mkdir -p gen
python3 sail/filter_decode.py "$S/instrs64.sail" gen/instrs64_bridge.sail sail/keep_decode.txt
python3 sail/make_cuts.py "$S"/*.sail sail/cuts.txt gen/cuts.sail
SRCS="$S/prelude.sail $S/decode_start.sail $S/builtins.sail $S/v8_base.sail $S/stubs.sail $S/interrupts.sail $S/interface.sail $S/devices.sail $S/impdefs.sail $S/mem.sail $S/sysregs_autogen.sail $S/sysregs.sail $S/reset.sail gen/instrs64_bridge.sail $S/decode_end.sail $S/fetch.sail $S/map_clauses.sail $S/event_clauses.sail sail/bridge.sail"
# 1. slice to everything bridge_step depends on (after the splices)
L=$(sail --dir)/lib
roots=$(python3 sail/overload_roots.py $L/vector.sail $L/vector_dec.sail $L/arith.sail $L/flow.sail $L/option.sail "$S/prelude.sail")
printf ':slice_roots bridge_step %s\n:slice\n:ast gen/sliced.sail\n:quit\n' "$roots" > gen/slice.isail
sail --splice gen/cuts.sail --splice sail/flat_translate.sail --is gen/slice.isail $SRCS > gen/slice.log 2>&1
python3 sail/strip_core.py gen/sliced.sail gen/sliced_nc.sail
python3 sail/fnsizes.py gen/sliced_nc.sail 0 | head -1
if [ "${1:-}" = slice ]; then exit 0; fi
# 2. Lean translation (flags follow sail-arm's "make lean", minus -lean-noncomputable)
rm -rf gen/lean; mkdir -p gen/lean
sail -lean --lean-force-output --lean-output-dir gen/lean -o Armv9Bridge -undefined_gen -memo_z3 --lean-single-file --lean-lib-path "$here/deps/lean-sail" \
  --lean-line-width 200 --lean-import-file sail/BridgeExtras.lean \
  gen/sliced_nc.sail > gen/lean.log 2>&1 || { tail -c 3000 gen/lean.log; exit 1; }
(cd gen/lean/Armv9Bridge && lake update >/dev/null 2>&1)
echo generated
