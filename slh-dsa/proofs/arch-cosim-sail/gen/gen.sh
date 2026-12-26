#!/usr/bin/env bash
# Regenerate ../ArmSailSimd{.lean,/} from the official Arm Sail model.
#
#   SAIL_ARM=/path/to/sail-arm SAIL=/path/to/sail [SAIL_LEAN_PLUGIN=.../sail_plugin_lean.cmxs] \
#     tools/arch-cosim/sail/gen/gen.sh [out-dir]
#
# Pinned inputs (the committed output was produced with exactly these):
#   rems-project/sail      e9e7eb3180b84176272905fc5afa00f7efdd901d  (Sail 0.20.3, Lean backend)
#   rems-project/sail-arm  329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8  (arm-v9.4-a)
#   z3 (for -memo_z3)
#
# Steps:
#   1. slice the full model to the execute functions listed in slice.isail (Sail :slice),
#   2. fixslice.py: drop the corelib prefix, flatten include markers, drop the 5 emulator-only
#      memory primitives the interactive REPL adds (none is reachable from the sliced functions),
#   3. translate with the Sail Lean backend using the same flags as sail-arm's own `make lean`,
#   4. replace the temporary directory in Sail's pattern-match-failure locations with a fixed
#      name so the output does not depend on `mktemp`.
# Writes to out-dir (default: the sail/ directory) and checks gen/SHA256SUMS when it matches.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/..}
: "${SAIL_ARM:?set SAIL_ARM to a rems-project/sail-arm checkout}"
SAIL=${SAIL:-sail}
plugin=()
[ -n "${SAIL_LEAN_PLUGIN:-}" ] && plugin=(-plugin "$SAIL_LEAN_PLUGIN")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cd "$SAIL_ARM/arm-v9.4-a"
sed "s|@OUT@|$work/slice.sail|" "$here/slice.isail" > "$work/slice.isail"
"$SAIL" -memo_z3 -undefined_gen -is "$work/slice.isail" \
  src/prelude.sail src/decode_start.sail src/builtins.sail src/v8_base.sail src/stubs.sail src/interrupts.sail src/interface.sail src/devices.sail src/impdefs.sail src/mem.sail src/sysregs_autogen.sail src/sysregs.sail src/reset.sail src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail src/instrs64_sme.sail src/decode_end.sail src/fetch.sail src/map_clauses.sail src/event_clauses.sail src/termination_measures.sail > "$work/slice.log" 2>&1 || { tail -50 "$work/slice.log"; exit 1; }
python3 -I "$here/fixslice.py" "$work/slice.sail" "$work/sliced.sail"
mkdir -p "$work/lean"
"$SAIL" "${plugin[@]}" -memo_z3 --lean --lean-force-output --lean-output-dir "$work/lean" \
  -o arm_sail_simd -undefined_gen --lean-noncomputable --lean-line-width 100000 \
  --lean-import-file "$here/ArmExtras.lean" "$work/sliced.sail" > "$work/lean.log" 2>&1 ||
  { tail -50 "$work/lean.log"; exit 1; }
sed -i "s|$work/sliced.sail|gen/sliced.sail|g" "$work/lean/arm_sail_simd/ArmSailSimd.lean" "$work/lean/arm_sail_simd/ArmSailSimd/"*.lean
mkdir -p "$out/ArmSailSimd"
cp "$work/lean/arm_sail_simd/ArmSailSimd.lean" "$out/"
cp "$work/lean/arm_sail_simd/ArmSailSimd/"*.lean "$out/ArmSailSimd/"
cd "$out" && sha256sum -c "$here/SHA256SUMS"
