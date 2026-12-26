#!/usr/bin/env bash
# Gate for tools/arch-cosim/sail: the hand-written AArch64 instruction models
# (Aeneas.Std.CoreArch.Raw.AArch64) are proved equal to the Lean translation of the official
# Arm Sail model. Checks, in order:
#   1. the generated Sail model is byte-identical to what gen/gen.sh produced (gen/SHA256SUMS),
#   2. no sorry/admit/native_decide/bv_decide/axiom/opaque/extern in the proof sources,
#   3. lake build of the proofs (kernel-checked),
#   4. #print axioms of every headline theorem is within {propext, Classical.choice, Quot.sound},
#   5. the same holds for every declaration in ArmSailProofs (scripts/axiom-sweep.sh).
# Needs .tools/aeneas (scripts/setup-aeneas-lean.sh) and elan.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$SCRIPT_DIR/.." && pwd)"
ws="arch-cosim-sail"
cd "$SCRIPT_DIR"
export PATH="$HOME/.elan/bin:$PATH"
[ -d "$root/.tools/aeneas/backends/lean" ] || "$root/scripts/setup-aeneas-lean.sh"

sha256sum --quiet -c gen/SHA256SUMS

if grep -nE '\b(sorry|admit|native_decide|bv_decide|implemented_by|extern)\b|^\s*(axiom|opaque|unsafe)\b' \
    ArmSailProofs.lean ArmSailProofs/*.lean; then
  echo "forbidden token in ArmSailProofs" >&2; exit 1
fi

lake build ArmSailProofs

theorems=(bcax_eq sha512h_eq sha512h2_eq sha512su0_eq sha512su1_eq eor3_eq rax1_eq xar_eq sched0_eq sched1_eq sha256h_eq sha256h2_eq and_eq orr_eq bic_eq eor_eq add4s_eq add2d_eq
  ext_8h_eq ext_4s_eq ext_2d_eq rev32_16b_eq rev32_8h_eq rev64_16b_eq shl4s_eq shl2d_eq ushr4s_eq sri2d_eq dup8b_eq dup4s_eq dup2d_eq vdup_n_u64_eq vcreate_u64_eq ins_h_eq ins_s_eq umov_d_eq vcombine_u8_eq vcombine_u64_eq vget_low_u8_eq reinterpretq_u16_u32_eq reinterpretq_u16_u64_eq reinterpretq_u32_u16_eq reinterpretq_u32_u8_eq reinterpretq_u64_u8_eq reinterpretq_u8_u32_eq reinterpretq_u8_u64_eq)
out=$( { echo "import ArmSailProofs"; for t in "${theorems[@]}"; do echo "#print axioms ArmSailProofs.$t"; done; } |
  lake env lean --stdin 2>&1)
echo "$out"
python3 -I - "$out" "${theorems[@]}" <<'PY'
import re, sys
out, expected = sys.argv[1], sys.argv[2:]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if "error:" in out:
    sys.exit("axiom check failed: lean reported errors")
for t in expected:
    fq = f"ArmSailProofs.{t}"
    m = re.search(rf"'{re.escape(fq)}' depends on axioms: \[(.*?)\]", out, re.S)
    nm = re.search(rf"'{re.escape(fq)}' does not depend on any axioms", out)
    if m:
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = sorted(axs - allowed)
        if extra:
            sys.exit(f"axiom check failed: {fq} uses non-standard axioms {extra}")
    elif not nm:
        sys.exit(f"axiom check failed: {fq} missing from #print axioms output")
PY

"$root/scripts/axiom-sweep.sh" "$ws" .:ArmSailProofs
echo "check-arm-sail: ${#theorems[@]} AArch64 instruction models proved equal to Sail Arm semantics"
