#!/bin/sh
# Build all ML-DSA Lean 4 proof modules, check for forbidden tokens,
# and audit #print axioms on every headline theorem.
set -eu

cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

echo "=== 1. Building ML-DSA Lean 4 proof libraries (Spec, MlDsa, Ct) ==="
(cd lean && lake build Spec MlDsa Ct)

echo "=== 2. Checking forbidden tokens across lean/ ==="
python3 -I - <<'PY'
import os, re, sys
FORBIDDEN = re.compile(
    r'\b(sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC)\b|^\s*(private\s+)?(axiom|opaque)\s',
    re.M,
)
roots = ['lean/Spec', 'lean/Spec.lean', 'lean/MlDsa', 'lean/MlDsa.lean', 'lean/Ct', 'lean/Ct.lean']
bad = []
for r in roots:
    if os.path.isfile(r):
        paths = [r]
    else:
        paths = []
        for root, dirs, files in os.walk(r):
            dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
            for fn in sorted(files):
                if fn.endswith('.lean'):
                    paths.append(os.path.join(root, fn))
    for p in paths:
        src = open(p, encoding='utf-8').read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(p)
if bad:
    sys.exit("ERROR: Found forbidden token or custom axiom/opaque in: " + ", ".join(bad))
print("OK: Zero forbidden tokens.")
PY

echo "=== 3. Auditing #print axioms on all headline theorems ==="
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

cat > "$tmpdir/Audit.lean" <<'EOF'
import Spec
import MlDsa
import Ct

#print axioms MlDsa.Proofs.mldsa_params_conform
#print axioms MlDsa.Proofs.mldsa_algebra_refinement
#print axioms MlDsa.Proofs.mldsa_ntt_avx2_refinement
#print axioms MlDsa.Proofs.mldsa_hint_refinement
#print axioms MlDsa.Proofs.mldsa_encode_refinement
#print axioms MlDsa.Proofs.mldsa_sampling_refinement
#print axioms MlDsa.Proofs.mldsa44_correctness
#print axioms MlDsa.Proofs.mldsa65_correctness
#print axioms MlDsa.Proofs.mldsa87_correctness
#print axioms MlDsa.Ct.Theorems.ct_div_rem
#print axioms MlDsa.Ct.Theorems.ct_high_bits_array
#print axioms MlDsa.Ct.Theorems.ct_decompose_array
#print axioms MlDsa.Ct.Theorems.ct_infinity_norm_array
#print axioms MlDsa.Ct.Theorems.ct_ntt
#print axioms MlDsa.Ct.Theorems.ct_make_hint_poly
#print axioms MlDsa.Ct.Theorems.ct_sign_response_step
#print axioms MlDsa.Ct.Theorems.ct_keygen_secret_ops
EOF

audit_out="$tmpdir/audit.out"
(cd lean && lake env lean "$tmpdir/Audit.lean") > "$audit_out" 2>&1
cat "$audit_out"

python3 - "$audit_out" <<'PY'
import re, sys

path = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
with open(path, encoding="utf-8") as fh:
    lines = [l.strip() for l in fh if l.strip()]

checked = 0
for line in lines:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
    if m_none:
        checked += 1
        continue
    m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line)
    if m_dep:
        thm = m_dep.group(1)
        axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        bad = sorted(axioms - allowed)
        if bad:
            sys.exit(f"ERROR: {thm} uses disallowed axioms: {bad}")
        checked += 1
        continue
    if "error:" in line.lower() or "sorryAx" in line:
        sys.exit(f"ERROR in axiom audit output: {line}")

if checked != 17:
    sys.exit(f"ERROR: expected 17 audited theorems, saw {checked}")
print(f"OK: All {checked} headline theorems audited cleanly (only standard axioms).")
PY
