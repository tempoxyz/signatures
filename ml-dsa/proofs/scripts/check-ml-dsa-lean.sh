#!/bin/sh
# Build all ML-DSA Lean 4 proof modules, check for forbidden tokens (with
# nested /- ... -/ and -- comments stripped), and audit #print axioms on every
# headline theorem (joining wrapped lines before parsing).
set -eu

cd "$(dirname "$0")/.."
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

echo "=== 1. Building ML-DSA Lean 4 proof libraries (Spec, MlDsa, Ct) ==="
(cd lean && lake build Spec MlDsa Ct)

echo "=== 2. Checking forbidden tokens across lean/ (comments stripped) ==="
python3 -I - <<'PY'
import os, re, sys

def strip_lean_comments(src: str) -> str:
    """Strip Lean 4 nested /- ... -/ block comments and -- line comments."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if src[i:i+2] == '/-':
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return ''.join(out)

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
        src = strip_lean_comments(open(p, encoding='utf-8').read())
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
#print axioms MlDsa.Proofs.mldsa_avx2_row_product_refinement
#print axioms MlDsa.Proofs.mldsa_hint_refinement
#print axioms MlDsa.Proofs.mldsa_use_hint_dispatch_refinement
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

python3 -I - "$tmpdir/Audit.lean" "$audit_out" <<'PY'
import re, sys

audit_src = open(sys.argv[1], encoding="utf-8").read()
expected = re.findall(r"^#print axioms\s+(\S+)", audit_src, re.M)
raw = open(sys.argv[2], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}

if re.search(r"^[^\n]*\berror:", raw, re.M | re.I) or "sorryAx" in raw:
    sys.exit("ERROR in axiom audit output: found Lean error or sorryAx")

# Join wrapped #print axioms continuation lines before parsing.
joined = re.sub(r"\s*\n\s+", " ", raw)

seen = {}
for m in re.finditer(r"'([^']+)' does not depend on any axioms", joined):
    seen[m.group(1)] = set()
for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", joined):
    thm = m.group(1)
    axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
    bad = sorted(axioms - allowed)
    if bad:
        sys.exit(f"ERROR: {thm} uses disallowed axioms: {bad}")
    seen[thm] = axioms

missing = [t for t in expected if t not in seen]
if missing:
    sys.exit(f"ERROR: Missing audited theorems ({len(seen)}/{len(expected)}): {missing}")

print(f"OK: All {len(expected)} headline theorems audited cleanly (only standard axioms).")
PY
