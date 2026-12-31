#!/bin/sh
# Build all ML-DSA Lean 4 proof modules, check for forbidden tokens (with
# nested /- ... -/ and -- comments stripped), and audit #print axioms on every
# headline theorem (joining wrapped lines before parsing).
set -eu

cd "$(dirname "$0")/.."
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"

echo "=== 1. Building ML-DSA Lean 4 proof libraries (Spec, MlDsa, Ct) ==="
(cd lean && lake build Spec MlDsa Ct)

echo "=== 2. Checking forbidden tokens, compiler overrides, and import boundaries ==="
python3 -I scripts/audit-lean-source.py lean
sh scripts/test-lean-audit-negative.sh

echo "=== 3. Auditing #print axioms on all headline theorems ==="
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

cat > "$tmpdir/Audit.lean" <<'EOF'
import Spec
import MlDsa
import Ct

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
#print axioms MlDsa.Ct.Theorems.ct_sign_response_step_reads_all_secrets
#print axioms MlDsa.Ct.Theorems.ct_keygen_secret_ops
#print axioms MlDsa.Ct.pubIf_secret_not_ctIndep
#print axioms MlDsa.Proofs.StackEquiv.c1_try_from_expanded_canonical_iff
#print axioms MlDsa.Proofs.StackEquiv.c1_expand_a_lanes_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c2_par_shake256_equiv_serial
#print axioms MlDsa.Proofs.StackEquiv.c2_verify_encoded_batch_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c3_avx2_rej_bounded_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c3_avx2_eta2_equiv
#print axioms MlDsa.Proofs.StackEquiv.c3_avx2_eta4_equiv
#print axioms MlDsa.Proofs.StackEquiv.c4_early_abort_sign_equiv_unsplit
#print axioms MlDsa.Proofs.StackEquiv.c5_norm_reaches_public_equiv_ct
#print axioms MlDsa.Proofs.StackEquiv.c6_fused_unpack_z_equiv_unfused
#print axioms MlDsa.Proofs.StackEquiv.c6_avx2_dispatch_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c6_vec_poly_pointwise_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c6_pipeline_dispatch_equiv_scalar
#print axioms MlDsa.Proofs.StackEquiv.c0_batch_state_setup_equiv
#print axioms MlDsa.Proofs.StackEquiv.c4_early_abort_declass_simulatable
#print axioms MlDsa.Proofs.StackEquiv.c6_sig_encoding_canonical_injective
#print axioms MlDsa.Proofs.StackEquiv.c7_coschedule_tr_expand_a_equiv
#print axioms MlDsa.Proofs.StackEquiv.c7_expand_s_pair_equiv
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

echo "=== 4. Verifying exact theorem statement pinning (verify_statements.py) ==="
python3 -I -B scripts/verify_statements.py --project lean --spec lean/statements.json
