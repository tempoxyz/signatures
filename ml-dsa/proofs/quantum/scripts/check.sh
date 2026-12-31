#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

echo "=== 1. Forbidden-token scan ==="
python3 -I - << 'PYEOF'
import os, re, sys
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|bv_decide|implemented_by|extern)\b|^\s*(private\s+)?axiom\s', re.M)
bad = []
for root, dirs, files in os.walk('.'):
    dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'scripts')]
    for fn in sorted(files):
        if not fn.endswith('.lean'):
            continue
        p = os.path.join(root, fn)
        src = open(p).read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(p)
if bad:
    print("FAIL forbidden tokens in:", ', '.join(bad))
    sys.exit(1)
print("PASS forbidden-token scan (0 violations)")
PYEOF

echo "=== 2. lake build ==="
lake build

echo "=== 3. Axiom audit ==="
TMP="$(mktemp --suffix=.lean)"
trap 'rm -f "$TMP"' EXIT
cat > "$TMP" << 'EOF'
import PQ
#print axioms MldsaQuantum.PQ.mldsa_qrom_embed_deterministic
#print axioms MldsaQuantum.PQ.mldsa_qrom_embed_randomized
#print axioms MldsaQuantum.PQ.mldsa_qrom_queryBound_randomized
#print axioms MldsaQuantum.PQ.mldsa_commit_hash_preimage_le
#print axioms MldsaQuantum.PQ.mldsa_hashMessage_preimage_le
#print axioms MldsaQuantum.PQ.mldsa_expandA_preimage_le
#print axioms MldsaQuantum.PQ.mldsa_fiat_shamir_reprogramming_le
#print axioms MldsaQuantum.PQ.pq_euf_cma_mldsa44
#print axioms MldsaQuantum.PQ.pq_euf_cma_mldsa65
#print axioms MldsaQuantum.PQ.pq_euf_cma_mldsa87
#print axioms MldsaQuantum.PQ.pq_mldsa44_commit_preimage_bound
#print axioms MldsaQuantum.PQ.pq_mldsa65_commit_preimage_bound
#print axioms MldsaQuantum.PQ.pq_mldsa87_commit_preimage_bound
#print axioms MldsaQuantum.PQ.mldsa_fiat_shamir_adaptive_reprogramming_le
#print axioms MldsaQuantum.PQ.mldsa_fiat_shamir_q_round_reprogramming_le
#print axioms MldsaQuantum.PQ.mldsaKeyRecoveryAdvantage_le_unforgeable
#print axioms MldsaQuantum.PQ.pq_key_recovery_mldsa44
#print axioms MldsaQuantum.PQ.pq_key_recovery_mldsa65
#print axioms MldsaQuantum.PQ.pq_key_recovery_mldsa87
#print axioms MldsaQuantum.PQ.qrom_euf_cma_reprogramming_le
#print axioms MldsaQuantum.PQ.qrom_euf_cma_mean_bound_le
#print axioms MldsaQuantum.PQ.qrom_euf_cma_mldsa44
#print axioms MldsaQuantum.PQ.qrom_euf_cma_mldsa65
#print axioms MldsaQuantum.PQ.qrom_euf_cma_mldsa87
EOF
OUT="$(lake env lean "$TMP")"
echo "$OUT"
python3 -I - "$OUT" << 'PYEOF'
import re, sys
out = sys.argv[1]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
theorems = [
    'MldsaQuantum.PQ.mldsa_qrom_embed_deterministic',
    'MldsaQuantum.PQ.mldsa_qrom_embed_randomized',
    'MldsaQuantum.PQ.mldsa_qrom_queryBound_randomized',
    'MldsaQuantum.PQ.mldsa_commit_hash_preimage_le',
    'MldsaQuantum.PQ.mldsa_hashMessage_preimage_le',
    'MldsaQuantum.PQ.mldsa_expandA_preimage_le',
    'MldsaQuantum.PQ.mldsa_fiat_shamir_reprogramming_le',
    'MldsaQuantum.PQ.pq_euf_cma_mldsa44',
    'MldsaQuantum.PQ.pq_euf_cma_mldsa65',
    'MldsaQuantum.PQ.pq_euf_cma_mldsa87',
    'MldsaQuantum.PQ.pq_mldsa44_commit_preimage_bound',
    'MldsaQuantum.PQ.pq_mldsa65_commit_preimage_bound',
    'MldsaQuantum.PQ.pq_mldsa87_commit_preimage_bound',
    'MldsaQuantum.PQ.mldsa_fiat_shamir_adaptive_reprogramming_le',
    'MldsaQuantum.PQ.mldsa_fiat_shamir_q_round_reprogramming_le',
    'MldsaQuantum.PQ.mldsaKeyRecoveryAdvantage_le_unforgeable',
    'MldsaQuantum.PQ.pq_key_recovery_mldsa44',
    'MldsaQuantum.PQ.pq_key_recovery_mldsa65',
    'MldsaQuantum.PQ.pq_key_recovery_mldsa87',
    'MldsaQuantum.PQ.qrom_euf_cma_reprogramming_le',
    'MldsaQuantum.PQ.qrom_euf_cma_mean_bound_le',
    'MldsaQuantum.PQ.qrom_euf_cma_mldsa44',
    'MldsaQuantum.PQ.qrom_euf_cma_mldsa65',
    'MldsaQuantum.PQ.qrom_euf_cma_mldsa87',
]
for t in theorems:
    m = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), out)
    nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), out)
    if m:
        ax = {a.strip() for a in m.group(1).split(',') if a.strip()}
        if not ax <= allowed:
            print(f"FAIL {t}: unexpected axioms {ax - allowed}")
            sys.exit(1)
    elif not nm:
        print(f"FAIL {t}: missing from #print axioms output")
        sys.exit(1)
print(f"PASS axiom audit ({len(theorems)} headline theorems)")
PYEOF
