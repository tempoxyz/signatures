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
import E2E
#print axioms MldsaSecurity.E2E.mldsa_all_params_nonvacuous
#print axioms MldsaSecurity.E2E.headline_euf_cma_mldsa44
#print axioms MldsaSecurity.E2E.headline_euf_cma_mldsa65
#print axioms MldsaSecurity.E2E.headline_euf_cma_mldsa87
#print axioms MldsaSecurity.E2E.headline_expandA_rom_mldsa44
#print axioms MldsaSecurity.E2E.headline_expandA_rom_mldsa65
#print axioms MldsaSecurity.E2E.headline_expandA_rom_mldsa87
#print axioms MldsaSecurity.Reduction.fips204_guarded_suf_cma_le
#print axioms MldsaSecurity.Reduction.fips204_guarded_mbs_le
#print axioms MldsaSecurity.Reduction.fips204_guarded_sceo_le
#print axioms MldsaSecurity.Reduction.fips204_guarded_sdeo_le
#print axioms MldsaSecurity.Reduction.mldsa_multiuser_suf_le_sum
#print axioms MldsaSecurity.Reduction.mldsa_multiuser_corrupt_suf_le_sum
EOF
OUT="$(lake env lean "$TMP")"
echo "$OUT"
python3 -I - "$OUT" << 'PYEOF'
import re, sys
out = sys.argv[1]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
theorems = [
    'MldsaSecurity.E2E.mldsa_all_params_nonvacuous',
    'MldsaSecurity.E2E.headline_euf_cma_mldsa44',
    'MldsaSecurity.E2E.headline_euf_cma_mldsa65',
    'MldsaSecurity.E2E.headline_euf_cma_mldsa87',
    'MldsaSecurity.E2E.headline_expandA_rom_mldsa44',
    'MldsaSecurity.E2E.headline_expandA_rom_mldsa65',
    'MldsaSecurity.E2E.headline_expandA_rom_mldsa87',
    'MldsaSecurity.Reduction.fips204_guarded_suf_cma_le',
    'MldsaSecurity.Reduction.fips204_guarded_mbs_le',
    'MldsaSecurity.Reduction.fips204_guarded_sceo_le',
    'MldsaSecurity.Reduction.fips204_guarded_sdeo_le',
    'MldsaSecurity.Reduction.mldsa_multiuser_suf_le_sum',
    'MldsaSecurity.Reduction.mldsa_multiuser_corrupt_suf_le_sum',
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
