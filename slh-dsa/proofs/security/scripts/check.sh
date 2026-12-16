#!/bin/bash
# security check: generators, build, forbidden-token grep, axioms, headline list.
# Builds every default target (Link, Reduction, E2E, Ideal, MLink, MReduction, ME2E, MIdeal).
# Usage: scripts/check.sh [clean]   ("clean" removes this project's own .lake/build first)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
SETS="128s 128f 192s 192f 256s 256f"
fail=0
out=$(mktemp -d)
[ "${1:-}" = clean ] && rm -rf .lake/build

echo "== 00. VCVio is the pinned commit =="
../scripts/check-vcvio-pin.sh || fail=1

echo "== 0. generators reproduce the checked-in per-set files (and their 128s textual checks pass) =="
# The templates of the ME2E generators are vendored under ME2E/gen/templates/ (.lean.tmpl).
gen=$(mktemp -d)
mkdir -p "$gen/security" "$gen/cwd"
tar --exclude=.lake -cf - . | tar -xf - -C "$gen/security"
( cd "$gen/security" && python3 -I ME2E/gen/gen.py > /dev/null && python3 -I scripts/gen_api_rom.py > /dev/null ) \
  || { echo "FAIL: a generator failed (128s textual check?)"; fail=1; }
( cd "$gen/cwd" && for g in gen gen_exp gen_res; do python3 -I "$gen/security/MReduction/gen/$g.py" > /dev/null || exit 1; done ) \
  || { echo "FAIL: an MReduction generator failed"; fail=1; }
gd=$(diff -rq --exclude=.lake . "$gen/security")
if [ -n "$gd" ]; then echo "FAIL: generated files differ:"; echo "$gd"; fail=1; else echo "identical"; fi
rm -rf "$gen"

echo "== 0b. MIdeal statements = the single-set Ideal/E2E statements under the renamings =="
python3 -I scripts/check_ideal128s.py || { echo "FAIL: MIdeal textual check"; fail=1; }

echo "== 0c. root files import every module of their directory; the generic libraries are Spec-free =="
python3 -I - <<'EOP' || fail=1
import json, os, re, subprocess, sys, tomllib
ok = True
def strip_comments(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        c2 = t[i:i+2]
        if depth > 0:
            if c2 == "/-": depth += 1; i += 2
            elif c2 == "-/": depth -= 1; i += 2
            else:
                if t[i] == "\n": out.append("\n")
                i += 1
        elif c2 == "--":
            j = t.find("\n", i)
            i = n if j < 0 else j
        elif c2 == "/-":
            depth = 1; i += 2
        elif t[i] == '"':
            out.append('"'); i += 1
            while i < n:
                if t[i] == "\\" and i + 1 < n: out.append(t[i:i+2]); i += 2
                elif t[i] == '"': out.append('"'); i += 1; break
                else: out.append(t[i]); i += 1
        else:
            out.append(t[i]); i += 1
    return "".join(out)
def parse_imports(paths):
    res = {}
    unique = sorted(set(paths))
    for i in range(0, len(unique), 200):
        batch = unique[i:i+200]
        proc = subprocess.run(["lean", "--deps-json", *batch], capture_output=True, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"lean --deps-json failed (rc={proc.returncode}): {proc.stderr.strip()}")
        entries = json.loads(proc.stdout)["imports"]
        if len(entries) != len(batch):
            raise RuntimeError(f"lean --deps-json count mismatch: {len(entries)} != {len(batch)}")
        for path, entry in zip(batch, entries):
            if entry.get("errors") or not entry.get("result"):
                raise RuntimeError(f"lean --deps-json errors in {path}: {entry.get('errors')}")
            res[path] = [item["module"] for item in entry["result"]["imports"]]
    return res
def mods(d):
    return sorted(os.path.relpath(os.path.join(r, f), ".")[:-5].replace("/", ".")
                  for r, _, fs in os.walk(d) for f in fs if f.endswith(".lean"))
# Build module -> file map for every local [[lean_lib]] so the isolation check walks transitive imports.
all_libs = ("Link", "Reduction", "E2E", "Ideal", "MLink", "MReduction", "ME2E", "MIdeal")
generic_libs = {"Link", "Reduction", "E2E", "Ideal"}
forbidden_roots = {"Spec", "ProofCommon", "Slhdsa", "MLink", "MReduction", "ME2E", "MIdeal", "Aeneas"}
mod_file = {}
for lib_cfg in tomllib.load(open("lakefile.toml", "rb")).get("lean_lib", []):
    name = lib_cfg["name"]
    src = lib_cfg.get("srcDir", ".")
    if name not in generic_libs:
        forbidden_roots.add(name)
    for root in lib_cfg.get("roots", [name]):
        if name not in generic_libs:
            forbidden_roots.add(root.split(".")[0])
        root_file = os.path.join(src, *root.split(".")) + ".lean"
        if os.path.isfile(root_file):
            mod_file[root] = root_file
        root_dir = os.path.join(src, *root.split("."))
        if os.path.isdir(root_dir):
            for r, _, fs in os.walk(root_dir):
                for f in fs:
                    if f.endswith(".lean"):
                        rel = os.path.relpath(os.path.join(r, f), src)[:-5].replace(os.sep, ".")
                        mod_file[rel] = os.path.join(r, f)
imports_by_file = parse_imports([lib + ".lean" for lib in all_libs] + list(mod_file.values()))
for lib in all_libs:
    have, want = sorted(set(imports_by_file[lib + ".lean"])), mods(lib)
    missing = sorted(set(want) - set(have))
    if missing: print(f"FAIL: {lib}.lean does not import", missing); ok = False
    else: print(f"{lib}: {len(want)} modules, all imported by {lib}.lean")
# The generic libraries (Link, Reduction, E2E, Ideal) import nothing of Spec, ProofCommon, Slhdsa,
# Aeneas, M*, or any other non-generic workspace library — directly or transitively.
for lib in sorted(generic_libs):
    for start in [lib] + mods(lib):
        seen, stack = set(), [(start, [start])]
        while stack:
            cur, chain = stack.pop()
            if cur in seen or cur not in mod_file:
                continue
            seen.add(cur)
            for nxt in imports_by_file[mod_file[cur]]:
                if nxt.split(".")[0] in forbidden_roots:
                    print(f"FAIL: {' -> '.join(chain + [nxt])}"); ok = False
                elif nxt in mod_file and nxt not in seen:
                    stack.append((nxt, chain + [nxt]))
# The SLH-DSA-SHA2-128s vocabulary in Link/ mentions no Spec or ProofCommon (outside comments).
for m in mods("Link"):
    p = os.path.join(*m.split(".")) + ".lean"
    t = strip_comments(open(p).read())
    if re.search(r"\bSpec\b|\bProofCommon\b|\bspA?\b", t):
        print(f"FAIL: {p} mentions Spec / ProofCommon / sp / spA"); ok = False
if ok: print("Link, Reduction, E2E, Ideal import none of Spec, ProofCommon, Slhdsa, Aeneas, M* (transitively); Link/ mentions no Spec / ProofCommon / sp / spA")
sys.exit(0 if ok else 1)
EOP

echo "== 0d. Upstream staging library checks =="
scripts/check-upstream.sh || { echo "FAIL: Upstream check"; fail=1; }

echo "== 1. build (all default targets) =="
start=$(date +%s)
lake build > "$out/build.log" 2>&1
rc=$?
tail -1 "$out/build.log"
echo "build time: $(( $(date +%s) - start )) s"
[ $rc -ne 0 ] && { echo "FAIL: build"; grep -n "error" "$out/build.log" | head -20; fail=1; }
grep -q "declaration uses .sorry." "$out/build.log" && { echo "FAIL: sorry warning in build log"; fail=1; }

echo "== 2. forbidden tokens outside comments (sorry / axiom / native_decide / bv_decide) =="
# strip block comments and line comments, then grep; '#print axioms' lines are allowed
bad=$(for f in $(find Link Reduction E2E Ideal MLink MReduction ME2E MIdeal Upstream -name '*.lean') \
    Link.lean Reduction.lean E2E.lean Ideal.lean MLink.lean MReduction.lean ME2E.lean MIdeal.lean Upstream.lean Fixtures.lean \
    audit/*.lean; do
  perl -0pe 's{/-.*?-/}{ my $c=$&; $c =~ s/[^\n]//g; $c }gse; s/--.*$//mg' "$f" |
    grep -nE '\b(sorry|native_decide|bv_decide)\b|^\s*(private |protected |noncomputable )*axiom\b' |
    sed "s|^|$f:|"
done)
if [ -n "$bad" ]; then echo "FAIL:"; echo "$bad"; fail=1; else echo "none"; fi

echo "== 3. #print axioms (headline theorems) =="
cat > "$out/Ax.lean" <<'EOL'
import MLink
import MReduction
import ME2E
import MIdeal
open MLink MReduction
#print axioms MIdeal.sha2_128s.rust_ideal_security_closed_tight8
#print axioms MIdeal.sha2_128s.rust_ideal_security_closed_pure_tight8
#print axioms MIdeal.sha2_128s.api_ideal_security_closed_pure_tight8
#print axioms MIdeal.sha2_128s.pure_bytes_end_to_end
#print axioms MIdeal.sha2_128s.pureBytesAlg_realCF
#print axioms ShakeSecurity.Rust.keygen
#print axioms ShakeSecurity.Rust.signInternal
#print axioms ShakeSecurity.Rust.verifyInternal
#print axioms ShakeSecurity.Rust.signPure
#print axioms ShakeSecurity.Rust.verifyPure
#print axioms ShakeSecurity.slhdsa_shake_bytes_suf_cma_final
#print axioms ShakeSecurity.slhdsa_shake_bytes_euf_cma_final
#print axioms ShakeSecurity.slhdsa_shake_pure_bytes_suf_cma_final
#print axioms ShakeSecurity.slhdsa_shake_pure_bytes_euf_cma_final
#print axioms KeccakEq.shake256_eq
#print axioms ShakeSecurity.primitives_eq
#print axioms ShakeSecurity.Fips205.rust_shake128s_sufCma_127
#print axioms ShakeSecurity.Fips205.rust_shake128s_wire_sufCma_127
#print axioms ShakeSecurity.AllSets.rust_shake_sufCma
#print axioms MLink.sha512_eq
#print axioms MLink.hmacSha512_eq
#print axioms MLink.mgf1Sha512_eq
#print axioms MLink.mgf1Sha256_eq
#print axioms MLink.Hmsg_eq
#print axioms MLink.keygen_eq
#print axioms MLink.sign_eq
#print axioms MLink.slhSign_eq
#print axioms MLink.verify_eq
#print axioms MLink.slhVerify_eq
#print axioms MLink.security_sha2
#print axioms MLink.romScheme_map_romAnswer_sha2
#print axioms MReduction.structural
#print axioms MReduction.slhdsa_sha2_bytes_suf_cma_final
#print axioms MReduction.final_resources_final_sha2
#print axioms ME2E.seeds_split
#print axioms ME2E.sk_split
#print axioms ME2E.pure_bytes_rom_range
#print axioms ME2E.pure_bytes_rom_range_euf
#print axioms Ideal.tablePrimitives_real
#print axioms MIdeal.SkPrf.mixed_shape
#print axioms MIdeal.SkPrf.bound
#print axioms MIdeal.msg_prf_128f
#print axioms MIdeal.Hash128f.thashArityProblemT_eq_tcrProb
#print axioms MIdeal.Hash128f.tcrArityT_bound_multi
#print axioms MIdeal.Hash128f.wotsTcr_bound
#print axioms MIdeal.Hash128f.wotsPre_bound
#print axioms MIdeal.Hash128f.wotsUd_bound
#print axioms MIdeal.Hash128f.wotsUd_bound_ge
#print axioms MIdeal.Hmsg.hmsg_128f
#print axioms MIdeal.Hmsg.Fast128.itsr_bound
#print axioms MIdeal.Hmsg.hmsg_wide
#print axioms MIdeal.Hmsg.itsr_problem
#print axioms MIdeal.Hmsg.itsr_query_bound
#print axioms MIdeal.Sha512.thash_wide
#print axioms MIdeal.Sha512.collision_bound
#print axioms MIdeal.Sha512.ArityTcr.arity_bound
#print axioms MIdeal.Sha512.ArityTcr.mixed_bound
#print axioms MIdeal.SingletonHash.bound
#print axioms MIdeal.SingletonTcr.arityOne_bound
#print axioms MIdeal.SingletonTcr.wots_bound
#print axioms MIdeal.Sha512.readThash_eval
#print axioms MIdeal.Sha512.readThash_bound
#print axioms MIdeal.Sha512.thashBlocks_injective
#print axioms MIdeal.Sha512.readAddress_first
#print axioms MIdeal.Sha512.msg_prf_bound
#print axioms MIdeal.Fors.tcr_bound
#print axioms MIdeal.Fors.dspr_bound
#print axioms MIdeal.PureCompression.suf_linear
#print axioms MIdeal.PureCompression.euf_linear
#print axioms MIdeal.PureCompression.suf_internal_linear
#print axioms MIdeal.PureCompression.euf_internal_linear
#print axioms MIdeal.Class128f.forge_at
#print axioms MIdeal.Class128f.forge_count
#print axioms MIdeal.Class128f.forge_fixed
#print axioms MIdeal.Class128f.class_term
#print axioms MIdeal.Wots128f.pre_term
#print axioms MIdeal.Wots128f.tcr_term
#print axioms MIdeal.Wots128f.ud_term
#print axioms MIdeal.Itsr128f.term
#print axioms MIdeal.Msg128f.term
#print axioms MIdeal.Secret128f.term
#print axioms MIdeal.Fors128f.tcr_term
#print axioms MIdeal.Fors128f.dspr_term
#print axioms MIdeal.Sha2_128f.suf
#print axioms MIdeal.Sha2_128f.euf
#print axioms MIdeal.Sha2_128f.benchmark_loss
#print axioms MIdeal.Sha2_128f.benchmark
#print axioms ME2E.pureRomScheme_instantiation
#print axioms ME2E.pure_security_sha2
#print axioms ME2E.pure_security_sha2_euf
#print axioms ME2E.pureBytesRomScheme_instantiation
#print axioms ME2E.pure_bytes_security_sha2
#print axioms ME2E.pure_bytes_security_sha2_euf
#print axioms ME2E.sha2_128s.rust_securityG
#print axioms ME2E.sha2_128s.rust_security_linearG
#print axioms ME2E.sha2_128s.rust_pure_securityG
#print axioms ME2E.sha2_128s.rust_pure_security_linearG
#print axioms ME2E.sha2_128s.rust_security_resourcesG
#print axioms ME2E.sha2_128s.api_pure_securityG
EOL
for s in $SETS; do
  for b in bytes_suf_cma_final bytes_euf_cma_final pure_bytes_suf_cma_final pure_bytes_euf_cma_final \
           bytes_suf_cma_linear pure_bytes_suf_cma_linear bytes_suf_cma_deterministic bytes_suf_cma_hedged; do
    echo "#print axioms MReduction.slhdsa_sha2_${s}_${b}" >> "$out/Ax.lean"; done
  echo "#print axioms MReduction.final_resources_final_${s}" >> "$out/Ax.lean"
  for t in rust_security rust_pure_security rust_security_linear rust_pure_security_linear \
           rust_security_deterministic rust_security_hedged rust_pure_security_deterministic \
           rust_pure_security_hedged rust_security_resources rust_pure_security_resources \
           api_keygen_eq api_sign_eq api_verify_eq api_sign_deterministic_eq api_pure_cores \
           api_pure_bytes_end_to_end pure_end_to_end api_pure_end_to_end \
           api_pure_security api_pure_security_linear \
           pure_rom_security api_pure_rom_security rust_pure_rom_security_bytes api_pure_rom_security_bytes; do
    echo "#print axioms ME2E.sha2_${s}.${t}" >> "$out/Ax.lean"; done
done
lake env lean "$out/Ax.lean" > "$out/axioms.raw" 2>&1 || { echo "FAIL: axiom file did not check"; grep error "$out/axioms.raw" | head; fail=1; }
awk -f scripts/axiom-lines.awk "$out/axioms.raw" > "$out/axioms.txt"
total=$(grep -c "depends on axioms\|does not depend" "$out/axioms.txt")
expected=$(grep -c "^#print axioms" "$out/Ax.lean")
badax=$(grep "depends on axioms" "$out/axioms.txt" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" | grep -v "depends on axioms: \[propext, Quot.sound\]$")
echo "$total / $expected headline theorems reported"
[ "$total" -ne "$expected" ] && { echo "FAIL: missing headline theorems"; fail=1; }
if [ -n "$badax" ]; then echo "FAIL: unexpected axioms:"; echo "$badax"; fail=1; else echo "all within [propext, Classical.choice, Quot.sound]"; fi
cp "$out/axioms.txt" status/axioms.txt

echo "== 4. headline theorems per set =="
for s in $SETS; do
  echo "-- SLH-DSA-SHA2-$s: $(grep -c "sha2_${s}[._]" "$out/axioms.txt") checked, e.g."
  grep -o "'ME2E.sha2_${s}.\(rust\|api\|pure\)[a-z_]*'" "$out/axioms.txt" | tr '\n' ' '; echo
done

echo "-- ideal-compression theorems (closed signature bounds for SHA2-128s and SHA2-128f): $(grep -c "'MIdeal\." "$out/axioms.txt") checked:"
grep -o "'MIdeal\.[A-Za-z0-9_.]*'" "$out/axioms.txt" | tr '\n' ' '; echo

echo "== 5. axiom sweep: every declaration of every library, not only the headlines =="
../scripts/axiom-sweep.sh security .:Link .:Reduction .:E2E .:Ideal .:MLink .:MReduction .:ME2E .:MIdeal .:Upstream \
  ../lean:Spec ../lean:ProofCommon ../lean:Slhdsa || { echo "FAIL: axiom sweep"; fail=1; }

echo "== 6. no kernel bypass or trusted-compiler escape in any source =="
../scripts/kernel-bypass-ban.sh Link Reduction E2E Ideal MLink MReduction ME2E MIdeal Upstream Upstream.lean Fixtures.lean audit ../lean/Spec ../lean/ProofCommon ../lean/ProofCommon.lean ../lean/Slhdsa \
  || fail=1

echo "== 7. headline statements: Fixtures.lean writes each one out and applies its theorem =="
lake build Fixtures > "$out/fixtures.log" 2>&1 \
  && ! grep -q "Fixtures.lean:" "$out/fixtures.log" \
  && echo "$(grep -c '^example' Fixtures.lean) statements match" \
  || { echo "FAIL: fixtures"; grep -A8 "Fixtures.lean:\|^error" "$out/fixtures.log" | head -40; fail=1; }

echo "== 8. definition-level checks: the adversaries reach no choice principle or eager table =="
for f in audit/*.lean; do
  lake env lean "$f" > "$out/$(basename "$f" .lean).out" 2>&1 \
    && diff -u "${f%.lean}.out" "$out/$(basename "$f" .lean).out" > /dev/null \
    && echo "$f: as recorded" \
    || { echo "FAIL: $f differs from ${f%.lean}.out"; diff -u "${f%.lean}.out" "$out/$(basename "$f" .lean).out" | head -20; fail=1; }
done

if [ $fail -eq 0 ]; then echo "CHECK PASSED"; else echo "CHECK FAILED"; fi
exit $fail
