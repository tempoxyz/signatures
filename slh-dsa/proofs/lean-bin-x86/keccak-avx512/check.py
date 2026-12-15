#!/usr/bin/env python3
"""End-to-end check of the x86-64 AVX-512 binary proof of slhdsa::shake256::stream_x86::absorb.

    python3 -I -B lean-bin-x86/keccak-avx512/check.py [--skip-build] [--skip-negative]

1. builds the fixture twice (two target directories) and requires identical ELFs whose loaded
   image (every allocated section) matches fixture.json;
2. loaded-image / code / .rodata hashes, symbol address and size, objdump instruction count match fixture.json;
3. KeccakAvx/Code.lean regenerated from the ELF equals the checked-in file;
4. the KeccakAvx/Spec.lean block appears verbatim in the repository's lean/Spec/Shake256.lean;
5. runs the exact code bytes natively against a FIPS 202 Python reference;
6. builds the Lean project and audits the axioms of the headline theorems (absorb_correct:
   Janus Program.run of the exact bytes computes absorbN; absorb_nonvacuous: it applies);
7. rejects sorry / native_decide / bv_decide / axiom declarations in the sources;
8. negative controls: mutated code bytes, a mutated .rodata byte and a mutated specification
   rotation must each make the build fail.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/keccak-avx512-x86-fixture'
HEADLINE = [
    'KeccakAvx.absorb_correct',     # Janus Program.run of the exact bytes = absorbN (headline)
    'KeccakAvx.absorb_nonvacuous',  # concrete state satisfying the hypotheses; theorem applies
    'KeccakAvx.runA_sound',         # abstract interpreter sound w.r.t. Janus Exec
    'KeccakAvx.aexec_sound',        # per-instruction soundness
    'KeccakAvx.checkB_ok',          # kernel-checked abstract run of the two-round loop body
    'KeccakAvx.eval_roundE25',      # symbolic round lanes = Spec.Keccak.round
    'KeccakAvx.E.norm_eval',        # XOR normalisation preserves evaluation
    'KeccakAvx.prefix_steps',       # scalar prefix executed by Janus
    'KeccakAvx.code_length',        # code array length
    'KeccakAvx.fetch_at',           # code fetching from the program image
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s', re.M)

failures = []

def step(name, ok, detail=''):
    print(('PASS ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''))
    if not ok:
        failures.append(name)

def run(cmd, cwd=HERE, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, **kw)

def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()

def main():
    args = set(sys.argv[1:])
    fx = json.load(open(os.path.join(HERE, 'fixture.json')))
    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)

    # 1. reproducible build
    if '--skip-build' not in args:
        r1 = run(['./build.sh'])
        tmp = tempfile.mkdtemp(prefix='keccak-avx512-target-')
        r2 = run(['./build.sh', tmp])
        ok = r1.returncode == 0 and r2.returncode == 0
        if not ok:
            print(r1.stderr[-2000:], r2.stderr[-2000:])
        h1 = sha(elf) if ok else None
        h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
        shutil.rmtree(tmp, ignore_errors=True)
        step('reproducible build', ok and h1 == h2, '%s / %s' % (h1, h2))
    info = load_elf(elf)
    # The whole file embeds checkout-path-dependent crate disambiguators in .symtab/.strtab;
    # the loaded image (every allocated section) must match fixture.json exactly.
    step('load image sha256 (allocated sections)', info['load_sha256'] == fx['load_sha256'],
         '%s (whole ELF %s)' % (info['load_sha256'], info['elf_sha256']))
    step('symbol address/size', info['sym_addr'] == int(fx['symbol_addr'], 16) and len(info['code']) == fx['code_bytes'],
         '%#x, %d bytes' % (info['sym_addr'], len(info['code'])))
    step('code/rodata sha256', info['code_sha256'] == fx['code_sha256'] and info['rodata_sha256'] == fx['rodata_sha256'])
    od = run(['objdump', '-d', '--start-address=%#x' % info['sym_addr'],
              '--stop-address=%#x' % (info['sym_addr'] + len(info['code'])), elf])
    n_insn = len(re.findall(r'^\s+[0-9a-f]+:\t[0-9a-f ]+\t\S', od.stdout, re.M)) if od.returncode == 0 else -1
    step('instruction count (objdump)', n_insn == fx['instructions'], str(n_insn))

    # 2. Code.lean matches the ELF
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', 'gen/emit_lean.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'KeccakAvx', 'Code.lean')).read()
        step('Code.lean regenerated from ELF is identical', same)

    # 3. Spec verbatim
    spec = open(os.path.join(HERE, 'KeccakAvx', 'Spec.lean')).read()
    m = re.search(r'-- BEGIN VERBATIM\n(.*?)-- END VERBATIM', spec, re.S)
    repo_spec = open(os.path.join(REPO, 'lean', 'Spec', 'Shake256.lean')).read().splitlines()
    ok = m is not None
    if ok:
        pos = 0
        for line in m.group(1).splitlines():
            if not line.strip():
                continue
            try:
                pos = repo_spec.index(line, pos) + 1
            except ValueError:
                ok = False
                print('  not in repository spec (in order):', line)
                break
    step('Spec.lean block verbatim in lean/Spec/Shake256.lean', ok)

    # 4. native differential test
    r = run([sys.executable, '-I', 'gen/native_test.py', elf, '1000'])
    step('native test', r.returncode == 0, r.stdout.strip())

    # 5. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=3600)
    step('lake build', r.returncode == 0 and 'error' not in r.stdout.lower().replace('errors: 0', ''),
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('import KeccakAvx\n' + ''.join('#print axioms %s\n' % t for t in HEADLINE))
        aux = f.name
    r = run(['lake', 'env', 'lean', aux], timeout=600)
    os.unlink(aux)
    found = {}
    for t in HEADLINE:
        mm = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), r.stdout)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), r.stdout)
        found[t] = set(a.strip() for a in mm.group(1).split(',')) if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit', ok, '; '.join('%s: %s' % (k.split('.')[-1], sorted(v) if v is not None else '?')
                                       for k, v in found.items()))

    # 6. forbidden constructs
    bad = []
    srcs = [os.path.join('KeccakAvx', fn) for fn in sorted(os.listdir(os.path.join(HERE, 'KeccakAvx')))] + ['KeccakAvx.lean']
    for fn in srcs:
        src = open(os.path.join(HERE, fn)).read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 7. negative controls
    if '--skip-negative' not in args:
        def mutate_code(s, name, idx):
            start = s.index('def %s : List Nat := [' % name)
            end = s.index(']', start)
            body = s[start:end]
            toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
            t = toks[idx]
            v = int(t.group(), 16) ^ 0x01
            body = body[:t.start()] + '0x%02x' % v + body[t.end():]
            return s[:start] + body + s[end:]
        controls = [
            ('code byte ~600 flipped (loop body)', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'code', 600)),
            ('code byte ~200 flipped (preamble)', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'code', 200)),
            ('rodata permutation index flipped', 'KeccakAvx/Code.lean', lambda s: mutate_code(s, 'rodata', 0)),
            ('spec rotation changed', 'KeccakAvx/Spec.lean', lambda s: s.replace('#[0,1,62,28,27,', '#[0,1,61,28,27,', 1)),
        ]
        for name, path, fn in controls:
            d = tempfile.mkdtemp(prefix='keccak-avx512-neg-')
            try:
                for x in ['KeccakAvx', 'KeccakAvx.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
                    (shutil.copytree if os.path.isdir(os.path.join(HERE, x)) else shutil.copy)(os.path.join(HERE, x), os.path.join(d, x))
                os.makedirs(os.path.join(d, '.lake'))
                shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(d, '.lake', 'build'))
                os.symlink(os.path.join(HERE, '.lake', 'packages'), os.path.join(d, '.lake', 'packages'))
                p = os.path.join(d, path)
                s = open(p).read()
                s2 = fn(s)
                assert s2 != s, name
                open(p, 'w').write(s2)
                r = run(['lake', 'build'], cwd=d, timeout=3600)
                fail_mod = re.findall(r'^- (KeccakAvx\.\w+)', r.stdout, re.M)
                step('negative control: ' + name, r.returncode != 0, 'build fails in %s' % ','.join(fail_mod))
            finally:
                shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1

if __name__ == '__main__':
    sys.exit(main())
