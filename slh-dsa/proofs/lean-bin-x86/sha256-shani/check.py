#!/usr/bin/env python3
"""End-to-end check of the x86-64 SHA-NI SHA-256 compression binary proof. Run from anywhere:

    python3 -I lean-bin-x86/sha256-shani/check.py [--skip-build] [--skip-negative]

1. builds the fixture twice (two target directories) and requires identical ELFs whose loaded
   image (every allocated section) matches fixture.json;
2. regenerates Sha256X86/Code.lean from the ELF and requires it to equal the checked-in file;
3. requires the specification block in Sha256X86/Spec.lean to appear verbatim in the
   repository's lean/Spec/Sha256.lean;
4. runs the exact code bytes natively against a FIPS 180-4 Python reference;
5. builds the Lean project and audits the axioms of the headline theorems;
6. rejects sorry / native_decide / bv_decide / axiom declarations in the sources;
7. negative controls: mutated code bytes, a mutated .rodata round-constant byte and a mutated
   specification round constant must each make the build fail.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/sha256-shani-x86-fixture'
HEADLINE = ['Sha256X86.compress_correct', 'Sha256X86.compress_nonvacuous',
            'Sha256X86.res_check', 'Sha256X86.runA_sound']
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
        tmp = tempfile.mkdtemp(prefix='sha256-x86-target-')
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
    n_insn = len(re.findall(r'^\s+[0-9a-f]+:\t', od.stdout, re.M)) if od.returncode == 0 else -1
    step('instruction count (objdump)', n_insn == fx['instructions'], str(n_insn))

    # 2. Code.lean matches the ELF
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', 'gen/emit_lean.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'Sha256X86', 'Code.lean')).read()
        step('Code.lean regenerated from ELF is identical', same)

    # 3. Spec verbatim
    spec = open(os.path.join(HERE, 'Sha256X86', 'Spec.lean')).read()
    m = re.search(r'-- BEGIN VERBATIM\n(.*?)-- END VERBATIM', spec, re.S)
    repo_spec = open(os.path.join(REPO, 'lean', 'Spec', 'Sha256.lean')).read().splitlines()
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
    step('Spec.lean block verbatim in lean/Spec/Sha256.lean', ok)

    # 4. native differential test
    r = run([sys.executable, '-I', 'gen/native_test.py', elf, '1000'])
    step('native test', r.returncode == 0, r.stdout.strip())

    # 5. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=3600)
    step('lake build', r.returncode == 0 and 'error' not in r.stdout.lower().replace('errors: 0', ''),
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('import Sha256X86\n' + ''.join('#print axioms %s\n' % t for t in HEADLINE))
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
    for fn in sorted(os.listdir(os.path.join(HERE, 'Sha256X86'))) + ['../Sha256X86.lean']:
        src = open(os.path.join(HERE, 'Sha256X86', fn)).read()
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
            ('code byte 400 flipped', 'Sha256X86/Code.lean', lambda s: mutate_code(s, 'code', 400)),
            ('code byte 0 flipped', 'Sha256X86/Code.lean', lambda s: mutate_code(s, 'code', 0)),
            ('rodata round-constant byte flipped (K[0])', 'Sha256X86/Code.lean', lambda s: mutate_code(s, 'rodata', 33)),
            ('spec round constant changed', 'Sha256X86/Spec.lean', lambda s: s.replace('0x428a2f98#32', '0x428a2f99#32', 1)),
        ]
        for name, path, fn in controls:
            d = tempfile.mkdtemp(prefix='sha256-x86-neg-')
            try:
                for x in ['Sha256X86', 'Sha256X86.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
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
                fail_mod = re.findall(r'^- (Sha256X86\.\w+)', r.stdout, re.M)
                step('negative control: ' + name, r.returncode != 0, 'build fails in %s' % ','.join(fail_mod))
            finally:
                shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1

if __name__ == '__main__':
    sys.exit(main())
