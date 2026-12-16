#!/usr/bin/env python3
"""End-to-end check of the pinned rust-pq x86-64 AVX-512 binary proof of slhdsa::shake256::stream_x86::absorb.

    python3 -I -B slh-dsa/proofs/lean-bin-x86/keccak-avx512/check.py [--rebuild-elf] [--skip-negative]

Note: This suite verifies the pinned rust-pq baseline ELF bytes checked into KeccakAvx/Code.lean.
For the live RustCrypto slh-dsa ELF proof with reproducible Cargo rebuild, run ../slhdsa-rustcrypto/check.py.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
JANUS_ABS = os.path.abspath(os.path.join(REPO, '.tools', 'Janus'))
JANUS_REV = '119fcccaf1e89c5599a0507948c2ff8a45bd4e47'
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/keccak-avx512-x86-fixture'
HEADLINE = [
    'KeccakAvx.absorb_correct',
    'KeccakAvx.absorb_nonvacuous',
    'KeccakAvx.runA_sound',
    'KeccakAvx.aexec_sound',
    'KeccakAvx.checkB_ok',
    'KeccakAvx.eval_roundE25',
    'KeccakAvx.E.norm_eval',
    'KeccakAvx.prefix_steps',
    'KeccakAvx.code_length',
    'KeccakAvx.fetch_at',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s', re.M)

failures = []


def step(name, ok, detail=''):
    print(('PASS ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''), flush=True)
    if not ok:
        failures.append(name)


def run(cmd, cwd=HERE, **kw):
    env = os.environ.copy()
    for p in (os.path.expanduser('~/.elan/bin'), os.path.expanduser('~/.cargo/bin')):
        if os.path.isdir(p) and p not in env.get('PATH', '').split(os.pathsep):
            env['PATH'] = p + os.pathsep + env.get('PATH', '')
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, **kw)


def sha(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def parse_lean_bytes(src, def_name):
    start = src.index('def %s : List Nat := [' % def_name)
    end = src.index(']', start)
    return bytes(int(m.group(), 16) for m in re.finditer(r'0x[0-9a-f]{2}', src[start:end]))


def rewrite_text_file(path, old, new):
    with open(path, 'r', encoding='utf-8') as f:
        content = f.read()
    if old not in content:
        raise RuntimeError(f'expected {old!r} in {path}')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(content.replace(old, new))


def prepare_temp_copy(dst):
    for x in ['KeccakAvx', 'KeccakAvx.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
        src_p = os.path.join(HERE, x)
        dst_p = os.path.join(dst, x)
        (shutil.copytree if os.path.isdir(src_p) else shutil.copy)(src_p, dst_p)
    os.makedirs(os.path.join(dst, '.lake'))
    shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(dst, '.lake', 'build'))
    os.symlink(os.path.join(HERE, '.lake', 'packages'), os.path.join(dst, '.lake', 'packages'))
    rewrite_text_file(os.path.join(dst, 'lakefile.toml'), '../../.tools/Janus', JANUS_ABS)
    rewrite_text_file(os.path.join(dst, 'lake-manifest.json'), '../../.tools/Janus', JANUS_ABS)


def extract_failing_modules(out, prefix):
    mods = set(re.findall(rf'^- ({re.escape(prefix)}(?:\.\w+)?)', out, re.M))
    mods.update(re.findall(rf'error:[^\n]*\b({re.escape(prefix)}(?:\.\w+)?)', out))
    for path_hit in re.findall(rf'({re.escape(prefix)}/[A-Za-z0-9_/]+)\.lean:\d+:\d+: error', out):
        mods.add(path_hit.replace('/', '.'))
    return sorted(mods)


def main():
    args = set(sys.argv[1:])
    with open(os.path.join(HERE, 'fixture.json'), 'r', encoding='utf-8') as f:
        fx = json.load(f)
    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)

    # 1. Optional external rust-pq ELF rebuild / ELF checks
    if '--rebuild-elf' in args:
        r1 = run(['./build.sh'])
        tmp = tempfile.mkdtemp(prefix='keccak-avx512-target-')
        try:
            r2 = run(['./build.sh', tmp])
            ok = r1.returncode == 0 and r2.returncode == 0
            if not ok:
                print(r1.stderr[-2000:], r2.stderr[-2000:])
            h1 = sha(elf) if ok else None
            h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        step('reproducible build', ok and h1 == h2 and h1 is not None, '%s / %s' % (h1, h2))

    if os.path.isfile(elf):
        info = load_elf(elf)
        step('load image sha256 (allocated sections)', info['load_sha256'] == fx['load_sha256'],
             '%s (whole ELF %s)' % (info['load_sha256'], info['elf_sha256']))
        step('symbol address/size', info['sym_addr'] == int(fx['symbol_addr'], 16) and len(info['code']) == fx['code_bytes'],
             '%#x, %d bytes' % (info['sym_addr'], len(info['code'])))
        step('code/rodata sha256', info['code_sha256'] == fx['code_sha256'] and info['rodata_sha256'] == fx['rodata_sha256'])
        od = run(['objdump', '-d', '--start-address=%#x' % info['sym_addr'],
                  '--stop-address=%#x' % (info['sym_addr'] + len(info['code'])), elf])
        n_insn = len(re.findall(r'^\s+[0-9a-f]+:\t[0-9a-f ]+\t\S', od.stdout, re.M)) if od.returncode == 0 else -1
        step('instruction count (objdump)', n_insn == fx['instructions'], str(n_insn))
        with tempfile.TemporaryDirectory() as d:
            out = os.path.join(d, 'Code.lean')
            r = run([sys.executable, '-I', '-B', 'gen/emit_lean.py', elf, out])
            same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'KeccakAvx', 'Code.lean')).read()
            step('Code.lean regenerated from ELF is identical', same)
        r = run([sys.executable, '-I', '-B', 'gen/native_test.py', elf, '1000'])
        step('native test', r.returncode == 0, r.stdout.strip())
    else:
        print('INFO pinned rust-pq baseline: ELF not present (external rust-pq crate not vendored); '
              'verifying checked-in KeccakAvx/Code.lean against fixture.json', flush=True)
        code_src = open(os.path.join(HERE, 'KeccakAvx', 'Code.lean'), 'r', encoding='utf-8').read()
        code_b = parse_lean_bytes(code_src, 'code')
        rodata_b = parse_lean_bytes(code_src, 'rodata')
        step('checked-in Code.lean code/rodata match fixture.json',
             len(code_b) == fx['code_bytes']
             and hashlib.sha256(code_b).hexdigest() == fx['code_sha256']
             and len(rodata_b) == fx['rodata_bytes']
             and hashlib.sha256(rodata_b).hexdigest() == fx['rodata_sha256'],
             '%d code bytes, %d rodata bytes' % (len(code_b), len(rodata_b)))

    want_janus = fx.get('janus_rev', JANUS_REV)
    janus_head = run(['git', '-C', JANUS_ABS, 'rev-parse', 'HEAD'])
    step('Janus revision pinned',
         janus_head.returncode == 0 and janus_head.stdout.strip() == want_janus,
         janus_head.stdout.strip() or janus_head.stderr.strip())

    # 3. Spec verbatim
    spec = open(os.path.join(HERE, 'KeccakAvx', 'Spec.lean'), 'r', encoding='utf-8').read()
    m = re.search(r'-- BEGIN VERBATIM\n(.*?)-- END VERBATIM', spec, re.S)
    repo_spec = open(os.path.join(REPO, 'lean', 'Spec', 'Shake256.lean'), 'r', encoding='utf-8').read().splitlines()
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

    # 5. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=3600)
    step('lake build', r.returncode == 0 and 'error' not in r.stdout.lower().replace('errors: 0', ''),
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
        f.write('import KeccakAvx\n' + ''.join('#print axioms %s\n' % t for t in HEADLINE))
        aux = f.name
    try:
        r = run(['lake', 'env', 'lean', aux], timeout=600)
    finally:
        os.unlink(aux)
    found = {}
    for t in HEADLINE:
        mm = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), r.stdout, re.S)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), r.stdout)
        found[t] = {a.strip() for a in mm.group(1).split(',') if a.strip()} if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit', ok, '; '.join('%s: %s' % (k.split('.')[-1], sorted(v) if v is not None else '?')
                                      for k, v in found.items()))

    # 6. forbidden constructs
    bad = []
    srcs = [os.path.join('KeccakAvx', fn) for fn in sorted(os.listdir(os.path.join(HERE, 'KeccakAvx'))) if fn.endswith('.lean')] + ['KeccakAvx.lean']
    for fn in srcs:
        src = open(os.path.join(HERE, fn), 'r', encoding='utf-8').read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 7. negative controls
    if '--skip-negative' not in args:
        base_d = tempfile.mkdtemp(prefix='keccak-avx512-base-')
        try:
            prepare_temp_copy(base_d)
            rb = run(['lake', 'build'], cwd=base_d, timeout=3600)
            step('negative control baseline (unmutated temp copy)', rb.returncode == 0,
                 (rb.stdout.strip().splitlines() or [rb.stderr[-300:]])[-1])
        finally:
            shutil.rmtree(base_d, ignore_errors=True)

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
                prepare_temp_copy(d)
                p = os.path.join(d, path)
                with open(p, 'r', encoding='utf-8') as f:
                    s = f.read()
                s2 = fn(s)
                assert s2 != s, name
                with open(p, 'w', encoding='utf-8') as f:
                    f.write(s2)
                r = run(['lake', 'build'], cwd=d, timeout=3600)
                fail_mod = extract_failing_modules(r.stdout + '\n' + r.stderr, 'KeccakAvx')
                step('negative control: ' + name, r.returncode != 0 and bool(fail_mod),
                     'build fails in %s' % (','.join(fail_mod) or 'NO_TARGET_MODULE'))
            finally:
                shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
