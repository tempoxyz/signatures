#!/usr/bin/env python3
"""Fail-closed check of the pinned rust-pq x86-64 SLH-DSA freestanding harness binary proofs.

    python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-harness/check.py [--rebuild-elf] [--skip-negative]

Note: This suite verifies the pinned rust-pq baseline ELF bytes checked into HarnessX86/Code.lean
and HarnessX86/Image.lean. For the live RustCrypto slh-dsa ELF proof with reproducible Cargo
rebuild, run ../slhdsa-rustcrypto/check.py.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
JANUS_ABS = os.path.abspath(os.path.join(REPO, '.tools', 'Janus'))
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/slhdsa-harness'
HEADLINE = [
    'HarnessX86.permute_correct', 'HarnessX86.permute_nonvacuous', 'HarnessX86.permute_summary',
    'HarnessX86.bcmp_correct', 'HarnessX86.memcmp_correct', 'HarnessX86.memcmp_nonvacuous',
    'HarnessX86.sponge_finish_correct', 'HarnessX86.sponge_finish_shake256',
    'HarnessX86.sponge_finish_nonvacuous', 'HarnessX86.shake256_empty_kat',
    'HarnessX86.sponge_finish_kat',
    'HarnessX86.Process.boot_valid', 'HarnessX86.Process.enter',
    'HarnessX86.Process.empty_input', 'HarnessX86.Process.short_input',
    'HarnessX86.Process.full_input', 'HarnessX86.Process.unknown_set',
    'HarnessX86.Process.jumpWords', 'HarnessX86.Process.dispatch',
    'HarnessX86.Process.Hash.Code.correct', 'HarnessX86.Process.RateCode.run',
    'HarnessX86.Process.W.Step.run', 'HarnessX86.Process.W.step16',
    'HarnessX86.Process.W.step24', 'HarnessX86.Process.W.step32',
    'HarnessX86.Process.W.Code.correct',
    'HarnessX86.Process.W.code16',
    'HarnessX86.Process.W.code24',
    'HarnessX86.Process.W.code32',
    'HarnessX86.Process.X.Code.correct',
    'HarnessX86.Process.X.code16',
    'HarnessX86.Process.X.code24',
    'HarnessX86.Process.X.code32',
    'HarnessX86.Process.keygen_shake_128s',
    'HarnessX86.Process.keygen_shake_128f',
    'HarnessX86.Process.keygen_shake_192s',
    'HarnessX86.Process.keygen_shake_192f',
    'HarnessX86.Process.keygen_shake_256s',
    'HarnessX86.Process.keygen_shake_256f',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|bv_decide|implemented_by|extern)\b'
                       r'|^\s*(private\s+|protected\s+)?axiom\s|@\[\s*(implemented_by|extern)', re.M)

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
    start = src.index('[', start)
    end = src.index(']', start)
    return bytes(int(m.group(), 16) for m in re.finditer(r'0x[0-9a-f]{2}', src[start:end]))


def rewrite_text_file(path, old, new):
    with open(path, 'r', encoding='utf-8') as f:
        content = f.read()
    if old not in content:
        raise RuntimeError(f'expected {old!r} in {path}')
    with open(path, 'w', encoding='utf-8') as f:
        f.write(content.replace(old, new))


def headline():
    return list(HEADLINE)


def check_build(fx, elf, args):
    if '--rebuild-elf' not in args:
        return
    r1 = run(['./build.sh'], timeout=7200)
    tmp = tempfile.mkdtemp(prefix='slhdsa-x86-target-')
    try:
        r2 = run(['./build.sh', tmp], timeout=7200)
        ok = r1.returncode == 0 and r2.returncode == 0
        if not ok:
            print(r1.stderr[-2000:], r2.stderr[-2000:])
        h1 = sha(elf) if ok else None
        h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    step('reproducible build (two target dirs)', ok and h1 == h2 and h1 is not None, '%s / %s' % (h1, h2))


def check_hashes(fx, elf):
    if os.path.isfile(elf):
        info = load_elf(elf)
        step('load image sha256 (allocated sections)', info['load_sha256'] == fx['load_sha256'],
             '%s (whole ELF %s)' % (info['load_sha256'], info['elf_sha256']))
        want = {f['lean']: f for f in fx['functions']}
        for f in info['funcs']:
            w = want.get(f['lean'])
            good = (w is not None and int(w['addr'], 16) == f['addr'] and w['bytes'] == f['size']
                    and w['sha256'] == f['sha256'] and w['symbol'] == f['symbol'])
            od = run(['objdump', '-d', '--start-address=%#x' % f['addr'],
                      '--stop-address=%#x' % (f['addr'] + f['size']), elf])
            n = len(re.findall(r'^\s+[0-9a-f]+:\t', od.stdout, re.M)) if od.returncode == 0 else -1
            good = good and n == w['instructions']
            step('function %s: addr/size/sha256/instructions' % f['lean'], good,
                 '%#x, %d bytes, %d insns' % (f['addr'], f['size'], n))
        step('round-constant table', int(fx['rc_addr'], 16) == info['rc_addr'] and fx['rc_bytes'] == len(info['rc'])
             and fx['rc_sha256'] == info['rc_sha256'], info['rc_sha256'])
    else:
        print('INFO pinned rust-pq baseline: ELF not present (external rust-pq crate not vendored); '
              'verifying checked-in HarnessX86/Code.lean against fixture.json', flush=True)
        code_src = open(os.path.join(HERE, 'HarnessX86', 'Code.lean'), 'r', encoding='utf-8').read()
        def_map = {'permute': 'code', 'finish': 'finishCode', 'bcmp': 'bcmpCode',
                   'memcmp': 'memcmpCode', 'memcpy': 'memcpyCode', 'memset': 'memsetCode'}
        for fn in fx['functions']:
            dname = def_map[fn['lean']]
            b = parse_lean_bytes(code_src, dname)
            step('checked-in Code.lean %s matches fixture.json' % fn['lean'],
                 len(b) == fn['bytes'] and hashlib.sha256(b).hexdigest() == fn['sha256'],
                 '%d bytes' % len(b))
        rc_b = parse_lean_bytes(code_src, 'rodata')
        step('checked-in Code.lean round-constant table matches fixture.json',
             len(rc_b) == fx['rc_bytes'] and hashlib.sha256(rc_b).hexdigest() == fx['rc_sha256'],
             fx['rc_sha256'])

    step('compiler.txt / lean-toolchain match fixture.json',
         open(os.path.join(HERE, 'compiler.txt')).read().splitlines()[0] == fx['rustc']
         and open(os.path.join(HERE, 'lean-toolchain')).read().strip() == fx['lean_toolchain'])
    janus_head = run(['git', '-C', JANUS_ABS, 'rev-parse', 'HEAD'])
    step('Janus revision pinned',
         janus_head.returncode == 0 and janus_head.stdout.strip() == fx['janus_rev'],
         janus_head.stdout.strip() or janus_head.stderr.strip())


def check_code(elf):
    if not os.path.isfile(elf):
        return
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_lean.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'HarnessX86', 'Code.lean')).read()
    step('Code.lean regenerated from ELF is identical', same)

    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Image.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_image.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'HarnessX86', 'Image.lean')).read()
    step('ELF header, PT_LOADs and complete text regenerate Image.lean', same)


SPEC_FILES = ['Keys', 'SlhDsa', 'Sha256', 'Sha512', 'Shake256']


def check_spec():
    import tomllib
    with open(os.path.join(HERE, 'lakefile.toml'), 'rb') as f:
        cfg = tomllib.load(f)
    specs = [lib for lib in cfg['lean_lib'] if lib['name'] == 'Spec']
    step('Spec library is the shared FIPS source tree',
         len(specs) == 1 and specs[0]['srcDir'] == '../../lean'
         and sorted(specs[0]['roots']) == sorted('Spec.' + name for name in SPEC_FILES)
         and open(os.path.join(HERE, 'HarnessX86', 'Spec.lean')).read().strip() == 'import Spec.Keys')


def check_live(elf):
    vdir = os.path.join(REPO, 'vectors')
    if os.path.isfile(elf):
        r = run([sys.executable, '-I', '-B', 'gen/live_test.py', elf, vdir], timeout=7200)
        step('live ELF test (stdin/stdout keygen/sign/verify)', r.returncode == 0,
             (r.stdout.strip().splitlines() or [r.stderr[-300:]])[-1])
    else:
        required = ['slh-dsa-shake-128s.json', 'slh-dsa-shake-128f.json',
                    'slh-dsa-sha2-128s.json', 'slh-dsa-sha2-128f.json']
        missing = [fn for fn in required if not os.path.isfile(os.path.join(vdir, fn))]
        step('ACVP vector files present in vectors/', not missing,
             '4 required JSON files verified' if not missing else 'missing: ' + ','.join(missing))


def lean_sources():
    d = os.path.join(HERE, 'HarnessX86')
    return sorted(f for f in os.listdir(d) if f.endswith('.lean'))


def check_lean():
    root = open(os.path.join(HERE, 'HarnessX86.lean'), 'r', encoding='utf-8').read()
    missing = [f for f in lean_sources() if 'import HarnessX86.%s\n' % f[:-5] not in root]
    step('every HarnessX86/*.lean imported by HarnessX86.lean', not missing, ','.join(missing))
    r = run(['lake', 'build'], timeout=7200)
    out = r.stdout + r.stderr
    step('lake build', r.returncode == 0 and not re.search(r'^error', out, re.M) and 'declaration uses' not in out,
         (r.stdout.strip().splitlines() or [r.stderr[-500:]])[-1])
    names = headline()
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
        f.write('import HarnessX86\n' + ''.join('#print axioms %s\n' % t for t in names))
        aux = f.name
    try:
        r = run(['lake', 'env', 'lean', aux], timeout=1800)
    finally:
        os.unlink(aux)
    found = {}
    for t in names:
        mm = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), r.stdout, re.S)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), r.stdout)
        found[t] = {a.strip() for a in mm.group(1).split(',') if a.strip()} if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit (%d theorems)' % len(names), ok,
         '; '.join('%s: %s' % (k.split('.')[-1], sorted(v) if v is not None else '?') for k, v in found.items()))


def check_forbidden():
    bad = []
    files = [os.path.join('HarnessX86', f) for f in lean_sources()] + ['HarnessX86.lean']
    for fn in files:
        src = open(os.path.join(HERE, fn), 'r', encoding='utf-8').read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/admit/native_decide/bv_decide/axiom/extern (%d files)' % len(files), not bad, ','.join(bad))


def mutate_list(s, name, idx):
    start = s.index('def %s : List Nat := [' % name)
    start = s.index('[', start)
    end = s.index(']', start)
    body = s[start:end]
    toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
    t = toks[idx]
    v = int(t.group(), 16) ^ 0x01
    body = body[:t.start()] + '0x%02x' % v + body[t.end():]
    return s[:start] + body + s[end:]


def prepare_temp_copy(tmp):
    d = os.path.join(tmp, 'lean-bin-x86', 'slhdsa-harness')
    os.makedirs(d)
    spec = os.path.join(tmp, 'lean', 'Spec')
    os.makedirs(spec)
    for file in SPEC_FILES:
        shutil.copy(os.path.join(REPO, 'lean', 'Spec', file + '.lean'), spec)
    for x in ['HarnessX86', 'HarnessX86.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
        (shutil.copytree if os.path.isdir(os.path.join(HERE, x)) else shutil.copy)(
            os.path.join(HERE, x), os.path.join(d, x))
    os.makedirs(os.path.join(d, '.lake'))
    shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(d, '.lake', 'build'))
    os.symlink(os.path.join(HERE, '.lake', 'packages'), os.path.join(d, '.lake', 'packages'))
    rewrite_text_file(os.path.join(d, 'lakefile.toml'), '../../.tools/Janus', JANUS_ABS)
    rewrite_text_file(os.path.join(d, 'lake-manifest.json'), '../../.tools/Janus', JANUS_ABS)
    return d


def extract_failing_modules(out, prefix):
    mods = set(re.findall(rf'^- ({re.escape(prefix)}(?:\.\w+)?)', out, re.M))
    mods.update(re.findall(rf'error:[^\n]*\b({re.escape(prefix)}(?:\.\w+)?)', out))
    for path_hit in re.findall(rf'({re.escape(prefix)}/[A-Za-z0-9_/]+)\.lean:\d+:\d+: error', out):
        mods.add(path_hit.replace('/', '.'))
    return sorted(mods)


def check_negative(args):
    if '--skip-negative' in args:
        print('INFO negative controls skipped (--skip-negative)', flush=True)
        return
    base_tmp = tempfile.mkdtemp(prefix='slhdsa-x86-base-')
    try:
        base_d = prepare_temp_copy(base_tmp)
        rb = run(['lake', 'build'], cwd=base_d, timeout=7200)
        step('negative control baseline (unmutated temp copy)', rb.returncode == 0,
             (rb.stdout.strip().splitlines() or [rb.stderr[-300:]])[-1])
    finally:
        shutil.rmtree(base_tmp, ignore_errors=True)

    controls = [
        ('permute code byte 700 flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'code', 700)),
        ('bcmp code byte 20 flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'bcmpCode', 20)),
        ('finish padding byte 0x1f flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'finishCode', 40)),
        ('rodata round-constant byte flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'rodata', 8 * 5 + 1)),
        ('spec rotation changed', '../../lean/Spec/Shake256.lean',
         lambda s: s.replace('#[0,1,62,28,27,', '#[0,1,61,28,27,', 1)),
    ]
    for name, path, fn in controls:
        tmp = tempfile.mkdtemp(prefix='slhdsa-x86-neg-')
        try:
            d = prepare_temp_copy(tmp)
            p = os.path.join(d, path)
            with open(p, 'r', encoding='utf-8') as f:
                s = f.read()
            s2 = fn(s)
            if s2 == s:
                step('negative control: ' + name, False, 'mutation did not apply')
                continue
            with open(p, 'w', encoding='utf-8') as f:
                f.write(s2)
            r = run(['lake', 'build'], cwd=d, timeout=7200)
            fail_mod = extract_failing_modules(r.stdout + '\n' + r.stderr, 'HarnessX86')
            step('negative control: ' + name, r.returncode != 0 and bool(fail_mod),
                 'build fails: %s' % (','.join(fail_mod[:6]) or 'NO_TARGET_MODULE'))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


def main():
    args = set(sys.argv[1:])
    try:
        with open(os.path.join(HERE, 'fixture.json'), 'r', encoding='utf-8') as f:
            fx = json.load(f)
        elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)
        check_build(fx, elf, args)
        check_hashes(fx, elf)
        check_code(elf)
        check_spec()
        check_live(elf)
        check_lean()
        check_forbidden()
        check_negative(args)
    except Exception as e:  # fail closed
        step('unexpected exception', False, repr(e))
    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
