#!/usr/bin/env python3
"""End-to-end check of the live RustCrypto slh-dsa x86-64 binary correctness and CT trace proof.

Run from anywhere:
    python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py [--skip-build] [--skip-negative]

1. Builds the freestanding no_std RustCrypto slh-dsa fixture twice (two target directories)
   and requires bit-for-bit identical ELFs matching fixture.json;
2. Regenerates SlhDsaRustCrypto/Code.lean from the compiled ELF and requires exact equality;
3. Runs the exact ELF bytes natively against the Python reference (3,029 cases incl. all 512 bit flips);
4. Verifies the pinned Janus checkout rev, builds the Lean 4 project (v4.34.1 + Janus), and audits
   #print axioms of all headline theorems strictly to subsets of {propext, Classical.choice, Quot.sound};
5. Rejects sorry / admit / native_decide / bv_decide / axiom / implemented_by / extern;
6. Negative controls: verifies an unmutated temp copy builds cleanly, then mutates code bytes and
   Spec.lean and requires each mutation to fail specifically inside SlhDsaRustCrypto.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JANUS_ABS = os.path.abspath(os.path.join(HERE, '..', '..', '.tools', 'Janus'))
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/slhdsa-rustcrypto-x86-fixture'
HEADLINE = [
    'SlhDsaRustCrypto.sk_ct_eq_correct',
    'SlhDsaRustCrypto.sk_ct_eq_trace',
    'SlhDsaRustCrypto.ct_trace_eq',
    'SlhDsaRustCrypto.sk_ct_eq_nonvacuous',
    'SlhDsaRustCrypto.ct_trace_eq_nonvacuous',
    'SlhDsaRustCrypto.CtTrace.runTrace_agrees_with_run',
    'SlhDsaRustCrypto.CtTrace.div_secret_divisor_not_ct',
    'SlhDsaRustCrypto.runSym_sound',
    'SlhDsaRustCrypto.checkSym_ok',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(
    r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s',
    re.M,
)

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
    env['CARGO_NET_GIT_FETCH_WITH_CLI'] = 'true'
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, **kw)


def sha(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def rewrite_text_file(path, old, new):
    with open(path, 'r', encoding='utf-8') as f:
        content = f.read()
    if old not in content:
        raise RuntimeError(f'expected {old!r} in {path}')
    updated = content.replace(old, new)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(updated)


def prepare_temp_copy(dst):
    for x in ['SlhDsaRustCrypto', 'SlhDsaRustCrypto.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
        src_p = os.path.join(HERE, x)
        dst_p = os.path.join(dst, x)
        (shutil.copytree if os.path.isdir(src_p) else shutil.copy)(src_p, dst_p)
    os.makedirs(os.path.join(dst, '.lake'))
    shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(dst, '.lake', 'build'))
    os.symlink(os.path.join(HERE, '.lake', 'packages'), os.path.join(dst, '.lake', 'packages'))
    # Read into memory FIRST, rewrite relative Janus path to resolved absolute path, then write back.
    rewrite_text_file(os.path.join(dst, 'lakefile.toml'), '../../.tools/Janus', JANUS_ABS)
    rewrite_text_file(os.path.join(dst, 'lake-manifest.json'), '../../.tools/Janus', JANUS_ABS)


def extract_failing_modules(out, prefix):
    mods = set(re.findall(rf'^- ({re.escape(prefix)}(?:\.\w+)?)', out, re.M))
    mods.update(re.findall(rf'error:[^\n]*\b({re.escape(prefix)}(?:\.\w+)?)', out))
    for path_hit in re.findall(rf'({re.escape(prefix)}/[A-Za-z0-9_/]+)\.lean:\d+:\d+: error', out):
        mods.add(path_hit.replace('/', '.'))
    mods.update(re.findall(rf'Building ({re.escape(prefix)}(?:\.\w+)?)\b[^\n]*\n(?:.*\n)?error:', out))
    return sorted(mods)


def main():
    args = set(sys.argv[1:])
    with open(os.path.join(HERE, 'fixture.json'), 'r', encoding='utf-8') as f:
        fx = json.load(f)
    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)

    # 1. Reproducible double-build
    if '--skip-build' not in args:
        r1 = run(['bash', './build.sh'])
        tmp = tempfile.mkdtemp(prefix='slhdsa-rc-target-')
        try:
            r2 = run(['bash', './build.sh', tmp])
            ok = r1.returncode == 0 and r2.returncode == 0
            if not ok:
                print(r1.stderr[-2000:], r2.stderr[-2000:])
            h1 = sha(elf) if ok else None
            h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        step('reproducible build', ok and h1 == h2 and h1 is not None, '%s / %s' % (h1, h2))

    info = load_elf(elf)
    step('load image sha256 (allocated sections)', info['load_sha256'] == fx['load_sha256'],
         '%s (whole ELF %s)' % (info['load_sha256'], info['elf_sha256']))
    step('symbol address/size',
         info['sym_addr'] == int(fx['symbol_addr'], 16) and len(info['code']) == fx['code_bytes'],
         '%#x, %d bytes' % (info['sym_addr'], len(info['code'])))
    step('code sha256', info['code_sha256'] == fx['code_sha256'], info['code_sha256'])
    od = run(['objdump', '-d', '--start-address=%#x' % info['sym_addr'],
              '--stop-address=%#x' % (info['sym_addr'] + len(info['code'])), elf])
    n_insn = len(re.findall(r'^\s+[0-9a-f]+:\t', od.stdout, re.M)) if od.returncode == 0 else -1
    step('instruction count (objdump)', n_insn == fx['instructions'], str(n_insn))

    janus_head = run(['git', '-C', JANUS_ABS, 'rev-parse', 'HEAD'])
    step('Janus revision pinned',
         janus_head.returncode == 0 and janus_head.stdout.strip() == fx['janus_rev'],
         janus_head.stdout.strip() or janus_head.stderr.strip())

    # 2. Code.lean matches ELF
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_lean.py', elf, out])
        same = (
            r.returncode == 0
            and open(out, 'r', encoding='utf-8').read()
            == open(os.path.join(HERE, 'SlhDsaRustCrypto', 'Code.lean'), 'r', encoding='utf-8').read()
        )
        step('Code.lean regenerated from ELF is identical', same)

    # 3. Native differential test
    r = run([sys.executable, '-I', '-B', 'gen/native_test.py', elf, '1000'])
    step('native test', r.returncode == 0, r.stdout.strip() or r.stderr[-500:])

    # 4. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=3600)
    step('lake build', r.returncode == 0 and 'error' not in r.stdout.lower().replace('errors: 0', ''),
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])

    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
        f.write('import SlhDsaRustCrypto\n' + ''.join('#print axioms %s\n' % t for t in HEADLINE))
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

    # 5. Forbidden constructs
    bad = []
    for fn in sorted(os.listdir(os.path.join(HERE, 'SlhDsaRustCrypto'))) + ['../SlhDsaRustCrypto.lean']:
        if not fn.endswith('.lean'):
            continue
        with open(os.path.join(HERE, 'SlhDsaRustCrypto', fn), 'r', encoding='utf-8') as f:
            src = f.read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/admit/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 6. Negative controls
    if '--skip-negative' not in args:
        # 6a. Unmutated baseline build in the exact same temp copy layout must PASS.
        base_d = tempfile.mkdtemp(prefix='slhdsa-rc-base-')
        try:
            prepare_temp_copy(base_d)
            rb = run(['lake', 'build'], cwd=base_d, timeout=3600)
            step('negative control baseline (unmutated temp copy)', rb.returncode == 0,
                 (rb.stdout.strip().splitlines() or [rb.stderr[-300:]])[-1])
        finally:
            shutil.rmtree(base_d, ignore_errors=True)

        def mutate_code(s, idx):
            start = s.index('def code : List Nat := [')
            end = s.index(']', start)
            body = s[start:end]
            toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
            t = toks[idx]
            v = int(t.group(), 16) ^ 0x01
            body = body[:t.start()] + '0x%02x' % v + body[t.end():]
            return s[:start] + body + s[end:]

        controls = [
            ('code byte 0 flipped', 'SlhDsaRustCrypto/Code.lean', lambda s: mutate_code(s, 0)),
            ('code byte 100 flipped', 'SlhDsaRustCrypto/Code.lean', lambda s: mutate_code(s, 100)),
            ('ret byte 277 flipped', 'SlhDsaRustCrypto/Code.lean', lambda s: mutate_code(s, 277)),
            ('spec skLen mutated (64 -> 63)', 'SlhDsaRustCrypto/Spec.lean',
             lambda s: s.replace('def skLen : Nat := 64', 'def skLen : Nat := 63', 1)),
        ]
        for name, path, fn in controls:
            d = tempfile.mkdtemp(prefix='slhdsa-rc-neg-')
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
                fail_mod = extract_failing_modules(r.stdout + '\n' + r.stderr, 'SlhDsaRustCrypto')
                step('negative control: ' + name, r.returncode != 0 and bool(fail_mod),
                     'build fails in %s' % (','.join(fail_mod) or 'NO_TARGET_MODULE'))
            finally:
                shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
