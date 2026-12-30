#!/usr/bin/env python3
"""End-to-end fail-closed check of all 6 RustCrypto ML-DSA x86-64 binary & CT trace proofs.

    python3 -I -B check.py [--skip-build] [--skip-negative]

1. builds the freestanding fixture (bound to ml-dsa crate) twice and requires identical ELFs
   whose loaded image and all 6 exported symbols match fixture.json;
2. regenerates MldsaX86/Code.lean from the ELF and requires byte-for-byte equality;
3. runs all 6 exported machine-code kernels natively against FIPS 204 Python references;
4. runs lake build and audits #print axioms of every headline correctness, non-vacuity, and CT theorem;
5. scans all Lean sources for forbidden tokens (sorry, admit, native_decide, bv_decide, axiom);
6. negative controls: flipping code bytes or mutating q in Spec.lean must make the build fail.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY_STATEMENTS = os.path.normpath(os.path.join(HERE, '..', '..', 'scripts', 'verify_statements.py'))
STATEMENTS_SPEC = os.path.join(HERE, 'statements.json')
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf, SYMBOLS  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/mldsa-ntt-x86-fixture'
HEADLINE = [
    'MldsaX86.mldsa_butterfly_correct',
    'MldsaX86.mldsa_high_bits_44_correct',
    'MldsaX86.mldsa_high_bits_6587_correct',
    'MldsaX86.mldsa_use_hint_44_correct',
    'MldsaX86.mldsa_use_hint_6587_correct',
    'MldsaX86.mldsa_mod_plus_minus_correct',
    'MldsaX86.mldsa_power2round_correct',
    'MldsaX86.mldsa_norm_reaches_correct',
    'MldsaX86.mldsa_elem_infinity_norm_correct',
    'MldsaX86.mldsa_elem_decompose_44_correct',
    'MldsaX86.mldsa_elem_decompose_65_87_correct',
    'MldsaX86.mldsa_butterfly_nonvacuous',
    'MldsaX86.mldsa_high_bits_44_nonvacuous',
    'MldsaX86.mldsa_high_bits_6587_nonvacuous',
    'MldsaX86.mldsa_use_hint_44_nonvacuous',
    'MldsaX86.mldsa_use_hint_6587_nonvacuous',
    'MldsaX86.mldsa_mod_plus_minus_nonvacuous',
    'MldsaX86.mldsa_power2round_nonvacuous',
    'MldsaX86.mldsa_elem_infinity_norm_nonvacuous',
    'MldsaX86.mldsa_elem_decompose_44_nonvacuous',
    'MldsaX86.mldsa_elem_decompose_65_87_nonvacuous',
    'MldsaX86.butterfly_ct_trace',
    'MldsaX86.high_bits_44_ct_trace',
    'MldsaX86.high_bits_6587_ct_trace',
    'MldsaX86.high_bits_ct_trace',
    'MldsaX86.use_hint_44_ct_trace',
    'MldsaX86.use_hint_6587_ct_trace',
    'MldsaX86.use_hint_ct_trace',
    'MldsaX86.mod_plus_minus_ct_trace',
    'MldsaX86.power2round_ct_trace',
    'MldsaX86.norm_reaches_ct_trace',
    'MldsaX86.elem_infinity_norm_ct_trace',
    'MldsaX86.elem_decompose_44_ct_trace',
    'MldsaX86.elem_decompose_65_87_ct_trace',
    'MldsaX86.div_secret_divisor_not_ct',
    'MldsaX86.q_mul_qinv_mod',
    'MldsaX86.reduce32Spec_eq_sub',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(
    r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s',
    re.M,
)

failures = []


def step(name, ok, detail=''):
    print(('PASS ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''))
    if not ok:
        failures.append(name)


def run(cmd, cwd=HERE, **kw):
    env = os.environ.copy()
    env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env.get('PATH', '')
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, **kw)


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def main():
    args = set(sys.argv[1:])
    fx = json.load(open(os.path.join(HERE, 'fixture.json')))
    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)

    # 1. Reproducible build
    if '--skip-build' not in args:
        r1 = run(['./build.sh'])
        tmp = tempfile.mkdtemp(prefix='mldsa-x86-target-')
        r2 = run(['./build.sh', tmp])
        ok = r1.returncode == 0 and r2.returncode == 0
        if not ok:
            print(r1.stderr[-2000:], r2.stderr[-2000:])
        h1 = sha(elf) if ok else None
        h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
        shutil.rmtree(tmp, ignore_errors=True)
        step('reproducible build', ok and h1 == h2, '%s / %s' % (h1, h2))

    info = load_elf(elf)
    step('elf sha256', info['elf_sha256'] == fx['elf_sha256'], info['elf_sha256'])
    step('load image sha256', info['load_sha256'] == fx['load_sha256'], info['load_sha256'])
    for sym in SYMBOLS:
        s = info['symbols'][sym]
        fs = fx['symbols'][sym]
        ok = (s['sym_addr'] == int(fs['symbol_addr'], 16)
              and len(s['code']) == fs['code_bytes']
              and s['code_sha256'] == fs['code_sha256'])
        step(f'symbol {sym}', ok, '%#x, %d bytes, %s' % (s['sym_addr'], len(s['code']), s['code_sha256'][:16]))

    # 2. Code.lean matches ELF
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_lean.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'MldsaX86', 'Code.lean')).read()
        step('Code.lean regenerated from ELF is identical', same)

    # 3. Native differential test across all 6 kernels
    r = run([sys.executable, '-I', '-B', 'gen/native_test.py', elf, '10000'])
    step('native test', r.returncode == 0, r.stdout.strip())

    # 4. Lean build and axiom audit
    r = run(['lake', 'build'], timeout=600)
    step('lake build', r.returncode == 0,
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])
    if not os.path.isfile(STATEMENTS_SPEC) or not os.path.isfile(VERIFY_STATEMENTS):
        step('statement-pinning & axiom audit', False, f'missing {STATEMENTS_SPEC} or {VERIFY_STATEMENTS}')
    else:
        spec = json.load(open(STATEMENTS_SPEC, encoding='utf-8'))
        pinned = set(spec.get('theorems', {}).keys())
        missing = [t for t in HEADLINE if t not in pinned]
        if missing:
            step('statement-pinning & axiom audit', False, f'statements.json missing: {missing}')
        else:
            cmd = [
                sys.executable, '-I', '-B', VERIFY_STATEMENTS,
                '--project', HERE, '--module', 'MldsaX86', '--spec', STATEMENTS_SPEC,
            ]
            for ax in sorted(ALLOWED_AXIOMS):
                cmd.extend(['--allow-axiom', ax])
            r = run(cmd, timeout=300)
            ok = (r.returncode == 0)
            detail = (
                f'{len(HEADLINE)} theorems pinned & audited (standard axioms only)'
                if ok else (r.stdout + r.stderr).strip()
            )
            step('statement-pinning & axiom audit', ok, detail)

    # 5. Forbidden constructs
    bad = []
    for fn in sorted(os.listdir(os.path.join(HERE, 'MldsaX86'))) + ['../MldsaX86.lean']:
        if not fn.endswith('.lean'):
            continue
        src = open(os.path.join(HERE, 'MldsaX86', fn)).read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 6. Negative controls
    if '--skip-negative' not in args:
        def mutate_code(s, var, idx):
            start = s.index(f'def {var} : List Nat := [')
            end = s.index(']', start)
            body = s[start:end]
            toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
            t = toks[idx]
            v = int(t.group(), 16) ^ 0x01
            body = body[:t.start()] + '0x%02x' % v + body[t.end():]
            return s[:start] + body + s[end:]

        def mutate_q(s):
            old = 'def q : Nat := 8380417'
            new = 'def q : Nat := 8380418'
            assert old in s, f'expected {old!r} in MldsaX86/Spec.lean'
            return s.replace(old, new, 1)

        controls = [
            ('butterfly code byte 0 flipped', 'MldsaX86/Code.lean', lambda s: mutate_code(s, 'code_butterfly', 0)),
            ('useHint44 code byte 10 flipped', 'MldsaX86/Code.lean', lambda s: mutate_code(s, 'code_useHint44', 10)),
            ('spec modulus mutated', 'MldsaX86/Spec.lean', mutate_q),
        ]
        janus_abs = os.path.realpath(os.path.join(HERE, '../../.tools/Janus'))
        d = tempfile.mkdtemp(prefix='mldsa-x86-neg-')
        try:
            for x in ['MldsaX86', 'MldsaX86.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
                src_p = os.path.join(HERE, x)
                if os.path.exists(src_p):
                    (shutil.copytree if os.path.isdir(src_p) else shutil.copy)(src_p, os.path.join(d, x))
            # Rewrite Janus path to resolved absolute path in BOTH lakefile.toml and lake-manifest.json
            # (read into variables first before writing).
            lf_path = os.path.join(d, 'lakefile.toml')
            lf_text = open(lf_path, encoding='utf-8').read()
            assert '../../.tools/Janus' in lf_text, 'expected ../../.tools/Janus in lakefile.toml'
            with open(lf_path, 'w', encoding='utf-8') as fh:
                fh.write(lf_text.replace('../../.tools/Janus', janus_abs))

            lm_path = os.path.join(d, 'lake-manifest.json')
            lm_text = open(lm_path, encoding='utf-8').read()
            assert '../../.tools/Janus' in lm_text, 'expected ../../.tools/Janus in lake-manifest.json'
            with open(lm_path, 'w', encoding='utf-8') as fh:
                fh.write(lm_text.replace('../../.tools/Janus', janus_abs))

            os.makedirs(os.path.join(d, '.lake'))
            shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(d, '.lake', 'build'))

            # Unmutated baseline build in the same temp dir must PASS (proving dependency resolution works).
            base_r = run(['lake', 'build'], cwd=d, timeout=600)
            step('negative control temp baseline passes', base_r.returncode == 0,
                 (base_r.stdout + base_r.stderr).strip().splitlines()[-1] if (base_r.stdout + base_r.stderr).strip() else '')

            for name, path, fn in controls:
                p = os.path.join(d, path)
                orig = open(p, encoding='utf-8').read()
                s2 = fn(orig)
                assert s2 != orig, name
                try:
                    with open(p, 'w', encoding='utf-8') as fh:
                        fh.write(s2)
                    r = run(['lake', 'build'], cwd=d, timeout=600)
                    combined = r.stdout + '\n' + r.stderr
                    failed_targets = re.findall(r'^-\s+(MldsaX86(?:\.[A-Za-z0-9_]+)?)\s*$', combined, re.M)
                    lean_errors = re.findall(r'error:\s*(MldsaX86/[A-Za-z0-9_]+\.lean:\d+:\d+:[^\n]*)', combined)
                    dep_err = any(tok in combined.lower() for tok in (
                        'unknown package', 'missing package', 'failed to fetch',
                        'no such file or directory', 'manifest',
                    ))
                    ok = (r.returncode != 0) and bool(failed_targets) and bool(lean_errors) and not dep_err
                    step('negative control: ' + name, ok,
                         f'failed in {failed_targets} ({lean_errors[0]})' if (failed_targets and lean_errors) else combined.strip()[-200:])
                finally:
                    with open(p, 'w', encoding='utf-8') as fh:
                        fh.write(orig)
        finally:
            shutil.rmtree(d, ignore_errors=True)

    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
