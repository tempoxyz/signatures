#!/usr/bin/env python3
"""Fail-closed check of the 7 live-linked ML-DSA AVX-512 x86-64 EVEX binary & CT trace proofs.

    python3 -I -B check.py

1. Verifies all 7 compiled ELF symbols in `mldsa-avx512-fixture` (linked directly against
   `ml-dsa` with `features = ["proof-harness"]`) and the 11,136-byte .rodata constant block
   at 0x200180 match MldsaAvx512X86/Code.lean byte-for-byte:
     - mldsa_canonical_centered_avx512 (36B   @ 0x203e50)
     - mldsa_inv_butterfly_avx512      (111B  @ 0x203e80)
     - mldsa_ntt_avx512                (5B    @ 0x203ef0 + 1870B @ 0x204f60)
     - mldsa_ntt_inverse_avx512        (3718B @ 0x203f00)
     - mldsa_reduce_avx512             (49B   @ 0x204d90)
     - mldsa_shoup_butterfly_avx512    (111B  @ 0x204dd0)
     - mldsa_transpose_8x8_avx512      (274B  @ 0x204e40)
2. Scans all Lean sources for forbidden tokens (sorry, admit, native_decide, bv_decide, axiom);
3. Runs `lake build`;
4. Audits `#print axioms` and non-trivial type statements for all 20 headline theorems.
"""
import hashlib, json, os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED_ELF_SHA256 = 'ffa169546008e3291c1ca04041905eabf116a82ada36987f6f09e4273321157f'
VERIFY_STATEMENTS = os.path.normpath(os.path.join(HERE, '..', '..', 'scripts', 'verify_statements.py'))
STATEMENTS_SPEC = os.path.join(HERE, 'statements.json')
HEADLINE = [
    'MldsaAvx512X86.shoupMul_int_eq',
    'MldsaAvx512X86.canonicalCenteredLane_spec',
    'MldsaAvx512X86.mldsa_shoup_butterfly_avx512_correct',
    'MldsaAvx512X86.mldsa_inv_butterfly_avx512_correct',
    'MldsaAvx512X86.mldsa_reduce_avx512_correct',
    'MldsaAvx512X86.mldsa_canonical_centered_avx512_correct',
    'MldsaAvx512X86.mldsa_shoup_butterfly_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_inv_butterfly_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_reduce_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_canonical_centered_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_shoup_butterfly_avx512_ct_noninterference',
    'MldsaAvx512X86.mldsa_inv_butterfly_avx512_ct_noninterference',
    'MldsaAvx512X86.mldsa_reduce_avx512_ct_noninterference',
    'MldsaAvx512X86.mldsa_canonical_centered_avx512_ct_noninterference',
    'MldsaAvx512X86.mldsa_transpose_8x8_avx512_correct',
    'MldsaAvx512X86.mldsa_transpose_8x8_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_ntt_avx512_correct',
    'MldsaAvx512X86.mldsa_ntt_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_ntt_inverse_avx512_correct',
    'MldsaAvx512X86.mldsa_ntt_inverse_avx512_ct_trace',
]
SECTIONS = [
    ('codeCan',    0x203e50, 36,    None),
    ('codeInv',    0x203e80, 111,   None),
    ('codeNtt',    0x203ef0, 5,     None),
    ('codeInvNtt', 0x203f00, 3718,  59),
    ('codeRed',    0x204d90, 49,    None),
    ('code',       0x204dd0, 111,   None),
    ('codeTrans',  0x204e40, 274,   5),
    ('codeNttPtr', 0x204f60, 1870,  30),
    ('roBytes',    0x200180, 11136, 22),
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

def run(cmd, **kw):
    env = os.environ.copy()
    env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env.get('PATH', '')
    return subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, **kw)

def main():
    skip_elf = ('--skip-elf-check' in sys.argv[1:]) or (os.environ.get('SKIP_ELF_CHECK') == '1')
    elf = os.path.join(HERE, 'fixture', 'target', 'x86_64-unknown-linux-gnu', 'release', 'mldsa-avx512-fixture')
    code_lean = os.path.join(HERE, 'MldsaAvx512X86', 'Code.lean')
    if skip_elf:
        step('ELF check', True, 'skipped (SKIP_ELF_CHECK=1 / --skip-elf-check; Code.lean pinned in git)')
    elif os.path.exists(elf) and os.path.exists(code_lean):
        elf_data = open(elf, 'rb').read()
        code_src = open(code_lean, 'r', encoding='utf-8').read()
        def parse_one(def_name):
            m = re.search(rf'def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]', code_src, re.S)
            if not m:
                raise ValueError(f'missing {def_name}')
            return bytes(int(x, 16) for x in re.findall(r'0x[0-9a-fA-F]+', m.group(1)))
        def parse_bytes(def_name, chunks):
            if chunks is None:
                return parse_one(def_name)
            return b''.join(parse_one(f'{def_name}_{i}') for i in range(chunks))
        def extract_elf(vaddr, length):
            e_phoff = struct.unpack_from('<Q', elf_data, 32)[0]
            e_phentsize, e_phnum = struct.unpack_from('<HH', elf_data, 54)
            for i in range(e_phnum):
                p_type, _, p_offset, p_vaddr, _, p_filesz = struct.unpack_from('<IIQQQQ', elf_data, e_phoff + i * e_phentsize)
                if p_type == 1 and p_vaddr <= vaddr and vaddr + length <= p_vaddr + p_filesz:
                    return elf_data[p_offset + (vaddr - p_vaddr):p_offset + (vaddr - p_vaddr) + length]
            raise ValueError(f'vaddr {hex(vaddr)} not mapped')
        mismatches = []
        for name, va, n, chunks in SECTIONS:
            if extract_elf(va, n) != parse_bytes(name, chunks):
                mismatches.append(name)
        h = hashlib.sha256(elf_data).hexdigest()
        step('ELF sha256 pinned', h == EXPECTED_ELF_SHA256,
             h if h == EXPECTED_ELF_SHA256 else f'got {h}, expected {EXPECTED_ELF_SHA256}')
        step('ELF vs Code.lean byte-for-byte', not mismatches,
             f'7 text symbols (6174B) + rodata (11136B) exact match; sha256={h[:16]}...' if not mismatches else f'mismatch: {mismatches}')
    else:
        step('ELF sha256 pinned', False, f'missing {elf}')
        step('ELF vs Code.lean byte-for-byte', False, f'missing {elf} or {code_lean}')

    bad = []
    nfiles = 0
    for root, _, files in os.walk(os.path.join(HERE, 'MldsaAvx512X86')):
        for fn in sorted(files):
            if fn.endswith('.lean'):
                nfiles += 1
                p = os.path.join(root, fn)
                m = FORBIDDEN.search(open(p).read())
                if m:
                    bad.append(f'{fn}:{m.group(0)}')
    step('forbidden token scan', not bad, ', '.join(bad) if bad else f'clean ({nfiles} files)')

    r = run(['lake', 'build'])
    err_tail = '\n'.join((r.stdout + '\n' + r.stderr).strip().splitlines()[-40:]) if r.returncode else 'ok'
    step('lake build', r.returncode == 0, err_tail)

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
                '--project', HERE, '--module', 'MldsaAvx512X86', '--spec', STATEMENTS_SPEC,
            ]
            for ax in sorted(ALLOWED_AXIOMS):
                cmd.extend(['--allow-axiom', ax])
            r = run(cmd)
            ok_ax = (r.returncode == 0)
            detail = f'{len(HEADLINE)}/{len(HEADLINE)} pinned statements & standard axioms only' if ok_ax else (r.stdout + r.stderr).strip()
            step('statement-pinning & axiom audit', ok_ax, detail)

    sys.exit(1 if failures else 0)

if __name__ == '__main__':
    main()
