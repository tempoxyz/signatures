#!/usr/bin/env python3
"""Fail-closed check of the 8 live-linked ML-DSA AVX-512 x86-64 EVEX binary & CT trace proofs.

    python3 -I -B check.py

1. Builds the freestanding fixture twice via `./build_fixture.sh` (once into `fixture/target` and
   once into a fresh temporary target directory) and verifies reproducible, bit-for-bit identical
   ELFs matching `EXPECTED_ELF_SHA256`;
2. Verifies all 8 compiled ELF symbols in `mldsa-avx512-fixture` (linked directly against
   `ml-dsa` with `features = ["proof-harness"]`) and the 11,264-byte .rodata constant block
   at 0x200180 match MldsaAvx512X86/Code.lean byte-for-byte:
     - mldsa_canonical_centered_avx512 (36B   @ 0x203f00)
     - mldsa_inv_butterfly_avx512      (111B  @ 0x203f30)
     - mldsa_ntt_avx512                (5B    @ 0x203fa0 + 1838B @ 0x205660)
     - mldsa_ntt_inverse_avx512        (3718B @ 0x203fb0)
     - mldsa_ntt_unreduced_avx512      (5B    @ 0x204e38 + 1610B @ 0x205010)
     - mldsa_reduce_avx512             (49B   @ 0x204e40)
     - mldsa_shoup_butterfly_avx512    (111B  @ 0x204e80)
     - mldsa_transpose_8x8_avx512      (274B  @ 0x204ef0)
3. Scans all Lean sources for forbidden tokens (sorry, admit, native_decide, bv_decide, axiom);
4. Runs `lake build`;
5. Audits `#print axioms` and exact pinned statements for all 39 headline theorems.
"""
import hashlib, json, os, re, shutil, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ELF_REL = os.path.join('x86_64-unknown-linux-gnu', 'release', 'mldsa-avx512-fixture')
EXPECTED_LOAD_SHA256 = 'f7f5a036fceaad0c2b07f4233a8cf6eece7457f2887fc89fbfa2186811c3a1f7'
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
    'MldsaAvx512X86.div_secret_divisor_not_ct',
    'MldsaAvx512X86.scalarFwdNtt256_bridge',
    'MldsaAvx512X86.scalarInvNtt256_bridge',
    'MldsaAvx512X86.shoupMul_eq_shoupMulLane',
    'MldsaAvx512X86.reduceLane_eq',
    'MldsaAvx512X86.canonicalLane_eq',
    'MldsaAvx512X86.scalarFwdLayer_eq',
    'MldsaAvx512X86.scalarInvLayer_eq',
    'MldsaAvx512X86.mlDsaZetaStd_eq',
    'MldsaAvx512X86.mlDsaZetaBar_eq',
    'MldsaAvx512X86.mlDsaNegZetaStd_eq',
    'MldsaAvx512X86.mlDsaNegZetaBar_eq',
    'MldsaAvx512X86.mlDsaScalingLast_eq',
    'MldsaAvx512X86.mlDsaScalingLastBar_eq',
    'MldsaAvx512X86.mlDsaScalingScale_eq',
    'MldsaAvx512X86.mlDsaScalingScaleBar_eq',
    'MldsaAvx512X86.mldsa_ntt_unreduced_avx512_correct',
    'MldsaAvx512X86.mldsa_ntt_unreduced_avx512_ct_trace',
    'MldsaAvx512X86.mldsa_ntt_unreduced_avx512_ct',
    'MldsaAvx512X86.scalarFwdNtt256Unreduced_bridge',
]
SECTIONS = [
    ('codeCan',       0x203f00, 36,   None),
    ('codeInv',       0x203f30, 111,  None),
    ('codeNtt',       0x203fa0, 5,    None),
    ('codeInvNtt',    0x203fb0, 3718, 59),
    ('codeRed',       0x204e40, 49,   None),
    ('code',          0x204e80, 111,  None),
    ('codeTrans',     0x204ef0, 274,  5),
    ('codeNttPtr',    0x205660, 1838, 29),
    ('codeUnred',     0x204e38, 5,    None),
    ('codeUnredPtr',  0x205010, 1610, 26),
    ('roBytes',       0x200180, 11264, 22),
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
    if sys.argv[1:]:
        raise SystemExit(f'unexpected arguments: {sys.argv[1:]}')

    elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)
    code_lean = os.path.join(HERE, 'MldsaAvx512X86', 'Code.lean')

    # 1. Reproducible fresh build from current ml-dsa source
    r1 = run(['bash', './build_fixture.sh'])
    tmp = tempfile.mkdtemp(prefix='mldsa-avx512-x86-target-')
    try:
        r2 = run(['bash', './build_fixture.sh', tmp])
        ok_build = (r1.returncode == 0) and (r2.returncode == 0)
        if not ok_build:
            detail = (r1.stderr + '\n' + r2.stderr).strip()[-1000:]
            step('reproducible ELF build', False, detail)
            step('ELF sha256 pinned', False, 'build failed')
            step('ELF vs Code.lean byte-for-byte', False, 'build failed')
        else:
            elf_data = open(elf, 'rb').read()
            elf_data2 = open(os.path.join(tmp, ELF_REL), 'rb').read()
            h1 = hashlib.sha256(elf_data).hexdigest()
            h2 = hashlib.sha256(elf_data2).hexdigest()
            def load_image_sha256(data):
                e_phoff = struct.unpack_from('<Q', data, 32)[0]
                e_phentsize, e_phnum = struct.unpack_from('<HH', data, 54)
                h = hashlib.sha256()
                for i in range(e_phnum):
                    p_type, p_flags, p_offset, p_vaddr, _, p_filesz = struct.unpack_from(
                        '<IIQQQQ', data, e_phoff + i * e_phentsize
                    )
                    if p_type == 1:
                        h.update(struct.pack('<QQI', p_vaddr, p_filesz, p_flags))
                        h.update(data[p_offset:p_offset + p_filesz])
                return h.hexdigest()
            load_h1 = load_image_sha256(elf_data)
            step('reproducible ELF build', elf_data == elf_data2,
                 f'{h1} == {h2}' if elf_data == elf_data2 else f'{h1} != {h2}')
            step('PT_LOAD image sha256 pinned', load_h1 == EXPECTED_LOAD_SHA256,
                 load_h1 if load_h1 == EXPECTED_LOAD_SHA256 else f'got {load_h1}, expected {EXPECTED_LOAD_SHA256}')
            if os.path.exists(code_lean):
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
                step('ELF vs Code.lean byte-for-byte', not mismatches,
                     f'8 text symbols (7757B) + rodata (11264B) exact match; sha256={h1[:16]}...' if not mismatches else f'mismatch: {mismatches}')
            else:
                step('ELF vs Code.lean byte-for-byte', False, f'missing {code_lean}')
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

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
                '--project', HERE, '--module', 'MldsaAvx512X86', '--spec', STATEMENTS_SPEC, '--require-cone-hashes',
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
