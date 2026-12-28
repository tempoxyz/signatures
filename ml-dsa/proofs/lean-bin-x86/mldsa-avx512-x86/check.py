#!/usr/bin/env python3
"""Fail-closed check of the ML-DSA AVX-512 Shoup butterfly x86-64 EVEX binary & CT trace proof.

    python3 -I -B check.py

1. Verifies the compiled ELF symbol `mldsa_shoup_butterfly_avx512` (111 bytes at 0x201250)
   and .rodata constants (0x2001b8..-Q, 0x2001c0..0xFFFFFFFF00000000) match MldsaAvx512X86/Code.lean;
2. Runs `lake build` and audits `#print axioms` for every headline theorem (strictly standard axioms);
3. Scans all Lean sources for forbidden tokens (sorry, admit, native_decide, bv_decide, axiom).
"""
import hashlib, os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
HEADLINE = [
    'MldsaAvx512X86.shoupMul_int_eq',
    'MldsaAvx512X86.mldsa_shoup_butterfly_avx512_correct',
    'MldsaAvx512X86.mldsa_shoup_butterfly_avx512_ct_trace',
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
    # 1. Verify ELF .text (111B @ 0x201250) and .rodata (16B @ 0x2001b8) match Code.lean byte-for-byte
    elf = os.path.join(HERE, 'fixture', 'target', 'x86_64-unknown-linux-gnu', 'release', 'mldsa-avx512-fixture')
    code_lean = os.path.join(HERE, 'MldsaAvx512X86', 'Code.lean')
    if os.path.exists(elf) and os.path.exists(code_lean):
        elf_data = open(elf, 'rb').read()
        code_src = open(code_lean, 'r', encoding='utf-8').read()
        def parse_bytes(def_name):
            m = re.search(rf'def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]', code_src, re.S)
            if not m:
                raise ValueError(f'missing {def_name}')
            return bytes(int(x, 16) for x in re.findall(r'0x[0-9a-fA-F]+', m.group(1)))
        def extract_elf(vaddr, length):
            e_phoff = struct.unpack_from('<Q', elf_data, 32)[0]
            e_phentsize, e_phnum = struct.unpack_from('<HH', elf_data, 54)
            for i in range(e_phnum):
                p_type, _, p_offset, p_vaddr, _, p_filesz = struct.unpack_from('<IIQQQQ', elf_data, e_phoff + i * e_phentsize)
                if p_type == 1 and p_vaddr <= vaddr and vaddr + length <= p_vaddr + p_filesz:
                    return elf_data[p_offset + (vaddr - p_vaddr):p_offset + (vaddr - p_vaddr) + length]
            raise ValueError(f'vaddr {hex(vaddr)} not mapped')
        ok_bytes = (extract_elf(0x201250, 111) == parse_bytes('code') and extract_elf(0x2001B8, 16) == parse_bytes('roBytes'))
        h = hashlib.sha256(elf_data).hexdigest()
        step('ELF vs Code.lean byte-for-byte', ok_bytes, f'text=111B rodata=16B sha256={h[:16]}...')
    else:
        step('ELF vs Code.lean byte-for-byte', False, f'missing {elf} or {code_lean}')

    # 2. Scan Lean sources for forbidden tokens
    bad = []
    for root, _, files in os.walk(os.path.join(HERE, 'MldsaAvx512X86')):
        for fn in sorted(files):
            if fn.endswith('.lean'):
                p = os.path.join(root, fn)
                m = FORBIDDEN.search(open(p).read())
                if m:
                    bad.append(f'{fn}:{m.group(0)}')
    step('forbidden token scan', not bad, ', '.join(bad) if bad else 'clean')

    # 3. lake build
    r = run(['lake', 'build'])
    step('lake build', r.returncode == 0, r.stderr.strip().splitlines()[-1] if r.returncode else 'ok')

    # 4. Axiom audit
    script = 'import MldsaAvx512X86\n' + '\n'.join(f'#print axioms {t}' for t in HEADLINE) + '\n'
    r = run(['lake', 'env', 'lean', '--stdin'], input=script)
    ok_ax = (r.returncode == 0)
    details = []
    for t in HEADLINE:
        m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", r.stdout)
        if not m:
            ok_ax = False
            details.append(f'{t}:MISSING')
        else:
            axs = {a.strip() for a in m.group(1).split(',') if a.strip()}
            extra = axs - ALLOWED_AXIOMS
            if extra:
                ok_ax = False
                details.append(f'{t}:EXTRA({extra})')
            else:
                details.append(f'{t}:{sorted(axs)}')
    step('axiom audit', ok_ax, '; '.join(details))

    sys.exit(1 if failures else 0)

if __name__ == '__main__':
    main()
