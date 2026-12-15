#!/usr/bin/env python3
"""Fail-closed coverage & axiom checker for Janus vs shina-lab/sail-x86 cross-check.

1. Verifies pinned sail-x86 commit (518a8d48c2e6b5d776c0c260022957a08e38ae05).
2. Builds SailX86Crosscheck with lake build and audits #print axioms on all 20 theorems.
3. Scans all Lean files in SailX86Crosscheck for forbidden tokens.
4. Decodes 100% of instructions in ../lean-bin-x86/mldsa-ntt-x86/MldsaX86/Code.lean via Janus
   and asserts 100% of executed instruction classes are covered by proven janus_eq_sail_* theorems.
"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SAIL_DIR = '/home/hand/pyramid-workspace/tools/sail-x86'
MLDSA_BIN = os.path.realpath(os.path.join(HERE, '../lean-bin-x86/mldsa-ntt-x86'))

THEOREMS = [
    'SailX86Crosscheck.janus_eq_sail_eval_cc',
    'SailX86Crosscheck.janus_eq_sail_mov',
    'SailX86Crosscheck.janus_eq_sail_movsxd',
    'SailX86Crosscheck.janus_eq_sail_movzx',
    'SailX86Crosscheck.janus_eq_sail_add',
    'SailX86Crosscheck.janus_eq_sail_sub',
    'SailX86Crosscheck.janus_eq_sail_and',
    'SailX86Crosscheck.janus_eq_sail_or',
    'SailX86Crosscheck.janus_eq_sail_xor',
    'SailX86Crosscheck.janus_eq_sail_cmp',
    'SailX86Crosscheck.janus_eq_sail_test',
    'SailX86Crosscheck.janus_eq_sail_dec',
    'SailX86Crosscheck.janus_eq_sail_imul',
    'SailX86Crosscheck.janus_eq_sail_shl',
    'SailX86Crosscheck.janus_eq_sail_shr',
    'SailX86Crosscheck.janus_eq_sail_sar',
    'SailX86Crosscheck.janus_eq_sail_cmov',
    'SailX86Crosscheck.janus_eq_sail_setcc',
    'SailX86Crosscheck.janus_eq_sail_lea',
    'SailX86Crosscheck.janus_eq_sail_ret',
]
PROVEN_CLASSES = {
    'MOV': 'janus_eq_sail_mov',
    'MOVSXD': 'janus_eq_sail_movsxd',
    'MOVZX': 'janus_eq_sail_movzx',
    'ADD': 'janus_eq_sail_add',
    'SUB': 'janus_eq_sail_sub',
    'AND': 'janus_eq_sail_and',
    'OR': 'janus_eq_sail_or',
    'XOR': 'janus_eq_sail_xor',
    'CMP': 'janus_eq_sail_cmp',
    'TEST': 'janus_eq_sail_test',
    'DEC': 'janus_eq_sail_dec',
    'IMUL': 'janus_eq_sail_imul',
    'SHL': 'janus_eq_sail_shl',
    'SHR': 'janus_eq_sail_shr',
    'SAR': 'janus_eq_sail_sar',
    'CMOVcc': 'janus_eq_sail_cmov',
    'SETcc': 'janus_eq_sail_setcc',
    'LEA': 'janus_eq_sail_lea',
    'RET': 'janus_eq_sail_ret',
}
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


def main():
    # 1. Check pinned sail-x86 commit
    pinned = open(os.path.join(HERE, 'sail-x86.rev')).read().strip()
    r = run(['git', '-C', SAIL_DIR, 'rev-parse', 'HEAD'])
    actual = r.stdout.strip()
    step('sail-x86 pin', r.returncode == 0 and actual == pinned, actual)

    # 2. Build SailX86Crosscheck
    r = run(['lake', 'build'], timeout=300)
    step('lake build', r.returncode == 0,
         r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-500:])

    # 3. Axiom audit
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('import SailX86Crosscheck\n' + ''.join('#print axioms %s\n' % t for t in THEOREMS))
        aux = f.name
    r = run(['lake', 'env', 'lean', aux], timeout=120)
    os.unlink(aux)
    found = {}
    for t in THEOREMS:
        mm = re.search(r"'%s' depends on axioms: \[(.*?)\]" % re.escape(t), r.stdout)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), r.stdout)
        found[t] = set(a.strip() for a in mm.group(1).split(',') if a.strip()) if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit', ok, f'{len(THEOREMS)} theorems audited; max axioms = {sorted(set().union(*(v or set() for v in found.values())))}')

    # 4. Forbidden tokens
    bad = []
    for root, _, files in os.walk(os.path.join(HERE, 'SailX86Crosscheck')):
        for fn in sorted(files):
            if not fn.endswith('.lean'):
                continue
            src = open(os.path.join(root, fn)).read()
            src = re.sub(r'/-.*?-/', '', src, flags=re.S)
            src = re.sub(r'--[^\n]*', '', src)
            if FORBIDDEN.search(src):
                bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 5. 100% instruction coverage check over MldsaX86/Code.lean
    lean_probe = r'''
import MldsaX86.Code
open Janus.Amd64 MldsaX86

def classify : Instr → String
  | .mov _ _ _ => "MOV"
  | .movx true _ _ _ _ => "MOVSXD"
  | .movx false _ _ _ _ => "MOVZX"
  | .alu .add _ _ _ => "ADD"
  | .alu .sub _ _ _ => "SUB"
  | .alu .and _ _ _ => "AND"
  | .alu .or _ _ _ => "OR"
  | .alu .xor _ _ _ => "XOR"
  | .alu .cmp _ _ _ => "CMP"
  | .test _ _ _ => "TEST"
  | .unary .dec _ _ => "DEC"
  | .imul _ _ _ _ => "IMUL"
  | .shift .shl _ _ _ => "SHL"
  | .shift .shr _ _ _ => "SHR"
  | .shift .sar _ _ _ => "SAR"
  | .cmov _ _ _ _ => "CMOVcc"
  | .setcc _ _ => "SETcc"
  | .lea _ _ _ => "LEA"
  | .ret _ => "RET"
  | _ => "UNCOVERED"

#eval do
  let mut total := 0
  let mut classes : List String := []
  for seg in program.segments do
    let bs : List Nat := Segment.bytes seg
    let mut off := 0
    while off < bs.length do
      match decode ((bs.drop off).take 15) with
      | some (i, n) =>
        let c := classify i
        if !classes.contains c then classes := classes ++ [c]
        total := total + 1
        off := off + n
      | none =>
        IO.println s!"DECODE_FAIL {seg.name} {off}"
        return
  IO.println s!"TOTAL={total}"
  IO.println ("CLASSES=" ++ String.intercalate "," classes)
'''
    r = run(['lake', 'env', 'lean', '--stdin'], cwd=MLDSA_BIN, input=lean_probe, timeout=120)
    m_tot = re.search(r'TOTAL=(\d+)', r.stdout)
    m_cls = re.search(r'CLASSES=([^\n]+)', r.stdout)
    assert m_tot and m_cls, f"probe failed: {r.stdout}\n{r.stderr}"
    total_insns = int(m_tot.group(1))
    seen = [c for c in m_cls.group(1).split(',') if c]
    uncovered = [c for c in seen if c not in PROVEN_CLASSES]
    step('100% Code.lean instruction coverage',
         r.returncode == 0 and len(uncovered) == 0 and total_insns == 109,
         f'{total_insns}/{total_insns} instructions across {len(seen)} classes ({", ".join(seen)}); uncovered={uncovered}')

    print()
    print('ALL CROSS-CHECK GATES PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
