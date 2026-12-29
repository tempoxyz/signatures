#!/usr/bin/env python3
"""Fail-closed operand-form coverage & axiom checker for Janus vs shina-lab/sail-x86 cross-check.

1. Verifies pinned sail-x86 commit (518a8d48c2e6b5d776c0c260022957a08e38ae05).
2. Builds SailX86Crosscheck with lake build and audits #print axioms on all proven theorems.
3. Scans all Lean files in SailX86Crosscheck for forbidden tokens (comment-stripped).
4. Decodes 100% of instructions in ../lean-bin-x86/mldsa-ntt-x86/MldsaX86/Code.lean via Janus,
   classifying every instruction by BOTH mnemonic, width, AND exact operand form
   (reg-reg, reg-imm, mem-reg, mem-imm, reg-mem, etc.), and asserts every single executed
   operand form is covered by a proven janus_eq_sail_* theorem in Equiv.lean.
"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PROOFS_ROOT = os.path.realpath(os.path.join(HERE, '..'))
DEFAULT_SAIL_DIR = os.path.join(PROOFS_ROOT, '.tools', 'sail-x86')
FALLBACK_SAIL_DIR = '/home/hand/pyramid-workspace/tools/sail-x86'
SAIL_DIR = os.environ.get('SAIL_X86_DIR') or (
    DEFAULT_SAIL_DIR if os.path.exists(DEFAULT_SAIL_DIR) else FALLBACK_SAIL_DIR
)
MLDSA_BIN = os.path.realpath(os.path.join(HERE, '../lean-bin-x86/mldsa-ntt-x86'))

THEOREMS = [
    'SailX86Crosscheck.janus_eq_sail_eval_cc',
    'SailX86Crosscheck.janus_eq_sail_mov',
    'SailX86Crosscheck.janus_eq_sail_mov_reg_reg',
    'SailX86Crosscheck.janus_eq_sail_mov_mem_reg',
    'SailX86Crosscheck.janus_eq_sail_mov_mem_imm',
    'SailX86Crosscheck.janus_eq_sail_movsxd',
    'SailX86Crosscheck.janus_eq_sail_movzx',
    'SailX86Crosscheck.janus_eq_sail_movzx_mem',
    'SailX86Crosscheck.janus_eq_sail_add',
    'SailX86Crosscheck.janus_eq_sail_add_imm',
    'SailX86Crosscheck.janus_eq_sail_sub',
    'SailX86Crosscheck.janus_eq_sail_sub_imm',
    'SailX86Crosscheck.janus_eq_sail_and',
    'SailX86Crosscheck.janus_eq_sail_and_imm',
    'SailX86Crosscheck.janus_eq_sail_or',
    'SailX86Crosscheck.janus_eq_sail_xor',
    'SailX86Crosscheck.janus_eq_sail_cmp',
    'SailX86Crosscheck.janus_eq_sail_cmp_imm',
    'SailX86Crosscheck.janus_eq_sail_test',
    'SailX86Crosscheck.janus_eq_sail_test_imm',
    'SailX86Crosscheck.janus_eq_sail_dec',
    'SailX86Crosscheck.janus_eq_sail_not',
    'SailX86Crosscheck.janus_eq_sail_neg',
    'SailX86Crosscheck.janus_eq_sail_mov16',
    'SailX86Crosscheck.janus_eq_sail_imul',
    'SailX86Crosscheck.janus_eq_sail_imul_imm',
    'SailX86Crosscheck.janus_eq_sail_shl',
    'SailX86Crosscheck.janus_eq_sail_shr',
    'SailX86Crosscheck.janus_eq_sail_sar',
    'SailX86Crosscheck.janus_eq_sail_cmov',
    'SailX86Crosscheck.janus_eq_sail_setcc',
    'SailX86Crosscheck.janus_eq_sail_setcc_mem',
    'SailX86Crosscheck.janus_eq_sail_lea',
    'SailX86Crosscheck.janus_eq_sail_ret',
]

# Exact (mnemonic, width, operand-form) -> proven Equiv.lean theorem map.
PROVEN_FORMS = {
    'MOV.16(reg,imm)': 'janus_eq_sail_mov16',
    'MOV.32(reg,imm)': 'janus_eq_sail_mov',
    'MOV.64(reg,imm)': 'janus_eq_sail_mov',
    'MOV.32(reg,reg)': 'janus_eq_sail_mov_reg_reg',
    'MOV.64(reg,reg)': 'janus_eq_sail_mov_reg_reg',
    'MOV.8(mem,reg)': 'janus_eq_sail_mov_mem_reg',
    'MOV.32(mem,reg)': 'janus_eq_sail_mov_mem_reg',
    'MOV.64(mem,reg)': 'janus_eq_sail_mov_mem_reg',
    'MOV.8(mem,imm)': 'janus_eq_sail_mov_mem_imm',
    'MOV.32(mem,imm)': 'janus_eq_sail_mov_mem_imm',
    'MOV.64(mem,imm)': 'janus_eq_sail_mov_mem_imm',
    'MOVSXD.64<-32(reg,reg)': 'janus_eq_sail_movsxd',
    'MOVZX.32<-8(reg,reg)': 'janus_eq_sail_movzx',
    'MOVZX.32<-8(reg,mem)': 'janus_eq_sail_movzx_mem',
    'ADD.32(reg,reg)': 'janus_eq_sail_add',
    'ADD.64(reg,reg)': 'janus_eq_sail_add',
    'ADD.32(reg,imm)': 'janus_eq_sail_add_imm',
    'ADD.64(reg,imm)': 'janus_eq_sail_add_imm',
    'SUB.32(reg,reg)': 'janus_eq_sail_sub',
    'SUB.64(reg,reg)': 'janus_eq_sail_sub',
    'SUB.32(reg,imm)': 'janus_eq_sail_sub_imm',
    'SUB.64(reg,imm)': 'janus_eq_sail_sub_imm',
    'AND.32(reg,reg)': 'janus_eq_sail_and',
    'AND.64(reg,reg)': 'janus_eq_sail_and',
    'AND.32(reg,imm)': 'janus_eq_sail_and_imm',
    'AND.64(reg,imm)': 'janus_eq_sail_and_imm',
    'OR.32(reg,reg)': 'janus_eq_sail_or',
    'OR.64(reg,reg)': 'janus_eq_sail_or',
    'XOR.32(reg,reg)': 'janus_eq_sail_xor',
    'XOR.64(reg,reg)': 'janus_eq_sail_xor',
    'CMP.32(reg,reg)': 'janus_eq_sail_cmp',
    'CMP.64(reg,reg)': 'janus_eq_sail_cmp',
    'CMP.32(reg,imm)': 'janus_eq_sail_cmp_imm',
    'CMP.64(reg,imm)': 'janus_eq_sail_cmp_imm',
    'TEST.8(reg,reg)': 'janus_eq_sail_test',
    'TEST.32(reg,reg)': 'janus_eq_sail_test',
    'TEST.64(reg,reg)': 'janus_eq_sail_test',
    'TEST.8(reg,imm)': 'janus_eq_sail_test_imm',
    'TEST.32(reg,imm)': 'janus_eq_sail_test_imm',
    'TEST.64(reg,imm)': 'janus_eq_sail_test_imm',
    'DEC.32(reg)': 'janus_eq_sail_dec',
    'DEC.64(reg)': 'janus_eq_sail_dec',
    'NOT.32(reg)': 'janus_eq_sail_not',
    'NOT.64(reg)': 'janus_eq_sail_not',
    'NEG.32(reg)': 'janus_eq_sail_neg',
    'NEG.64(reg)': 'janus_eq_sail_neg',
    'IMUL.32(reg,reg,reg)': 'janus_eq_sail_imul',
    'IMUL.64(reg,reg,reg)': 'janus_eq_sail_imul',
    'IMUL.32(reg,reg,imm)': 'janus_eq_sail_imul_imm',
    'IMUL.64(reg,reg,imm)': 'janus_eq_sail_imul_imm',
    'SHL.32(reg,imm)': 'janus_eq_sail_shl',
    'SHL.64(reg,imm)': 'janus_eq_sail_shl',
    'SHR.32(reg,imm)': 'janus_eq_sail_shr',
    'SHR.64(reg,imm)': 'janus_eq_sail_shr',
    'SAR.32(reg,imm)': 'janus_eq_sail_sar',
    'SAR.64(reg,imm)': 'janus_eq_sail_sar',
    'CMOVcc.32(reg,reg)': 'janus_eq_sail_cmov',
    'CMOVcc.64(reg,reg)': 'janus_eq_sail_cmov',
    'SETcc(reg)': 'janus_eq_sail_setcc',
    'SETcc(mem)': 'janus_eq_sail_setcc_mem',
    'LEA.32(reg,mem)': 'janus_eq_sail_lea',
    'LEA.64(reg,mem)': 'janus_eq_sail_lea',
    'RET(0)': 'janus_eq_sail_ret',
}
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(
    r'\b(sorry|native_decide|bv_decide|admit|implemented_by|extern)\b|^\s*(private\s+)?axiom\s',
    re.M,
)

failures = []


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if src[i:i+2] == '/-':
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return ''.join(out)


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
    step('sail-x86 pin', r.returncode == 0 and actual == pinned, f'{actual} ({SAIL_DIR})')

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
    joined_out = re.sub(r'\s*\n\s+', ' ', r.stdout)
    found = {}
    for t in THEOREMS:
        mm = re.search(r"'%s' depends on axioms:\s*\[([^\]]*)\]" % re.escape(t), joined_out)
        nm = re.search(r"'%s' does not depend on any axioms" % re.escape(t), joined_out)
        found[t] = set(a.strip() for a in mm.group(1).split(',') if a.strip()) if mm else (set() if nm else None)
    ok = r.returncode == 0 and all(v is not None and v <= ALLOWED_AXIOMS for v in found.values())
    step('axiom audit', ok, f'{len(THEOREMS)} theorems audited; max axioms = {sorted(set().union(*(v or set() for v in found.values())))}')

    # 4. Forbidden tokens
    bad = []
    for root, _, files in os.walk(os.path.join(HERE, 'SailX86Crosscheck')):
        for fn in sorted(files):
            if not fn.endswith('.lean'):
                continue
            src = strip_lean_comments(open(os.path.join(root, fn)).read())
            if FORBIDDEN.search(src):
                bad.append(fn)
    step('no sorry/native_decide/bv_decide/axiom', not bad, ','.join(bad))

    # 5. Operand-form instruction coverage check over MldsaX86/Code.lean
    lean_probe = r'''
import MldsaX86.Code
open Janus.Amd64 MldsaX86

def fmtLoc : Loc → String
  | .reg _ => "reg"
  | .high _ => "high"
  | .mem _ => "mem"

def fmtSrc : Src → String
  | .loc l => fmtLoc l
  | .imm _ => "imm"

def fmtAlu : AluOp → String
  | .add => "ADD"
  | .sub => "SUB"
  | .and => "AND"
  | .or => "OR"
  | .xor => "XOR"
  | .cmp => "CMP"
  | op => reprStr op

def fmtSh : ShOp → String
  | .shl => "SHL"
  | .shr => "SHR"
  | .sar => "SAR"
  | op => reprStr op

def fmtUn : UnOp → String
  | .dec => "DEC"
  | .not => "NOT"
  | .neg => "NEG"
  | op => reprStr op

def classifyForm : Instr → String
  | .mov w d s => s!"MOV.{w}({fmtLoc d},{fmtSrc s})"
  | .movx true dw sw _ s => s!"MOVSXD.{dw}<-{sw}(reg,{fmtLoc s})"
  | .movx false dw sw _ s => s!"MOVZX.{dw}<-{sw}(reg,{fmtLoc s})"
  | .alu op w d s => s!"{fmtAlu op}.{w}({fmtLoc d},{fmtSrc s})"
  | .test w d s => s!"TEST.{w}({fmtLoc d},{fmtSrc s})"
  | .unary op w d => s!"{fmtUn op}.{w}({fmtLoc d})"
  | .imul w _ d s => s!"IMUL.{w}(reg,{fmtLoc d},{fmtSrc s})"
  | .shift op w d s => s!"{fmtSh op}.{w}({fmtLoc d},{fmtSrc s})"
  | .cmov _ w _ s => s!"CMOVcc.{w}(reg,{fmtLoc s})"
  | .setcc _ d => s!"SETcc({fmtLoc d})"
  | .lea w _ _ => s!"LEA.{w}(reg,mem)"
  | .ret n => s!"RET({n})"
  | other => s!"UNCOVERED({reprStr other})"

#eval do
  let mut total := 0
  let mut forms : List String := []
  for seg in program.segments do
    let bs : List Nat := Segment.bytes seg
    let mut off := 0
    while off < bs.length do
      match decode ((bs.drop off).take 15) with
      | some (i, n) =>
        let c := classifyForm i
        if !forms.contains c then forms := forms ++ [c]
        total := total + 1
        off := off + n
      | none =>
        IO.println s!"DECODE_FAIL {seg.name} {off}"
        return
  IO.println s!"SEGMENTS={program.segments.length}"
  IO.println s!"TOTAL={total}"
  IO.println ("FORMS=" ++ String.intercalate ";" forms)
'''
    r = run(['lake', 'env', 'lean', '--stdin'], cwd=MLDSA_BIN, input=lean_probe, timeout=120)
    m_seg = re.search(r'SEGMENTS=(\d+)', r.stdout)
    m_tot = re.search(r'TOTAL=(\d+)', r.stdout)
    m_frm = re.search(r'FORMS=([^\n]+)', r.stdout)
    assert m_seg and m_tot and m_frm and 'DECODE_FAIL' not in r.stdout, f"probe failed: {r.stdout}\n{r.stderr}"
    seg_count = int(m_seg.group(1))
    total_insns = int(m_tot.group(1))
    seen = [c for c in m_frm.group(1).split(';') if c]
    covered = [c for c in seen if c in PROVEN_FORMS]
    uncovered = [c for c in seen if c not in PROVEN_FORMS]
    # Verify every mapped theorem in PROVEN_FORMS was actually audited above!
    audited_short = {t.split('.')[-1] for t in THEOREMS}
    missing_audit = [f'{c}->{PROVEN_FORMS[c]}' for c in covered if PROVEN_FORMS[c] not in audited_short]
    step('100% Code.lean operand-form instruction coverage',
         r.returncode == 0 and seg_count > 0 and total_insns > 0 and len(uncovered) == 0 and len(missing_audit) == 0,
         f'{total_insns}/{total_insns} instructions across {seg_count} segments and {len(covered)}/{len(seen)} exact (mnemonic, width, operand-form) classes; uncovered={uncovered}; missing_audit={missing_audit}')

    print()
    print('ALL CROSS-CHECK GATES PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
