/-
Faithful Lean 4 transcription of shina-lab/sail-x86
(commit 518a8d48c2e6b5d776c0c260022957a08e38ae05)
for every x86-64 instruction class executed by the verified RustCrypto ML-DSA ELF kernels.

Citations refer to files in shina-lab/sail-x86 (cloned to ml-dsa/proofs/.tools/sail-x86 via setup-sail-x86.sh) under model/:
- rflags.sail: lines 99-153, 191-222 (update_SF_ZF_PF, update_flags_add, update_flags_sub,
  update_flags_sub_no_cf, eval_cc, update_flags_logic)
- insn_alu.sail: lines 9-53 (alu_compute: ADD, OR, AND, SUB, XOR, CMP)
- insn_groups.sail: lines 14-18 (exec_dec), 481-496 (exec_shift_rm: SHL, SHR, SAR)
- insn_baseline.sail: MOV, MOVSXD, MOVZX, TEST, IMUL, CMOVcc, SETcc, LEA, RET
- regs.sail: 32-bit GPR write zero-extension to 64 bits
-/
import Janus.Amd64.Exec

namespace SailX86Crosscheck

/-- Sail RFLAGS status bits (rflags.sail:6-11). -/
structure SailFlags where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
deriving Repr, DecidableEq, Inhabited

/-- Sail eval_cc (rflags.sail:191-212) over all 16 condition codes 0..15. -/
def sailEvalCC (cc : Nat) (cf pf zf sf of : Bool) : Bool :=
  let sf_ne_of := sf != of
  match cc with
  | 0  => of
  | 1  => !of
  | 2  => cf
  | 3  => !cf
  | 4  => zf
  | 5  => !zf
  | 6  => cf || zf
  | 7  => !(cf || zf)
  | 8  => sf
  | 9  => !sf
  | 10 => pf
  | 11 => !pf
  | 12 => sf_ne_of
  | 13 => !sf_ne_of
  | 14 => zf || sf_ne_of
  | _  => !(zf || sf_ne_of)

/-- Sail update_flags_add (rflags.sail:128-139) for CF, ZF, SF. -/
def sailAdd {w : Nat} (a b : BitVec w) : BitVec w × Bool × Bool × Bool :=
  let r := a + b
  let cf := decide (a.toNat + b.toNat ≥ 2 ^ w)
  let zf := decide (r = 0)
  let sf := r.msb
  (r, cf, zf, sf)

/-- Sail update_flags_sub (rflags.sail:142-153) for CF, ZF, SF. -/
def sailSub {w : Nat} (a b : BitVec w) : BitVec w × Bool × Bool × Bool :=
  let r := a - b
  let cf := decide (a.toNat < b.toNat)
  let zf := decide (r = 0)
  let sf := r.msb
  (r, cf, zf, sf)

/-- Sail update_flags_logic (rflags.sail:216-222): CF=0, OF=0, ZF=(r==0), SF=msb(r). -/
def sailLogicFlags {w : Nat} (r : BitVec w) : SailFlags :=
  { cf := false, zf := decide (r = 0), sf := r.msb, of := false }

def sailAnd {w : Nat} (a b : BitVec w) : BitVec w × SailFlags :=
  let r := a &&& b; (r, sailLogicFlags r)

def sailOr {w : Nat} (a b : BitVec w) : BitVec w × SailFlags :=
  let r := a ||| b; (r, sailLogicFlags r)

def sailXor {w : Nat} (a b : BitVec w) : BitVec w × SailFlags :=
  let r := a ^^^ b; (r, sailLogicFlags r)

/-- Sail exec_dec (insn_groups.sail:14-18): a - 1, CF unchanged. -/
def sailDec {w : Nat} (a : BitVec w) (oldCf : Option Bool) : BitVec w × Option Bool × Bool × Bool :=
  let r := a - 1
  (r, oldCf, decide (r = 0), r.msb)

/-- Sail NOT r/m (insn_groups.sail:173-174): bitwise complement, flags unchanged. -/
def sailNot {w : Nat} (a : BitVec w) : BitVec w := ~~~a

/-- Sail NEG r/m (insn_groups.sail:176-179): two's-complement negation `0 - a`,
flags via `update_flags_sub(0 - a, 0, a)`. -/
def sailNeg {w : Nat} (a : BitVec w) : BitVec w × Bool × Bool × Bool :=
  sailSub 0 a

/-- Sail 2/3-operand IMUL (insn_baseline.sail): truncated product, CF = OF = signed truncation. -/
def sailImul {w : Nat} (a b : BitVec w) : BitVec w × Bool × Bool :=
  let r := a * b
  let ovf := decide (r.toInt ≠ a.toInt * b.toInt)
  (r, ovf, ovf)

/-- Sail shift count mask (insn_groups.sail:482-496): 6 bits for w=64, 5 bits otherwise. -/
def sailShiftMask (w : Nat) (cnt : BitVec 8) : Nat :=
  cnt.toNat % (if w = 64 then 64 else 32)

def sailShl {w : Nat} (a : BitVec w) (cnt : BitVec 8) : BitVec w :=
  let c := sailShiftMask w cnt
  if c = 0 then a else a <<< c

def sailShr {w : Nat} (a : BitVec w) (cnt : BitVec 8) : BitVec w :=
  let c := sailShiftMask w cnt
  if c = 0 then a else a >>> c

def sailSar {w : Nat} (a : BitVec w) (cnt : BitVec 8) : BitVec w :=
  let c := sailShiftMask w cnt
  if c = 0 then a else a.sshiftRight c

/-- Sail 32-bit GPR write zero-extends to 64 bits; 64-bit replaces all 64 bits (regs.sail). -/
def sailWriteGPR (w : Nat) (old64 : BitVec 64) (v : BitVec w) : BitVec 64 :=
  if w = 64 ∨ w = 32 then v.setWidth 64
  else (old64 &&& ~~~((BitVec.allOnes w).setWidth 64)) ||| v.setWidth 64

/-- Sail MOVSXD 32 -> 64 (insn_baseline.sail). -/
def sailMovsxd (v : BitVec 32) : BitVec 64 := v.signExtend 64

/-- Sail MOVZX 8 -> 32 -> 64 (insn_baseline.sail + regs.sail). -/
def sailMovzx8to32 (v : BitVec 8) : BitVec 64 := (v.setWidth 32).setWidth 64

/-- Sail CMOVcc at width w ∈ {32, 64} (insn_baseline.sail). -/
def sailCmov {w : Nat} (cond : Bool) (dst src : BitVec w) : BitVec 64 :=
  (if cond then src else dst).setWidth 64

/-- Sail SETcc (insn_baseline.sail). -/
def sailSetcc (cond : Bool) : BitVec 8 := if cond then 1#8 else 0#8

/-- Sail LEA (insn_baseline.sail): effective address truncated to width w, zero-extended to 64. -/
def sailLea (w : Nat) (ea64 : BitVec 64) : BitVec 64 := (ea64.setWidth w).setWidth 64

/-- Sail near RET 0 (insn_baseline.sail): pop 8-byte return address from [RSP], RSP += 8. -/
def sailRet (sp retAddr : BitVec 64) : BitVec 64 × BitVec 64 := (sp + 8#64, retAddr)

end SailX86Crosscheck
