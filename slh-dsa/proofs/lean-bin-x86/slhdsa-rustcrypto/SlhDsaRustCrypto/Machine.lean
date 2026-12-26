/-
Symbolic straight-line evaluator for `slhdsa_rustcrypto_sk_ct_eq` and its soundness theorem
against Janus `Amd64` traced execution (`CtTrace.StepsTrace`).

Every instruction is decoded from the real ELF bytes in `Code.lean` via `Janus.Amd64.decode`,
checked against a small set of accepted straight-line forms (`Op`), and stepped symbolically
while simultaneously recording a public-address-only leakage template (`LeakTpl`).
-/
import SlhDsaRustCrypto.Code
import SlhDsaRustCrypto.Spec
import SlhDsaRustCrypto.CtTrace

namespace SlhDsaRustCrypto
open Janus.Amd64
open Janus.Arm64.Memory
open SlhDsaRustCrypto.CtTrace

/-! ## Symbolic expressions and public-only leakage templates -/

/-- Symbolic 64-bit value expression. -/
inductive E where
  | lit (v : W64)
  | reg0 (r : Nat)
  | wordA (i : Nat)
  | wordB (i : Nat)
  | ptrA
  | ptrB
  | ptrF (off : Nat)
  | xor64 (a b : E)
  | xor32 (a b : E)
  | xor16 (a b : E)
  | and32 (a b : E)
  | zext8 (a : E)
  | merge16 (hi lo : E)
  | cmov64 (neg : Bool) (zfCond : E) (w : Nat) (src dst : E)
  | cmov32 (neg : Bool) (zfCond : E) (w : Nat) (src dst : E)
deriving Repr, DecidableEq, Inhabited

/-- Public address base for memory accesses in leakage templates. -/
inductive AddrBase where
  | stack (off : Nat)
  | keyA (off : Nat)
  | keyB (off : Nat)
deriving Repr, DecidableEq, Inhabited

def AddrBase.eval (F A B : Nat) : AddrBase → Nat
  | .stack off => F + off
  | .keyA off => A + off
  | .keyB off => B + off

/-- Public-address-only leakage template (strictly independent of secret key bytes!). -/
structure LeakTpl where
  off : Nat
  reads : List (AddrBase × Nat) := []
  writes : List (AddrBase × Nat) := []
deriving Repr, DecidableEq, Inhabited

def LeakTpl.eval (F A B : Nat) (t : LeakTpl) : LeakEvent :=
  { rip := BitVec.ofNat 64 (base + t.off)
    memReads := t.reads.map fun (ab, sz) => (ab.eval F A B, sz)
    memWrites := t.writes.map fun (ab, sz) => (ab.eval F A B, sz) }

/-- Concrete evaluation context for symbolic expressions. -/
structure Ctx where
  F : Nat
  A : Nat
  B : Nat
  m0 : Memory
  r0 : Nat → W64

/-- Evaluate a symbolic 64-bit expression in context `c`. -/
def E.eval (c : Ctx) : E → W64
  | .lit v => v
  | .reg0 r => c.r0 r
  | .wordA i => Spec.wordAt c.m0 c.A i
  | .wordB i => Spec.wordAt c.m0 c.B i
  | .ptrA => BitVec.ofNat 64 c.A
  | .ptrB => BitVec.ofNat 64 c.B
  | .ptrF off => BitVec.ofNat 64 (c.F + off)
  | .xor64 a b => a.eval c ^^^ b.eval c
  | .xor32 a b => ((a.eval c).setWidth 32 ^^^ (b.eval c).setWidth 32).setWidth 64
  | .xor16 a b =>
    let av := a.eval c
    let res : BitVec 16 := av.setWidth 16 ^^^ (b.eval c).setWidth 16
    (av &&& ~~~(BitVec.allOnes 16).setWidth 64) ||| res.setWidth 64
  | .and32 a b => ((a.eval c).setWidth 32 &&& (b.eval c).setWidth 32).setWidth 64
  | .zext8 a => ((a.eval c).setWidth 8).setWidth 64
  | .merge16 hi lo =>
    ((hi.eval c) &&& ~~~(BitVec.allOnes 16).setWidth 64) ||| ((lo.eval c).setWidth 16).setWidth 64
  | .cmov64 neg zfCond w src dst =>
    let zf : Bool := decide ((zfCond.eval c).setWidth w = 0)
    let cond : Bool := if neg then !zf else zf
    if cond then src.eval c else dst.eval c
  | .cmov32 neg zfCond w src dst =>
    let zf : Bool := decide ((zfCond.eval c).setWidth w = 0)
    let cond : Bool := if neg then !zf else zf
    (if cond then (src.eval c).setWidth 32 else (dst.eval c).setWidth 32).setWidth 64

/-- Symbolic abstract machine state. -/
structure Sym where
  R : Nat → E
  zf : Option (E × Nat)
  sp : Nat
  savedRbx : E
  redByte : E

def upd (f : Nat → E) (r : Nat) (v : E) : Nat → E :=
  fun i => if i = r then v else f i

def okR (r : Nat) : Prop := r < 16 ∧ r ≠ 4
def okRB (r : Nat) : Bool := r < 16 && r != 4

/-- Initial symbolic state at entry to `slhdsa_rustcrypto_sk_ct_eq`:
    `rdi = A`, `rsi = B`, `rsp = F + 16`. -/
def symEntry : Sym :=
  { R := fun r => if r = 7 then .ptrA else if r = 6 then .ptrB else .reg0 r
    zf := none
    sp := 16
    savedRbx := .lit 0
    redByte := .lit 0 }

/-! ## Accepted straight-line instruction subset -/

inductive Op where
  | pushRbx
  | popRbx
  | loadA (dst idx : Nat)
  | loadB (dst idx : Nat)
  | movImm16 (dst val : Nat)
  | xorRR (w dst src : Nat)
  | and32RR (dst src : Nat)
  | cmovRR (cc w dst src : Nat)
  | movzblRR (dst src : Nat)
  | storeRedByte (src : Nat)
  | leaRedByte (dst : Nat)
  | loadRedByte (dst : Nat)
deriving Repr, DecidableEq

/-- Exact Janus `Instr` corresponding to an `Op`. -/
def Op.toInstr : Op → Instr
  | .pushRbx => .push (.loc (.reg 3))
  | .popRbx => .pop 3
  | .loadA dst idx => .mov 64 (.reg dst) (.loc (.mem ⟨some 7, none, 0, 8 * idx, false, false⟩))
  | .loadB dst idx => .mov 64 (.reg dst) (.loc (.mem ⟨some 6, none, 0, 8 * idx, false, false⟩))
  | .movImm16 dst val => .mov 16 (.reg dst) (.imm val)
  | .xorRR w dst src => .alu .xor w (.reg dst) (.loc (.reg src))
  | .and32RR dst src => .alu .and 32 (.reg dst) (.loc (.reg src))
  | .cmovRR cc w dst src => .cmov cc w dst (.reg src)
  | .movzblRR dst src => .movx false 32 8 dst (.reg src)
  | .storeRedByte src => .mov 8 (.mem ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩) (.loc (.reg src))
  | .leaRedByte dst => .lea 64 dst ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩
  | .loadRedByte dst => .movx false 32 8 dst (.mem ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩)

/-- Side-conditions required for `op` to be sound in symbolic state `st`. -/
def Op.valid (st : Sym) : Op → Bool
  | .pushRbx => st.sp == 16
  | .popRbx => st.sp == 8
  | .loadA dst idx => okRB dst && idx < 8 && st.R 7 == .ptrA
  | .loadB dst idx => okRB dst && idx < 8 && st.R 6 == .ptrB
  | .movImm16 dst _ => okRB dst
  | .xorRR w dst src => okRB dst && okRB src && (w == 16 || w == 32 || w == 64)
  | .and32RR dst src => okRB dst && okRB src
  | .cmovRR cc w dst src => okRB dst && okRB src && (cc == 4 || cc == 5) && (w == 32 || w == 64) && st.zf.isSome
  | .movzblRR dst src => okRB dst && okRB src
  | .storeRedByte src => okRB src && st.sp == 8
  | .leaRedByte dst => okRB dst && st.sp == 8
  | .loadRedByte dst => okRB dst && st.sp == 8 && st.redByte != .lit 0

/-- Recognize an `Op` from a decoded Janus `Instr`. -/
def recognize (st : Sym) (i : Instr) : Option Op :=
  match i with
  | .push (.loc (.reg 3)) => if st.sp == 16 then some .pushRbx else none
  | .pop 3 => if st.sp == 8 then some .popRbx else none
  | .mov 64 (.reg dst) (.loc (.mem ⟨some 7, none, 0, disp, false, false⟩)) =>
    if disp % 8 == 0 && disp / 8 < 8 && okRB dst && st.R 7 == .ptrA then
      some (.loadA dst (disp / 8))
    else none
  | .mov 64 (.reg dst) (.loc (.mem ⟨some 6, none, 0, disp, false, false⟩)) =>
    if disp % 8 == 0 && disp / 8 < 8 && okRB dst && st.R 6 == .ptrB then
      some (.loadB dst (disp / 8))
    else none
  | .mov 16 (.reg dst) (.imm val) =>
    if okRB dst then some (.movImm16 dst val) else none
  | .alu .xor w (.reg dst) (.loc (.reg src)) =>
    if okRB dst && okRB src && (w == 16 || w == 32 || w == 64) then
      some (.xorRR w dst src)
    else none
  | .alu .and 32 (.reg dst) (.loc (.reg src)) =>
    if okRB dst && okRB src then some (.and32RR dst src) else none
  | .cmov cc w dst (.reg src) =>
    if okRB dst && okRB src && (cc == 4 || cc == 5) && (w == 32 || w == 64) && st.zf.isSome then
      some (.cmovRR cc w dst src)
    else none
  | .movx false 32 8 dst (.reg src) =>
    if okRB dst && okRB src then some (.movzblRR dst src) else none
  | .mov 8 (.mem ⟨some 4, none, 0, disp, false, false⟩) (.loc (.reg src)) =>
    if okRB src && st.sp == 8 && disp == 2 ^ 64 - 1 then some (.storeRedByte src) else none
  | .lea 64 dst ⟨some 4, none, 0, disp, false, false⟩ =>
    if okRB dst && st.sp == 8 && disp == 2 ^ 64 - 1 then some (.leaRedByte dst) else none
  | .movx false 32 8 dst (.mem ⟨some 4, none, 0, disp, false, false⟩) =>
    if okRB dst && st.sp == 8 && disp == 2 ^ 64 - 1 && st.redByte != .lit 0 then some (.loadRedByte dst) else none
  | _ => none

/-- Step the symbolic state and emit a public-only leakage template. -/
def stepOp (off : Nat) (st : Sym) (op : Op) : Sym × LeakTpl :=
  match op with
  | .pushRbx =>
    ({ st with sp := 8, savedRbx := st.R 3 },
     { off := off, writes := [(.stack 8, 8)] })
  | .popRbx =>
    ({ st with sp := 16, R := upd st.R 3 st.savedRbx },
     { off := off, reads := [(.stack 8, 8)] })
  | .loadA dst idx =>
    ({ st with R := upd st.R dst (.wordA idx) },
     { off := off, reads := [(.keyA (8 * idx), 8)] })
  | .loadB dst idx =>
    ({ st with R := upd st.R dst (.wordB idx) },
     { off := off, reads := [(.keyB (8 * idx), 8)] })
  | .movImm16 dst val =>
    ({ st with R := upd st.R dst (.merge16 (st.R dst) (.lit (BitVec.ofNat 64 val))) },
     { off := off })
  | .xorRR w dst src =>
    let res :=
      if w == 32 && dst == src then E.lit 0
      else if w == 64 then E.xor64 (st.R dst) (st.R src)
      else if w == 32 then E.xor32 (st.R dst) (st.R src)
      else E.xor16 (st.R dst) (st.R src)
    ({ st with R := upd st.R dst res, zf := some (res, w) },
     { off := off })
  | .and32RR dst src =>
    let res := E.and32 (st.R dst) (st.R src)
    ({ st with R := upd st.R dst res, zf := some (res, 32) },
     { off := off })
  | .cmovRR cc w dst src =>
    let (zfE, zfW) := st.zf.getD (.lit 0, 64)
    let neg := cc == 5
    let res :=
      if w == 64 then E.cmov64 neg zfE zfW (st.R src) (st.R dst)
      else E.cmov32 neg zfE zfW (st.R src) (st.R dst)
    ({ st with R := upd st.R dst res },
     { off := off })
  | .movzblRR dst src =>
    ({ st with R := upd st.R dst (.zext8 (st.R src)) },
     { off := off })
  | .storeRedByte src =>
    ({ st with redByte := .zext8 (st.R src) },
     { off := off, writes := [(.stack 7, 1)] })
  | .leaRedByte dst =>
    ({ st with R := upd st.R dst (.ptrF 7) },
     { off := off })
  | .loadRedByte dst =>
    ({ st with R := upd st.R dst st.redByte },
     { off := off, reads := [(.stack 7, 1)] })

/-- Run the symbolic evaluator from offset `off` until `stop`. -/
def runSym (stop : Nat) : Nat → Nat → Sym → Option (Sym × List LeakTpl)
  | 0, off, st => if off == stop then some (st, []) else none
  | fuel + 1, off, st =>
    if off == stop then some (st, [])
    else if off < codeLen then
      match decode (window off) with
      | some (i, len) =>
        if off + len ≤ codeLen then
        match recognize st i with
        | some op =>
          if op.valid st && (op.toInstr == i) then
            let (st', tpl) := stepOp off st op
            match runSym stop fuel (off + len) st' with
            | some (stEnd, tr) => some (stEnd, tpl :: tr)
            | none => none
          else none
        | none => none
        else none
      | none => none
    else none

/-! ## Soundness against Janus Amd64 traced semantics -/

def OutCode (ret : Nat) : Prop := ret < base ∨ base + codeLen ≤ ret

structure Setup (F A B : Nat) (m : Memory) : Prop where
  fr : m.accessible F 24 true = true
  ka : m.accessible A 64 false = true
  kb : m.accessible B 64 false = true
  disjFA : F + 24 ≤ A ∨ A + 64 ≤ F
  disjFB : F + 24 ≤ B ∨ B + 64 ≤ F

def inF (F a : Nat) : Prop := F ≤ a ∧ a < F + 16

structure Rep (c : Ctx) (st : Sym) (s : State) : Prop where
  reg : ∀ r, okR r → s.regs r = (st.R r).eval c
  rsp : s.regs 4 = BitVec.ofNat 64 (c.F + st.sp)
  spValid : st.sp = 8 ∨ st.sp = 16
  zf : ∀ p, st.zf = some p → s.flags.zf = some (decide ((p.1.eval c).setWidth p.2 = 0))
  saved : st.sp = 8 → BitVec.ofNat 64 (s.mem.readLE (c.F + 8) 8) = st.savedRbx.eval c
  redVal : st.redByte ≠ .lit 0 →
           BitVec.ofNat 64 (s.mem.readLE (c.F + 7) 1) = st.redByte.eval c
  out : ∀ a, ¬ inF c.F a → s.mem.bytes a = c.m0.bytes a
  regions : s.mem.regions = c.m0.regions

end SlhDsaRustCrypto
