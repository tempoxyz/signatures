/-
An abstract interpreter for the straight-line parts of the function, and its soundness
theorem against the Janus x86-64 semantics.

The abstract state maps registers, the 31 eight-byte stack-frame slots and the 25 lanes of the
caller's buffer to symbolic expressions (`E`) over an environment of 64-bit values. The
interpreter decodes the real bytes with Janus' own `decode`, accepts only a small set of
instruction forms (`Op`, checked by `Op.toInstr op = i`), and fails (`none`) on anything else,
so a successful run is a proof obligation discharged once and for all by `runA_sound`.
-/
import HarnessX86.Expr
import HarnessX86.Code
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace HarnessX86
open Janus.Amd64

/-! ## Accepted instruction forms -/

inductive Op where
  | push (r : Nat)
  | pop (r : Nat)
  | movRR (d s : Nat)
  | movRM (d : Nat) (a : Addr)
  | movMR (a : Addr) (s : Nat)
  | movRI (d k : Nat)
  | xorRR (d s : Nat)
  | andRR (d s : Nat)
  | xorRM (d : Nat) (a : Addr)
  | xorMR (a : Addr) (s : Nat)
  | subSP (k : Nat)
  | addSP (k : Nat)
  | notR (d : Nat)
  | rolRI (d k : Nat)
  | nop

def Op.toInstr : Op → Instr
  | .push r => .push (.loc (.reg r))
  | .pop r => .pop r
  | .movRR d s => .mov 64 (.reg d) (.loc (.reg s))
  | .movRM d a => .mov 64 (.reg d) (.loc (.mem a))
  | .movMR a s => .mov 64 (.mem a) (.loc (.reg s))
  | .movRI d k => .mov 64 (.reg d) (.imm k)
  | .xorRR d s => .alu .xor 64 (.reg d) (.loc (.reg s))
  | .andRR d s => .alu .and 64 (.reg d) (.loc (.reg s))
  | .xorRM d a => .alu .xor 64 (.reg d) (.loc (.mem a))
  | .xorMR a s => .alu .xor 64 (.mem a) (.loc (.reg s))
  | .subSP k => .alu .sub 64 (.reg 4) (.imm k)
  | .addSP k => .alu .add 64 (.reg 4) (.imm k)
  | .notR d => .unary .not 64 (.reg d)
  | .rolRI d k => .shift .rol 64 (.reg d) (.imm k)
  | .nop => .nop

/-- A guess at the `Op` behind an instruction. Only used through the check `op.toInstr = i`. -/
def Op.ofInstr : Instr → Option Op
  | .push (.loc (.reg r)) => some (.push r)
  | .pop r => some (.pop r)
  | .mov _ (.reg d) (.loc (.reg s)) => some (.movRR d s)
  | .mov _ (.reg d) (.loc (.mem a)) => some (.movRM d a)
  | .mov _ (.mem a) (.loc (.reg s)) => some (.movMR a s)
  | .mov _ (.reg d) (.imm k) => some (.movRI d k)
  | .alu .xor _ (.reg d) (.loc (.reg s)) => some (.xorRR d s)
  | .alu .and _ (.reg d) (.loc (.reg s)) => some (.andRR d s)
  | .alu .xor _ (.reg d) (.loc (.mem a)) => some (.xorRM d a)
  | .alu .xor _ (.mem a) (.loc (.reg s)) => some (.xorMR a s)
  | .alu .sub _ (.reg _) (.imm k) => some (.subSP k)
  | .alu .add _ (.reg _) (.imm k) => some (.addSP k)
  | .unary .not _ (.reg d) => some (.notR d)
  | .shift .rol _ (.reg d) (.imm k) => some (.rolRI d k)
  | .nop => some .nop
  | _ => none

/-! ## Abstract states -/

structure Abs where
  R : Nat → E
  S : Nat → E
  B : Nat → E
  sp : Nat

def upd (f : Nat → E) (k : Nat) (e : E) : Nat → E := fun i => if i = k then e else f i

/-- Static facts about a code segment: which environment variable holds the buffer pointer, and
(for the round body) which variable holds the round counter `rcx` and which one names the
round-constant word that `[rcx + rcDisp]` reads. -/
structure Cfg where
  pv : Nat
  rcOn : Bool
  rcv : Nat
  rcDisp : Nat
  rcVar : Nat

inductive Cell where
  | slot (j : Nat)
  | buf (i : Nat)
  | rc

def cellOf (cfg : Cfg) (A : Abs) (a : Addr) : Option Cell :=
  if a.rip = false ∧ a.fs = false ∧ a.index = none then
    match a.base with
    | none => none
    | some r =>
      if r = 4 then
        if (8 * A.sp + a.disp) % 2 ^ 64 % 8 = 0 ∧ (8 * A.sp + a.disp) % 2 ^ 64 / 8 < 31 then
          some (.slot ((8 * A.sp + a.disp) % 2 ^ 64 / 8)) else none
      else if r < 16 then
        match A.R r with
        | .var v =>
          if v = cfg.pv ∧ a.disp % 8 = 0 ∧ a.disp / 8 < 25 then some (.buf (a.disp / 8))
          else if cfg.rcOn = true ∧ v = cfg.rcv ∧ a.disp = cfg.rcDisp then some .rc
          else none
        | _ => none
      else none
  else none

def readCell (cfg : Cfg) (A : Abs) : Cell → E
  | .slot j => A.S j
  | .buf i => A.B i
  | .rc => .var cfg.rcVar

def writeCell (A : Abs) (e : E) : Cell → Option Abs
  | .slot j => some { A with S := upd A.S j e }
  | .buf i => some { A with B := upd A.B i e }
  | .rc => none

def okR (r : Nat) : Prop := r < 16 ∧ r ≠ 4
instance (r : Nat) : Decidable (okR r) := inferInstanceAs (Decidable (_ ∧ _))

def aexec (cfg : Cfg) (A : Abs) : Op → Option Abs
  | .push r => if okR r ∧ 1 ≤ A.sp then
      some { A with S := upd A.S (A.sp - 1) (A.R r), sp := A.sp - 1 } else none
  | .pop r => if okR r ∧ A.sp < 31 then
      some { A with R := upd A.R r (A.S A.sp), sp := A.sp + 1 } else none
  | .movRR d s => if okR d ∧ okR s then some { A with R := upd A.R d (A.R s) } else none
  | .movRM d a => if okR d then
      (cellOf cfg A a).map fun c => { A with R := upd A.R d (readCell cfg A c) } else none
  | .movMR a s => if okR s then (cellOf cfg A a).bind (writeCell A (A.R s)) else none
  | .movRI d k => if okR d then some { A with R := upd A.R d (.lit k) } else none
  | .xorRR d s => if okR d ∧ okR s then some { A with R := upd A.R d (.xor (A.R d) (A.R s)) } else none
  | .andRR d s => if okR d ∧ okR s then some { A with R := upd A.R d (.and (A.R d) (A.R s)) } else none
  | .xorRM d a => if okR d then
      (cellOf cfg A a).map fun c => { A with R := upd A.R d (.xor (A.R d) (readCell cfg A c)) } else none
  | .xorMR a s => if okR s then
      (cellOf cfg A a).bind fun c => writeCell A (.xor (readCell cfg A c) (A.R s)) c else none
  | .subSP k => if k % 8 = 0 ∧ k / 8 ≤ A.sp then some { A with sp := A.sp - k / 8 } else none
  | .addSP k => if k % 8 = 0 ∧ A.sp + k / 8 ≤ 31 then some { A with sp := A.sp + k / 8 } else none
  | .notR d => if okR d then some { A with R := upd A.R d (.not (A.R d)) } else none
  | .rolRI d k => if okR d ∧ k % 256 % 64 ≠ 0 then
      some { A with R := upd A.R d (.rol (A.R d) (k % 256 % 64)) } else none
  | .nop => some A

/-- Run the interpreter from code offset `pc` until offset `stop`. -/
def runA (cfg : Cfg) (stop : Nat) : Nat → Nat → Abs → Option Abs
  | 0, _, _ => none
  | fuel + 1, pc, A =>
    if pc = stop then some A else
    if pc < codeLen then
      match decode (window pc) with
      | some (i, len) =>
        match Op.ofInstr i with
        | some op =>
          if op.toInstr = i then
            match aexec cfg A op with
            | some A' => runA cfg stop fuel (pc + len) A'
            | none => none
          else none
        | none => none
      | none => none
    else none

end HarnessX86
