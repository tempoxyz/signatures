/-
An abstract interpreter for the straight-line parts of absorb, run on the real bytes.

The abstract state gives every general register a symbolic value (G), every 64-bit lane of
every ZMM register an expression (E), every opmask register its low byte when known, and every
word of the 25-word state buffer an E. The interpreter decodes the real bytes with Janus' own
decode, accepts only the instruction forms of Op (checked by op.toInstr = i), and fails (none)
on anything else; Sound.lean proves that a successful run is a sequence of real Janus steps.
-/
import KeccakAvx.Expr
import KeccakAvx.Code
import Janus.Amd64.Run

namespace KeccakAvx
open Janus.Amd64

/-! ## Accepted instruction forms -/

/-- The vector operations with a register second source. -/
inductive VOp where
  | perm
  | permt2
  | ternlog (imm : Nat)
  | rotv
  | xor
  | shuf128 (imm : Nat)
deriving DecidableEq, Repr

def VOp.toE : VOp → EOp
  | .perm => .perm
  | .permt2 => .permt2
  | .ternlog imm => .ternlog imm
  | .rotv => .rotv true
  | .xor => .logic .xor
  | .shuf128 imm => .shuf128 imm

def maddr (r disp : Nat) : Addr := ⟨some r, none, 0, disp, false, false⟩
def ripaddr (disp : Nat) : Addr := ⟨none, none, 0, disp, true, false⟩

inductive Op where
  | movRR (d s : Nat)
  | movRI (d k : Nat)
  | movR8 (d k : Nat)
  | lea (d r disp : Nat)
  | kmov (k r : Nat)
  | zload (d r disp k : Nat)
  | zstore (r disp s k : Nat)
  | zloadRip (d disp : Nat)
  | zmov (d s k : Nat)
  | vop (o : VOp) (d s1 s2 k : Nat)
  | rotvRip (d s1 disp : Nat)
  | rot (d s imm : Nat)
  | ins (e c d s1 s2 imm : Nat)
  | blend (l d s1 s2 imm : Nat)
  | movq (d r disp : Nat)
  | pxor (d s1 s2 : Nat)
  | vzu
  | nop

def Op.toInstr : Op → Instr
  | .movRR d s => .mov 64 (.reg d) (.loc (.reg s))
  | .movRI d k => .mov 64 (.reg d) (.imm k)
  | .movR8 d k => .mov 8 (.reg d) (.imm k)
  | .lea d r disp => .lea 64 d (maddr r disp)
  | .kmov k r => .evex (.kmov 16 (.k k) (.gpr r))
  | .zload d r disp k => .evex (.mov 64 512 false (.xmm d) (.mem (maddr r disp)) k true)
  | .zstore r disp s k => .evex (.mov 64 512 false (.mem (maddr r disp)) (.xmm s) k false)
  | .zloadRip d disp => .evex (.mov 64 512 true (.xmm d) (.mem (ripaddr disp)) 0 false)
  | .zmov d s k => .evex (.mov 64 512 true (.xmm d) (.xmm s) k false)
  | .vop o d s1 s2 k => .evex (.op o.toE 64 512 d s1 (.xmm s2) 0 k false)
  | .rotvRip d s1 disp => .evex (.op (.rotv true) 64 512 d s1 (.mem (ripaddr disp)) 0 0 false)
  | .rot d s imm => .evex (.uop (.rot true) 64 512 d (.xmm s) 0 imm 0 false)
  | .ins e c d s1 s2 imm => .evex (.insert e 512 c d s1 (.xmm s2) imm 0 false)
  | .blend l d s1 s2 imm => .avx (.pimm .blendps l d s1 (.xmm s2) imm)
  | .movq d r disp => .avx (.vload 8 d (.mem (maddr r disp)))
  | .pxor d s1 s2 => .vop .xor 128 d s1 (.xmm s2)
  | .vzu => .vzeroupper
  | .nop => .nop

def VOp.ofE : EOp → Option VOp
  | .perm => some .perm
  | .permt2 => some .permt2
  | .ternlog imm => some (.ternlog imm)
  | .rotv _ => some .rotv
  | .logic .xor => some .xor
  | .shuf128 imm => some (.shuf128 imm)
  | _ => none

/-- A guess at the Op behind an instruction. Only used through the check op.toInstr = i. -/
def Op.ofInstr : Instr → Option Op
  | .mov 64 (.reg d) (.loc (.reg s)) => some (.movRR d s)
  | .mov 64 (.reg d) (.imm k) => some (.movRI d k)
  | .mov 8 (.reg d) (.imm k) => some (.movR8 d k)
  | .lea _ d a => a.base.map fun r => .lea d r a.disp
  | .evex (.kmov _ (.k k) (.gpr r)) => some (.kmov k r)
  | .evex (.mov _ _ false (.xmm d) (.mem a) k _) => a.base.map fun r => .zload d r a.disp k
  | .evex (.mov _ _ _ (.mem a) (.xmm s) k _) => a.base.map fun r => .zstore r a.disp s k
  | .evex (.mov _ _ true (.xmm d) (.mem a) _ _) => some (.zloadRip d a.disp)
  | .evex (.mov _ _ _ (.xmm d) (.xmm s) k _) => some (.zmov d s k)
  | .evex (.op o _ _ d s1 (.xmm s2) _ k _) => (VOp.ofE o).map fun v => .vop v d s1 s2 k
  | .evex (.op _ _ _ d s1 (.mem a) _ _ _) => some (.rotvRip d s1 a.disp)
  | .evex (.uop _ _ _ d (.xmm s) _ imm _ _) => some (.rot d s imm)
  | .evex (.insert e _ c d s1 (.xmm s2) imm _ _) => some (.ins e c d s1 s2 imm)
  | .avx (.pimm _ l d s1 (.xmm s2) imm) => some (.blend l d s1 s2 imm)
  | .avx (.vload _ d (.mem a)) => a.base.map fun r => .movq d r a.disp
  | .vop _ _ d s1 (.xmm s2) => some (.pxor d s1 s2)
  | .vzeroupper => some .vzu
  | .nop => some .nop
  | _ => none

/-! ## Abstract values -/

/-- Symbolic general-register values. -/
inductive G where
  /-- An environment value (index into the 64-bit environment of general registers). -/
  | v (n : Nat)
  | lit (n : Nat)
  /-- Pointer p (0: the state buffer, 1: the current block) plus off. -/
  | ptr (p off : Nat)
  /-- Value n with its low byte replaced by b. -/
  | lo (n b : Nat)
deriving DecidableEq, Repr, Inhabited

structure Abs where
  R : Nat → G
  Z : Nat → Nat → E
  K : Nat → Option Nat
  M : Nat → E

def upd {α : Type} (f : Nat → α) (k : Nat) (e : α) : Nat → α := fun i => if i = k then e else f i

/-- Static facts about a segment: the variables naming the block's 17 words, and (round body)
the general value holding rdx and the variables naming the two round constants it addresses. -/
structure Cfg where
  bv : Nat
  rcOn : Bool
  rcv : Nat
  rcVar0 : Nat
  rcVar1 : Nat

def rcDisp0 : Nat := 0x2008c0
def rcDisp1 : Nat := 0x2008c8

/-! ## Read-only data -/

def rodataLen : Nat := 1792

/-- The n-byte little-endian value at byte offset o of .rodata. -/
def roLE (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rodata.getD o 0 + 256 * roLE (o + 1) n

/-- The 64-bit little-endian word at byte offset o of .rodata. -/
def roWord (o : Nat) : Nat := roLE o 8

/-- The eight lanes of a 64-byte aligned constant read at absolute address a, if inside .rodata. -/
def roLanes (a : Nat) : Option (Nat → E) :=
  if rodataBase ≤ a ∧ a + 64 ≤ rodataBase + rodataLen ∧ a % 64 = 0 then
    some fun j => .lit (roWord (a - rodataBase + 8 * j))
  else none

/-! ## Lane semantics -/

def bit (m j : Nat) : Bool := m / 2 ^ j % 2 = 1

def litOf : E → Option Nat
  | .lit n => some n
  | _ => none

/-- A result under write mask k (merging-masking) over the old lanes of d. -/
def mergeL (A : Abs) (d k : Nat) (r : Nat → E) : Option (Nat → E) :=
  if k = 0 then some r else
  match A.K k with
  | some m => some fun j => if bit m j then r j else A.Z d j
  | none => none

def ternE (imm : Nat) (a b c : E) : Option E :=
  if imm = 0x96 then some (.xor (.xor a b) c)
  else if imm = 0xd2 then some (.xor a (.and (.not b) c))
  else if imm = 0x9c then some (.xor b (.and a (.not c)))
  else none

/-- Option over the eight lanes. -/
def all8 (f : Nat → Option E) : Option (Nat → E) :=
  match f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7 with
  | some a0, some a1, some a2, some a3, some a4, some a5, some a6, some a7 =>
    some fun j => if j = 0 then a0 else if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3
      else if j = 4 then a4 else if j = 5 then a5 else if j = 6 then a6 else a7
  | _, _, _, _, _, _, _, _ => none

def vopL (o : VOp) (d a b : Nat → E) : Option (Nat → E) :=
  match o with
  | .perm => all8 fun j => (litOf (a j)).map fun n => b (n % 8)
  | .permt2 => all8 fun j => (litOf (a j)).map fun n => if n % 16 < 8 then d (n % 16) else b (n % 16 - 8)
  | .ternlog imm => all8 fun j => ternE imm (d j) (a j) (b j)
  | .rotv => all8 fun j => (litOf (b j)).map fun n => .rol (a j) (n % 64)
  | .xor => some fun j => .xor (a j) (b j)
  | .shuf128 imm => some fun j =>
      if j / 2 < 2 then a (imm / 4 ^ (j / 2) % 4 * 2 + j % 2) else b (imm / 4 ^ (j / 2) % 4 * 2 + j % 2)

/-- The word at byte offset off of pointer p. -/
def memWord (cfg : Cfg) (A : Abs) (p off : Nat) : Option E :=
  if off % 8 = 0 then
    if p = 0 ∧ off / 8 < 25 then some (A.M (off / 8))
    else if p = 1 ∧ off / 8 < 17 then some (.var (cfg.bv + off / 8))
    else none
  else none

/-- One instruction; nx is the code offset of the next instruction. -/
def aexec (cfg : Cfg) (A : Abs) (nx : Nat) : Op → Option Abs
  | .movRR d s => if d < 16 ∧ s < 16 ∧ d ≠ 4 ∧ s ≠ 4 then some { A with R := upd A.R d (A.R s) } else none
  | .movRI d k => if d < 16 ∧ d ≠ 4 then some { A with R := upd A.R d (.lit (k % 2 ^ 64)) } else none
  | .movR8 d k => if d < 4 then
      match A.R d with
      | .v n => some { A with R := upd A.R d (.lo n (k % 256)) }
      | .lo n _ => some { A with R := upd A.R d (.lo n (k % 256)) }
      | _ => none
    else none
  | .lea d r disp => if d < 16 ∧ d ≠ 4 ∧ r < 16 ∧ r ≠ 4 ∧ disp < 2 ^ 31 then
      match A.R r with
      | .ptr p off => some { A with R := upd A.R d (.ptr p (off + disp)) }
      | _ => none
    else none
  | .kmov k r => if k < 8 ∧ r < 16 ∧ r ≠ 4 then
      match A.R r with
      | .lo _ b => some { A with K := upd A.K k (some b) }
      | _ => none
    else none
  | .zload d r disp k => if d < 32 ∧ r < 16 ∧ r ≠ 4 ∧ k ≠ 0 ∧ k < 8 ∧ disp < 2 ^ 31 then
      match A.R r, A.K k with
      | .ptr p off, some m =>
        if off + disp + 64 ≤ (if p = 0 then 224 else 184) then
        (all8 fun j => if bit m j then memWord cfg A p (off + disp + 8 * j) else some (.lit 0)).map
          fun z => { A with Z := upd A.Z d z }
        else none
      | _, _ => none
    else none
  | .zstore r disp s k => if s < 32 ∧ r < 16 ∧ r ≠ 4 ∧ k ≠ 0 ∧ k < 8 ∧ disp = 0 then
      match A.R r, A.K k with
      | .ptr 0 off, some m =>
        if off % 8 = 0 ∧ off / 8 + 5 ≤ 25 ∧ m = 31 then
          some { A with M := fun i => if off / 8 ≤ i ∧ i < off / 8 + 5 then A.Z s (i - off / 8) else A.M i }
        else none
      | _, _ => none
    else none
  | .zloadRip d disp => if d < 32 then
      (roLanes ((base + nx + disp) % 2 ^ 64)).map fun z => { A with Z := upd A.Z d z }
    else none
  | .zmov d s k => if d < 32 ∧ s < 32 ∧ k < 8 then
      (mergeL A d k (A.Z s)).map fun z => { A with Z := upd A.Z d z }
    else none
  | .vop o d s1 s2 k => if d < 32 ∧ s1 < 32 ∧ s2 < 32 ∧ k < 8 then
      match vopL o (A.Z d) (A.Z s1) (A.Z s2) with
      | some r => (mergeL A d k r).map fun z => { A with Z := upd A.Z d z }
      | none => none
    else none
  | .rotvRip d s1 disp => if d < 32 ∧ s1 < 32 then
      match roLanes ((base + nx + disp) % 2 ^ 64) with
      | some b => (vopL .rotv (A.Z d) (A.Z s1) b).map fun z => { A with Z := upd A.Z d z }
      | none => none
    else none
  | .rot d s imm => if d < 32 ∧ s < 32 then
      some { A with Z := upd A.Z d fun j => .rol (A.Z s j) (imm % 64) } else none
  | .ins e c d s1 s2 imm => if d < 32 ∧ s1 < 32 ∧ s2 < 32 ∧ (c = 128 ∨ c = 256) then
      some { A with Z := upd A.Z d fun j =>
        if j / (c / 64) = imm % (512 / c) then A.Z s2 (j % (c / 64)) else A.Z s1 j }
    else none
  | .blend l d s1 s2 imm => if d < 16 ∧ s1 < 16 ∧ s2 < 16 ∧ (l = 128 ∨ l = 256) ∧ imm < 256 ∧
      (List.range 4).all (fun q => bit imm (2 * q) == bit imm (2 * q + 1)) then
      some { A with Z := upd A.Z d fun j =>
        if j < l / 64 then (if bit imm (2 * j) then A.Z s2 j else A.Z s1 j) else .lit 0 }
    else none
  | .movq d r disp => if d < 16 ∧ r < 16 ∧ r ≠ 4 ∧ cfg.rcOn then
      match A.R r with
      | .v n =>
        if n = cfg.rcv ∧ disp = rcDisp0 then
          some { A with Z := upd A.Z d fun j => if j = 0 then .var cfg.rcVar0 else .lit 0 }
        else if n = cfg.rcv ∧ disp = rcDisp1 then
          some { A with Z := upd A.Z d fun j => if j = 0 then .var cfg.rcVar1 else .lit 0 }
        else none
      | _ => none
    else none
  | .pxor d s1 s2 => if d < 16 ∧ s1 < 16 ∧ s2 < 16 then
      some { A with Z := upd A.Z d fun j => if j < 2 then .xor (A.Z s1 j) (A.Z s2 j) else .lit 0 }
    else none
  | .vzu => some { A with Z := fun r j => if r < 16 ∧ 2 ≤ j then .lit 0 else A.Z r j }
  | .nop => some A

/-- Run the interpreter from code offset pc until offset stop. -/
def runA (cfg : Cfg) (stop : Nat) : Nat → Nat → Abs → Option Abs
  | 0, _, _ => none
  | fuel + 1, pc, A =>
    if pc = stop then some A else
    if pc < codeLen then
      match decode (window pc) with
      | some (i, len) =>
        if pc + len ≤ codeLen then
        match Op.ofInstr i with
        | some op =>
          if op.toInstr = i then
            match aexec cfg A (pc + len) op with
            | some A' => runA cfg stop fuel (pc + len) A'
            | none => none
          else none
        | none => none
        else none
      | none => none
    else none

end KeccakAvx
