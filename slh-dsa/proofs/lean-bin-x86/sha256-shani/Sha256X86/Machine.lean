/-
An abstract interpreter for the function, on symbolic lanes.

Every 32-bit lane of an XMM register (and of the two 16-byte halves of the state buffer) is named
by an atom (T) whose meaning is fixed once and for all by Sha256X86.Sound.val: a word of the
unrolled specification (the a/e sequences, a schedule word, K t + W t, ...), a constant read from
.rodata, or junk (no claim). The interpreter decodes the real bytes with Janus' own decode,
accepts only the instruction forms of Op (checked by Op.toInstr op = i), and computes the atoms
of the result with a fixed set of rules; anything it does not recognise becomes junk. A
successful run is turned into a theorem about the real semantics by runA_sound.
-/
import Sha256X86.Code
import Sha256X86.Spec
import Janus.Amd64.Run

namespace Sha256X86
open Janus.Amd64

/-! ## Atoms and abstract states -/

inductive T where
  /-- A known 32-bit constant. -/
  | lit (n : Nat)
  /-- aV i, eV i: the a and e sequences of the rounds (Sha256X86.Values). -/
  | a (i : Nat)
  | e (i : Nat)
  /-- Dword i of the message block as loaded (little-endian). -/
  | raw (i : Nat)
  /-- Schedule word W i. -/
  | w (i : Nat)
  /-- K i + W i. -/
  | wk (i : Nat)
  /-- W i + σ0(W i+1). -/
  | m1 (i : Nat)
  /-- W i + σ0(W i+1) + W i+9. -/
  | m1p (i : Nat)
  /-- aV i + aV (i + 64), eV i + eV (i + 64): the output words. -/
  | oa (i : Nat)
  | oe (i : Nat)
  /-- No claim. -/
  | junk
deriving DecidableEq, Repr

structure V where
  l0 : T
  l1 : T
  l2 : T
  l3 : T
deriving DecidableEq, Repr

def V.get (v : V) : Nat → T
  | 0 => v.l0
  | 1 => v.l1
  | 2 => v.l2
  | _ => v.l3

def V.ofFn (f : Nat → T) : V := ⟨f 0, f 1, f 2, f 3⟩

def V.map (g : T → T) (v : V) : V := ⟨g v.l0, g v.l1, g v.l2, g v.l3⟩

def V.zip (g : T → T → T) (u v : V) : V := ⟨g u.l0 v.l0, g u.l1 v.l1, g u.l2 v.l2, g u.l3 v.l3⟩

def junkV : V := ⟨.junk, .junk, .junk, .junk⟩

/-- The XMM registers and the two 16-byte halves of the state buffer. -/
structure Abs where
  x : Nat → V
  d0 : V
  d1 : V

def updX (f : Nat → V) (k : Nat) (v : V) : Nat → V := fun i => if i = k then v else f i

/-! ## Rules -/

/-- The byte-swap PSHUFB mask, as it must appear in the mask register. -/
def maskV : V := ⟨.lit 0x00010203, .lit 0x04050607, .lit 0x08090a0b, .lit 0x0c0d0e0f⟩

/-- PSHUFB by maskV: a loaded block dword becomes its schedule word. -/
def bswT : T → T
  | .raw i => if i < 16 then .w i else .junk
  | _ => .junk

/-- PADDD. -/
def addT : T → T → T
  | .lit k, .w i => if i < 64 ∧ k = (Spec.SHA256.K[i]!).toNat then .wk i else .junk
  | .w i, .lit k => if i < 64 ∧ k = (Spec.SHA256.K[i]!).toNat then .wk i else .junk
  | .m1 i, .w j => if j = i + 9 then .m1p i else .junk
  | .w j, .m1 i => if j = i + 9 then .m1p i else .junk
  | .a i, .a j => if i < 4 ∧ j = i + 64 then .oa i else if j < 4 ∧ i = j + 64 then .oa j else .junk
  | .e i, .e j => if i < 4 ∧ j = i + 64 then .oe i else if j < 4 ∧ i = j + 64 then .oe j else .junk
  | _, _ => .junk

/-- SHA256RNDS2 (k = XMM0). -/
def rnds2V (a b k : V) : V :=
  match a.l0 with
  | .e t =>
    if a = ⟨.e t, .e (t + 1), .a t, .a (t + 1)⟩ ∧ b = ⟨.e (t + 2), .e (t + 3), .a (t + 2), .a (t + 3)⟩ ∧
        k.l0 = .wk t ∧ k.l1 = .wk (t + 1) then
      ⟨.e (t + 4), .e (t + 5), .a (t + 4), .a (t + 5)⟩
    else junkV
  | _ => junkV

def msg1V (a b : V) : V :=
  match a.l0 with
  | .w i =>
    if a = ⟨.w i, .w (i + 1), .w (i + 2), .w (i + 3)⟩ ∧ b.l0 = .w (i + 4) then
      ⟨.m1 i, .m1 (i + 1), .m1 (i + 2), .m1 (i + 3)⟩
    else junkV
  | _ => junkV

def msg2V (a b : V) : V :=
  match a.l0 with
  | .m1p i =>
    if a = ⟨.m1p i, .m1p (i + 1), .m1p (i + 2), .m1p (i + 3)⟩ ∧ b.l2 = .w (i + 14) ∧
        b.l3 = .w (i + 15) ∧ i + 19 < 64 then
      ⟨.w (i + 16), .w (i + 17), .w (i + 18), .w (i + 19)⟩
    else junkV
  | _ => junkV

def shufV (v : V) (imm : Nat) : V := V.ofFn fun j => v.get (imm / 4 ^ j % 4)

def alignV (a b : V) (imm : Nat) : V :=
  V.ofFn fun j => if j + imm / 4 < 4 then b.get (j + imm / 4) else a.get (j + imm / 4 - 4)

/-! ## Accepted instruction forms -/

inductive Op where
  /-- MOVDQU/MOVDQA xmm, m128. -/
  | ld (al : Bool) (d : Nat) (a : Addr)
  /-- MOVDQU/MOVDQA m128, xmm. -/
  | st (al : Bool) (a : Addr) (s : Nat)
  /-- MOVDQA xmm, xmm. -/
  | mov (al : Bool) (d s : Nat)
  | pshufd (d s imm : Nat)
  | pshufb (d s : Nat)
  | padd (d s : Nat)
  | paddM (d : Nat) (a : Addr)
  | pblendw (d s imm : Nat)
  | palignr (d s imm : Nat)
  | sha (op : ShaOp) (d s : Nat)

def Op.toInstr : Op → Instr
  | .ld al d a => .sseMov al (.xmm d) (.mem a)
  | .st al a s => .sseMov al (.mem a) (.xmm s)
  | .mov al d s => .sseMov al (.xmm d) (.xmm s)
  | .pshufd d s imm => .pshufd d (.xmm s) imm
  | .pshufb d s => .sseOp .pshufb d (.xmm s)
  | .padd d s => .sse (.pint (.add 32) d (.xmm s))
  | .paddM d a => .sse (.pint (.add 32) d (.mem a))
  | .pblendw d s imm => .sse (.pimm .pblendw d (.xmm s) imm)
  | .palignr d s imm => .sse (.pimm .palignr d (.xmm s) imm)
  | .sha op d s => .crypto (.sha op d (.xmm s))

/-- A guess at the Op behind an instruction. Only used through the check op.toInstr = i. -/
def Op.ofInstr : Instr → Option Op
  | .sseMov al (.xmm d) (.mem a) => some (.ld al d a)
  | .sseMov al (.mem a) (.xmm s) => some (.st al a s)
  | .sseMov al (.xmm d) (.xmm s) => some (.mov al d s)
  | .pshufd d (.xmm s) imm => some (.pshufd d s imm)
  | .sseOp .pshufb d (.xmm s) => some (.pshufb d s)
  | .sse (.pint (.add _) d (.xmm s)) => some (.padd d s)
  | .sse (.pint (.add _) d (.mem a)) => some (.paddM d a)
  | .sse (.pimm .pblendw d (.xmm s) imm) => some (.pblendw d s imm)
  | .sse (.pimm .palignr d (.xmm s) imm) => some (.palignr d s imm)
  | .crypto (.sha op d (.xmm s)) => some (.sha op d s)
  | _ => none

/-! ## Memory operands -/

/-- What a memory operand addresses: half k of the state buffer (rdi), 16-byte group q of the
block (rsi), or .rodata at offset o. -/
inductive Cell where
  | dst (k : Nat)
  | blk (q : Nat)
  | rod (o : Nat)
deriving DecidableEq, Repr

/-- The memory operand a of the instruction at offset pc of length len. -/
def cellOf (pc len : Nat) (a : Addr) : Option Cell :=
  if a.fs = false ∧ a.index = none then
    if a.rip then
      let addr := (base + pc + len + a.disp) % 2 ^ 64
      if rodataBase ≤ addr ∧ addr + 16 ≤ rodataBase + 272 ∧ addr % 16 = 0 then
        some (.rod (addr - rodataBase)) else none
    else
      match a.base with
      | some r =>
        if r = 7 then
          if a.disp = 0 then some (.dst 0) else if a.disp = 16 then some (.dst 1) else none
        else if r = 6 then
          if a.disp % 16 = 0 ∧ a.disp / 16 < 4 then some (.blk (a.disp / 16)) else none
        else none
      | none => none
  else none

/-- Little-endian n bytes of l at offset o. -/
def rdL (l : List Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => l.getD o 0 + 256 * rdL l (o + 1) n

def readCell (A : Abs) : Cell → V
  | .dst k => if k = 0 then A.d0 else A.d1
  | .blk q => V.ofFn fun j => .raw (4 * q + j)
  | .rod o => V.ofFn fun j => .lit (rdL rodata (o + 4 * j) 4)

/-- Unaligned accesses only to the state buffer and the block; .rodata reads are checked aligned
by cellOf. -/
def Cell.alOk (al : Bool) : Cell → Bool
  | .rod _ => true
  | _ => !al

/-! ## The interpreter -/

def aexec (pc len : Nat) (A : Abs) : Op → Option Abs
  | .ld al d a =>
    match cellOf pc len a with
    | some c => if c.alOk al then some { A with x := updX A.x d (readCell A c) } else none
    | none => none
  | .st al a s =>
    match cellOf pc len a with
    | some (.dst k) => if al = false then
        (if k = 0 then some { A with d0 := A.x s } else some { A with d1 := A.x s }) else none
    | _ => none
  | .mov _ d s => some { A with x := updX A.x d (A.x s) }
  | .pshufd d s imm => some { A with x := updX A.x d (shufV (A.x s) imm) }
  | .pshufb d s => if A.x s = maskV then some { A with x := updX A.x d ((A.x d).map bswT) } else none
  | .padd d s => some { A with x := updX A.x d (V.zip addT (A.x d) (A.x s)) }
  | .paddM d a =>
    match cellOf pc len a with
    | some (.rod o) => some { A with x := updX A.x d (V.zip addT (A.x d) (readCell A (.rod o))) }
    | _ => none
  | .pblendw d s imm => if imm = 240 then
      some { A with x := updX A.x d ⟨(A.x d).l0, (A.x d).l1, (A.x s).l2, (A.x s).l3⟩ } else none
  | .palignr d s imm => if imm % 4 = 0 ∧ imm < 16 then
      some { A with x := updX A.x d (alignV (A.x d) (A.x s) imm) } else none
  | .sha .sha256rnds2 d s => some { A with x := updX A.x d (rnds2V (A.x d) (A.x s) (A.x 0)) }
  | .sha .sha256msg1 d s => some { A with x := updX A.x d (msg1V (A.x d) (A.x s)) }
  | .sha .sha256msg2 d s => some { A with x := updX A.x d (msg2V (A.x d) (A.x s)) }
  | .sha _ _ _ => none

/-- Run the interpreter from code offset pc until offset stop. -/
def runA (stop : Nat) : Nat → Nat → Abs → Option Abs
  | 0, _, _ => none
  | fuel + 1, pc, A =>
    if pc = stop then some A else
    if pc < codeLen then
      match decode (window pc) with
      | some (i, len) =>
        match Op.ofInstr i with
        | some op =>
          if op.toInstr = i then
            match aexec pc len A op with
            | some A' => runA stop fuel (pc + len) A'
            | none => none
          else none
        | none => none
      | none => none
    else none

/-- The abstract state at entry: the state buffer holds (a3, a2, a1, a0) and (e3, e2, e1, e0)
(the words H0..H7 of the incoming state), the registers hold nothing known. -/
def A0 : Abs := { x := fun _ => junkV, d0 := ⟨.a 3, .a 2, .a 1, .a 0⟩, d1 := ⟨.e 3, .e 2, .e 1, .e 0⟩ }

/-- The offset of the final ret. -/
def retOff : Nat := 834

def res : Option Abs := runA retOff 200 0 A0

/-- On return the buffer must hold the eight output words. -/
def check (A : Abs) : Bool :=
  A.d0 = ⟨.oa 3, .oa 2, .oa 1, .oa 0⟩ ∧ A.d1 = ⟨.oe 3, .oe 2, .oe 1, .oe 0⟩

end Sha256X86
