/- All SHAKE instantiations of Algorithm 9 have the same control flow.
Offsets are relative to the first push. No depth or index is baked into
the instruction proof. -/
import HarnessX86.Wots
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

structure X where
  w : W
  pair : Hash
  entry : Nat

abbrev x16 : X := ⟨w16,tree16,0x21ba50⟩
abbrev x24 : X := ⟨w24,tree24,0x21f1b0⟩
abbrev x32 : X := ⟨w32,tree32,0x222a70⟩

namespace X
def n (x : X) := x.w.n
def localSize (x : X) := 56+2*x.n
def frame (x : X) := 112+2*x.n
def inner (x : X) := x.entry+0x1d
def left (x : X) := x.entry+0x4d
def right (x : X) := x.entry+0x6d
def joined (x : X) := x.entry+0xa9
def leaf (x : X) := x.entry+0xab
def epilogue (x : X) := x.entry+0xd6

/-- Reserved below a local frame. 1664 covers a complete WOTS+ invocation
and its largest child; each additional level contributes at most 176. -/
def room (h : Nat) := 1664 + 176*h

structure Layout (x : X) : Prop where
  min : 16 ≤ x.n
  max : x.n ≤ 32
  mod16 : x.frame%16 = 0
  live : x.epilogue < 2^47
  pairSize : x.pair.n = x.n
  two : x.pair.two = true

theorem layout16 : Layout x16 := by constructor <;> decide
theorem layout24 : Layout x24 := by constructor <;> decide
theorem layout32 : Layout x32 := by constructor <;> decide

structure Args where
  sp : Nat
  d : Nat
  sk : Nat
  seed : Nat
  layer : Nat
  tree : Nat

def Args.addr (z : Args) : Spec.Adrs := ⟨z.layer,z.tree,0,0,0,0⟩
def child (x : X) (z : Args) (k : Nat) : Args :=
  {z with sp := z.sp-x.frame, d := z.sp+56+k*x.n}

def Args.wots (z : Args) (x : X) (i : Nat) : W.Args :=
  ⟨z.sp-x.w.frame,z.seed,z.sk,z.d,z.layer,z.tree,i⟩

def subframe (x : X) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+x.localSize)]
def writes (x : X) (z : Args) (h : Nat) :=
  [(z.sp-room h,z.sp+x.frame-8),(z.d,z.d+x.n)]

structure Env (x : X) (z : Args) (h : Nat) (m : Memory) : Prop where
  lo : 0x240000+room h ≤ z.sp
  al : z.sp%16 = 0
  dest : z.sp+x.frame ≤ z.d
  hi : z.d+x.n ≤ 2^47
  pkLo : z.sp+x.frame ≤ z.seed
  pkHi : z.seed+x.n ≤ 2^47
  skAway : z.sk+x.n ≤ z.sp-room h ∨ z.sp+x.frame ≤ z.sk
  skHi : z.sk+x.n ≤ 2^47
  layer : z.layer < 2^32
  tree : z.tree < 2^64
  stack : m.accessible (z.sp-room h) (room h+x.frame+4) true
  write : m.accessible z.d x.n true
  pkRead : m.accessible z.seed x.n false
  skRead : m.accessible z.sk x.n false
  const : Tables m

def fits (i h : Nat) := (i+1)*2^h ≤ 2^32

structure Regs (z : Args) (s : State) (i h : Nat) : Prop where
  r7 : s.regs 7 = BitVec.ofNat 64 z.d
  r6 : s.regs 6 = BitVec.ofNat 64 z.sk
  r2 : s.regs 2 = BitVec.ofNat 64 i
  r1 : s.regs 1 = BitVec.ofNat 64 h
  r8 : s.regs 8 = BitVec.ofNat 64 z.seed
  r9 : s.regs 9 = BitVec.ofNat 64 z.tree

structure Call (x : X) (z : Args) (s : State) (i h : Nat) : Prop
    extends Env x z h s.mem, Regs z s i h where
  pc : s.rip = BitVec.ofNat 64 x.entry
  r4 : s.regs 4 = BitVec.ofNat 64 (z.sp+x.frame-8)
  arg : s.mem.readLE (z.sp+x.frame) 4 = z.layer
  fit : fits i h
  height : h < 2^32

structure In (z : Args) (s : State) (i h : Nat) : Prop extends Regs z s i h where
  r4 : s.regs 4 = BitVec.ofNat 64 z.sp
  r3 : s.regs 3 = BitVec.ofNat 64 z.layer

structure Tmp (z : Args) (s : State) (i h : Nat) : Prop where
  r3 : s.regs 3 = BitVec.ofNat 64 z.layer
  r5 : s.regs 5 = BitVec.ofNat 64 h
  r12 : s.regs 12 = BitVec.ofNat 64 z.seed
  r13 : s.regs 13 = BitVec.ofNat 64 z.tree
  r14 : s.regs 14 = BitVec.ofNat 64 i
  r15 : s.regs 15 = BitVec.ofNat 64 z.sk

structure Match (x : X) (p : Spec.Params) : Prop where
  fam : p.family = .shake
  hn : p.n = x.n
  hw : p.w = 16
  len : p.len = x.w.len

end X
end HarnessX86.Process
