/- Shared machine layout for the WOTS+ public-key generators. -/
import HarnessX86.Hashes
import HarnessX86.RateProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


structure LoopPc where
  head : Nat
  latch : Nat
  done : Nat

/-- `x` is the current chain value. `a` and `b` are the two working sponges.
`acc` is the separate public-key sponge, live over the whole chain. -/
structure W where
  hash : Hash
  x : Nat
  a : Nat
  b : Nat
  acc : Nat
  lSlot : Nat
  tSlot : Nat
  kSlot : Nat
  skSlot : Nat
  dSlot : Nat
  iSlot : Nat
  treeBE : Nat
  entry : Nat
  seeded : Nat
  outer : Nat
  chain : Nat
  body : Nat
  first : LoopPc
  second : LoopPc
  cloned : Nat
  third : LoopPc
  copied : Nat
  padPc : Nat
  result : Nat
  done : Nat
  last : LoopPc
  wrapPc : Nat
  finish : Nat
  output : Nat
  store : Nat
  ret : Nat

abbrev w16 : W := ⟨hash16,32,96,304,520,12,72,16,64,56,80,88,
  0x21c600,0x21c662,0x21c6ae,0x21c6de,0x21c6f0,⟨0x21c769,0x21c760,0x21c7c0⟩,
  ⟨0x21c829,0x21c820,0x21c890⟩,0x21c8a1,⟨0x21c8b9,0x21c8b0,0x21c920⟩,
  0x21c931,0x21c931,0x21c96d,0x21c984,⟨0x21c9b9,0x21c9b0,0x21ca20⟩,0x21ca0c,
  0x21ca40,0x21ca5b,0x21ca7b,0x21ca8b⟩

abbrev w24 : W := ⟨hash24,32,128,336,552,8,72,4,24,64,80,88,
  0x21fe00,0x21fe74,0x21fec0,0x21feff,0x21ff31,⟨0x21ffb9,0x21ffb0,0x220020⟩,
  ⟨0x220089,0x220080,0x2200f0⟩,0x220101,⟨0x220119,0x220110,0x220180⟩,
  0x220191,0x2201a2,0x2201e1,0x220240,⟨0x220289,0x220280,0x220300⟩,0x2202df,
  0x220320,0x22033e,0x22036a,0x220386⟩

abbrev w32 : W := ⟨hash32,64,96,336,552,8,40,4,24,32,48,56,
  0x2236b0,0x223712,0x22375e,0x22378b,0x2237c7,⟨0x223849,0x223840,0x2238a0⟩,
  ⟨0x223909,0x223900,0x223970⟩,0x223981,⟨0x223999,0x223990,0x223a00⟩,
  0x223a11,0x223a24,0x223a60,0x223ac0,⟨0x223af9,0x223af0,0x223b60⟩,0x223b4c,
  0x223b80,0x223b9b,0x223bc3,0x223bdf⟩

namespace W

def n (w : W) := w.hash.n
def len (w : W) := 2*w.n+3
def frame (w : W) := w.acc + 264
def kpBE (w : W) := if w.n = 16 then 20 else 12
def lBE (w : W) := w.kpBE+4
def typBE (w : W) := w.kpBE+8

def one (w : W) : ByteLoop :=
  ⟨w.first.head,w.first.latch,w.first.done,15,14,0,w.a,w.n⟩
def two (w : W) : ByteLoop :=
  ⟨w.second.head,w.second.latch,w.second.done,15,4,w.b,w.a,32⟩
def three (w : W) : ByteLoop :=
  ⟨w.third.head,w.third.latch,w.third.done,15,4,w.x,w.b,w.n⟩
def stream (w : W) : ByteLoop :=
  ⟨w.last.head,w.last.latch,w.last.done,15,4,w.a,w.acc,w.n⟩

def Good (w : W) : Prop :=
  0 < w.n ∧ w.n ≤ 32 ∧ w.hash.two = false ∧
  w.x + w.n ≤ 96 ∧ 96 ≤ w.a ∧ w.a+208 ≤ w.b ∧ w.b+208 ≤ w.acc ∧
  w.frame % 16 = 0 ∧ w.frame ≤ 832 ∧ w.seeded < 2^47 ∧ w.chain < 2^47 ∧
  w.cloned < 2^47 ∧ w.copied < 2^47 ∧ 0x21a3c0+1382 ≤ w.result ∧ w.result < 2^47 ∧
  w.output < 2^47 ∧ w.store < 2^47

instance (w : W) : Decidable w.Good := by unfold Good; infer_instance

/-- Static arguments of a WOTS+ invocation. `base` is the lower end of the
local frame after the prologue, not the address at process entry. -/
structure Args where
  base : Nat
  seed : Nat
  sk : Nat
  d : Nat
  layer : Nat
  tree : Nat
  kp : Nat

def Args.addr (z : Args) : Spec.Adrs := ⟨z.layer,z.tree,Spec.WOTS_HASH,z.kp,0,0⟩

structure Bounds (w : W) (z : Args) : Prop where
  lo : 0x240000 ≤ z.base
  al : z.base % 16 = 0
  dLo : z.base + w.frame ≤ z.d
  dHi : z.d + w.n ≤ 2^47
  pkLo : z.base + w.frame ≤ z.seed
  pkHi : z.seed + w.n ≤ 2^47
  skAway : z.sk + w.n ≤ z.base-832 ∨ z.base + w.frame ≤ z.sk
  skHi : z.sk + w.n ≤ 2^47
  layer : z.layer < 2^32
  tree : z.tree < 2^64
  kp : z.kp < 2^32

structure Env (w : W) (z : Args) (m : Memory) : Prop extends Bounds w z where
  stack : m.accessible (z.base-832) (832+w.frame) true
  pkRead : m.accessible z.seed w.n false
  skRead : m.accessible z.sk w.n false
  write : m.accessible z.d w.n true
  const : Tables m

theorem Env.pass {w : W} {z : Args} {m m' : Memory} {rs : List (Nat × Nat)} (e : Env w z m)
    (h : MemFrame m m' rs) (hr : m'.regions = m.regions) (ho : Outside 0x200000 0x27db0 rs) :
    Env w z m' :=
  ⟨e.toBounds,(h.accessible _ _ _).trans e.stack,(h.accessible _ _ _).trans e.pkRead,
   (h.accessible _ _ _).trans e.skRead,(h.accessible _ _ _).trans e.write,e.const.frame h hr ho⟩

/-- Fixed pointer and chain-index registers. -/
structure Core (w : W) (z : Args) (s : State) (i : Nat) : Prop where
  r3 : s.regs 3 = BitVec.ofNat 64 (z.base+w.b)
  r4 : s.regs 4 = BitVec.ofNat 64 z.base
  r5 : s.regs 5 = BitVec.ofNat 64 (i * 2^24)
  r13 : s.regs 13 = BitVec.ofNat 64 (z.base+w.a)
  r14 : s.regs 14 = BitVec.ofNat 64 z.seed

/-- Big-endian address words hoisted out of the chain loop. -/
structure PreWords (w : W) (z : Args) (m : Memory) : Prop where
  l : m.readLE (z.base+w.lBE) 4 = Janus.Arm64.revBytesNat 4 z.layer
  t : m.readLE (z.base+w.treeBE) 8 = Janus.Arm64.revBytesNat 8 z.tree
  k : m.readLE (z.base+w.kpBE) 4 = Janus.Arm64.revBytesNat 4 z.kp
  typ : m.readLE (z.base+w.typBE) 4 = 0

def live (w : W) (sp : Nat) := [(sp-248,sp),(sp+96,sp+w.acc)]
def work (w : W) (sp : Nat) := [(sp-248,sp),(sp+w.x,sp+w.x+w.n),(sp+96,sp+w.acc)]

end W
end HarnessX86.Process
