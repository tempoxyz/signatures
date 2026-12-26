/- Layout of SHAKE's single-input and two-input tweakable hashes. -/
import HarnessX86.SeedProof
import HarnessX86.Pad
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


structure Hash where
  n : Nat
  two : Bool
  dst : Nat
  frame : Nat
  rs : List Nat
  entry : Nat
  seed : Nat
  seeded : Nat
  clone : Nat
  cloned : Nat
  padPc : Nat
  out : Nat
  ret : Nat

abbrev hash16 : Hash := ⟨16,false,0,464,[3,12,14,15,5],0x21acf0,0x21c200,
  0x21ad10,0x21ad7f,0x21ad95,0x21ad95,0x21add9,0x21ae69⟩
abbrev hash24 : Hash := ⟨24,false,24,480,[3,12,14,15],0x21e2a0,0x21fa20,
  0x21e2c1,0x21e330,0x21e348,0x21e358,0x21e39f,0x21e40e⟩
abbrev hash32 : Hash := ⟨32,false,40,496,[3,12,14,15],0x221bd0,0x2232d0,
  0x221bf1,0x221c60,0x221c78,0x221c84,0x221ccb,0x221d3e⟩
abbrev tree16 : Hash := ⟨16,true,8,480,[3,12,13,14,15,5],0x21c3e0,0x21c200,
  0x21c407,0x21c4f0,0x21c508,0x21c508,0x21c54c,0x21c5dc⟩
abbrev tree24 : Hash := ⟨24,true,32,496,[3,12,13,14,15],0x21fc00,0x21fa20,
  0x21fc26,0x21fd10,0x21fd28,0x21fd38,0x21fd7f,0x21fdee⟩
abbrev tree32 : Hash := ⟨32,true,32,496,[3,12,13,14,15],0x2234b0,0x2232d0,
  0x2234d6,0x2235c0,0x2235d8,0x2235e4,0x22362b,0x22369e⟩

def Hash.pos (c : Hash) : Nat := c.n + 32 + (if c.two then c.n else 0) + c.n

def Hash.extra (c : Hash) (m : Memory) (a b : Nat) : Bytes :=
  if c.two then outBytes m a c.n ++ outBytes m b c.n else outBytes m a c.n

def Hash.Good (c : Hash) : Prop :=
  0 < c.n ∧ c.n ≤ 32 ∧ c.pos < 136 ∧ c.frame % 16 = 0 ∧
  c.dst + 416 + 8*c.rs.length + 8 = c.frame ∧ c.frame ≤ 512 ∧
  c.seeded < 2^47 ∧ c.cloned < 2^47 ∧ 0x21a3c0+1382 ≤ c.out ∧ c.out < 2^47

instance (c : Hash) : Decidable c.Good := by unfold Hash.Good; infer_instance

def Hash.Enter (c : Hash) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 c.entry → s.regs 4 = BitVec.ofNat 64 (sp+c.frame-8) →
    8 ≤ sp → sp + c.frame ≤ 2^47 → s.mem.accessible (sp-8) (c.frame+8) true →
    ReachesRet image (BitVec.ofNat 64 c.seed) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+c.dst) ∧
      t.regs 6 = s.regs 6 ∧ t.regs 2 = s.regs 2 ∧ t.regs 3 = s.regs 7 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs (if c.two then 8 else 1) ∧
      (c.two = true → t.regs 15 = s.regs 1) ∧
      t.mem = (spill s (sp+(c.dst+416)) c.rs).writeLE (sp-8) 8 c.seeded

def Hash.Input (c : Hash) : Prop :=
  ∀ (s : State) (sp a b : Nat),
    s.rip = BitVec.ofNat 64 c.seeded → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 14 = BitVec.ofNat 64 (if c.two then b else a) →
    (c.two = true → s.regs 15 = BitVec.ofNat 64 a) →
    sp + c.dst + 208 ≤ 2^47 → a+c.n ≤ 2^47 → b+c.n ≤ 2^47 →
    (a+c.n ≤ sp ∨ sp+c.dst+208 ≤ a) → (b+c.n ≤ sp ∨ sp+c.dst+208 ≤ b) →
    s.mem.accessible (sp+c.dst) 208 true → s.mem.accessible a c.n false →
    s.mem.accessible b c.n false → s.mem.readLE (sp+c.dst+200) 8 = c.n+32 →
    ReachesRet image (BitVec.ofNat 64 c.clone) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
      (c.two = false → t.regs 13 = s.regs 13) ∧
      MemFrame s.mem t.mem [(sp+c.dst, sp+c.dst+208)] ∧
      t.mem.readLE (sp+c.dst+200) 8 = c.pos ∧
      sponge t.mem (sp+c.dst) = (c.extra s.mem a b).foldl Spec.Keccak.feed (sponge s.mem (sp+c.dst))

def Hash.Clone (c : Hash) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 c.clone → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp + c.dst + 416 ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    s.mem.accessible 0x227da0 8 false → s.mem.readLE 0x227da0 8 = 0x205990 →
    ReachesRet image (0x205990#64) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+c.dst+208) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+c.dst) ∧ t.regs 2 = 208 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-8) 8 c.cloned

def Hash.Zero (c : Hash) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 c.cloned → s.regs 4 = BitVec.ofNat 64 sp →
    sp+c.dst ≤ 2^47 → sp%16 = 0 → s.mem.accessible sp c.dst true →
    ReachesRet image (BitVec.ofNat 64 c.padPc) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem [(sp,sp+c.dst)]

def Hash.Pad (c : Hash) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 c.padPc → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp + c.dst + 416 ≤ 2^47 →
    s.mem.accessible (sp-8) 8 true → s.mem.accessible (sp+c.dst+208) 208 true →
    s.mem.readLE (sp+c.dst+408) 8 = c.pos →
    ReachesRet image (0x21a3c0#64) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+c.dst+208) ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧
      t.mem = (pad s.mem (sp+c.dst+208) c.pos).writeLE (sp-8) 8 c.out

def Hash.Output (c : Hash) : Prop :=
  ∀ (s : State) (sp d : Nat),
    s.rip = BitVec.ofNat 64 c.out → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 3 = BitVec.ofNat 64 d → sp%16 = 0 → sp+c.dst+416 ≤ d → d+c.n ≤ 2^47 →
    s.mem.accessible sp (c.dst+416) true → s.mem.accessible d c.n true →
    ReachesRet image (BitVec.ofNat 64 c.ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ (c.n ≠ 16 → t.regs 5 = s.regs 5) ∧
      t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(sp,sp+c.dst),(d,d+c.n)] ∧
      outBytes t.mem d c.n = outBytes s.mem (sp+c.dst+208) c.n

def Hash.Ret (c : Hash) : Prop :=
  ∀ (s t : State) (sp ret : Nat),
    t.rip = BitVec.ofNat 64 c.ret → t.regs 4 = BitVec.ofNat 64 sp →
    sp+c.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible sp c.frame true →
    t.mem.readLE (sp+c.frame-8) 8 = ret → slots s t.mem (sp+(c.dst+416)) c.rs →
    (c.n ≠ 16 → t.regs 5 = s.regs 5) → (c.two = false → t.regs 13 = s.regs 13) →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+c.frame) ∧ saved s u ∧ u.mem = t.mem

structure Hash.Code (c : Hash) : Prop where
  good : c.Good
  seed : SeedCorrect c.seed c.n
  enter : c.Enter
  input : c.Input
  clone : c.Clone
  zero : c.Zero
  pad : c.Pad
  output : c.Output
  ret : c.Ret

end HarnessX86.Process
