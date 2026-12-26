/- Small-step interfaces for the three monomorphizations of SHAKE start. -/
import HarnessX86.Adrs
import HarnessX86.Clone

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory

abbrev seedLoop (p n : Nat) : ByteLoop :=
  ⟨p+0x99,p+0x90,p+0xf0,13,15,0,32,n⟩

abbrev addrLoop (p : Nat) : ByteLoop :=
  ⟨p+0x159,p+0x150,p+0x1ac,15,4,0,32,32⟩

def SeedPro (p : Nat) : Prop :=
  ∀ (s : State) (pc : s.rip = BitVec.ofNat 64 p) (sp : Nat)
    (h4 : s.regs 4 = BitVec.ofNat 64 (sp+280)) (hs : sp + 288 ≤ 2^47)
    (hwa : s.mem.accessible sp 288 true) (hal : sp % 16 = 0),
    ReachesRet image (BitVec.ofNat 64 (p+0x99)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 14 = s.regs 2 ∧ t.regs 15 = s.regs 6 ∧
      t.regs 3 = s.regs 7 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = 0 ∧ t.regs 0 = 0 ∧
      t.mem = zeroBlocks (spill s (sp+240) [3,12,13,14,15]) (sp+32) 13

def Serialize (p : Nat) : Prop :=
  ∀ (s : State) (pc : s.rip = BitVec.ofNat 64 (p+0xf0)) (sp a : Nat)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (hs : sp + 32 ≤ 2^47)
    (h14 : s.regs 14 = BitVec.ofNat 64 a) (ha : a + 28 ≤ 2^47)
    (hwa : s.mem.accessible sp 32 true) (hra : s.mem.accessible a 28 false)
    (hsep : a+28 ≤ sp ∨ sp+32 ≤ a),
    ReachesRet image (BitVec.ofNat 64 (p+0x159)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = 0 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.mem = enc s.mem sp a

def CloneSeed (p : Nat) : Prop :=
  ∀ (s : State) (pc : s.rip = BitVec.ofNat 64 (p+0x1ac)) (sp : Nat)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (hs : sp + 288 ≤ 2^47)
    (hlo : 8 ≤ sp) (hwa : s.mem.accessible (sp-8) 8 true)
    (hac : s.mem.accessible 0x227da0 8 false) (got : s.mem.readLE 0x227da0 8 = 0x205990),
    ReachesRet image (0x205990#64) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = s.regs 3 ∧ t.regs 2 = 208 ∧
      t.regs 6 = BitVec.ofNat 64 (sp+32) ∧ saved s t ∧ t.mem = s.mem.writeLE (sp-8) 8 (p+0x1bf)

abbrev spillStart : List Nat := [3,12,13,14,15]

def SeedRet (p : Nat) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 (p+0x1bf) →
    t.regs 4 = BitVec.ofNat 64 sp → sp + 288 ≤ 2^47 → ret < 2^47 →
    t.mem.accessible sp 288 true → t.mem.readLE (sp+280) 8 = ret →
    slots s t.mem (sp+240) spillStart → t.regs 5 = s.regs 5 →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+288) ∧ saved s u ∧ u.mem = t.mem

structure SeedCode (p n : Nat) : Prop where
  pro : SeedPro p
  first : Body (seedLoop p n)
  next : Latch (seedLoop p n)
  addr : Serialize p
  second : Body (addrLoop p)
  last : Latch (addrLoop p)
  clone : CloneSeed p
  ret : SeedRet p

end HarnessX86.Process
