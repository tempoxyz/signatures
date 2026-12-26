/- Read the same keypair and chain number as Algorithm 6, set the WOTS_PRF
domain, and call the linked one-input SHAKE routine. -/
import HarnessX86.WFirst
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Pointers (w : W) (z : Args) (s : State) (i : Nat) : Prop where
  r3 : s.regs 3 = BitVec.ofNat 64 (z.base+w.b)
  r4 : s.regs 4 = BitVec.ofNat 64 z.base
  r5 : s.regs 5 = BitVec.ofNat 64 i
  r13 : s.regs 13 = BitVec.ofNat 64 (z.base+w.a)
  r14 : s.regs 14 = BitVec.ofNat 64 z.seed

structure Ready (w : W) (z : Args) (s : State) (i : Nat) : Prop extends Pointers w z s i where
  r12 : s.regs 12 = BitVec.ofNat 64 z.layer
  r8 : s.regs 8 = BitVec.ofNat 64 z.tree
  r0 : s.regs 0 = BitVec.ofNat 64 z.kp
  sk : s.regs (if w.n = 16 then 15 else 1) = BitVec.ofNat 64 z.sk
  r7 : s.regs 7 = BitVec.ofNat 64 (z.base+w.x)

def prfAddr (m : Memory) (a : Nat) (z : Args) (i : Nat) : Memory :=
  let a0 := m.writeLE (a+8) 4 z.layer
  let a1 := a0.writeLE a 8 z.tree
  let a2 := a1.writeLE (a+12) 4 5
  let a3 := a2.writeLE (a+16) 4 z.kp
  let a4 := a3.writeLE (a+20) 4 i
  a4.writeLE (a+24) 4 0

def Launch (w : W) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat), s.rip = BitVec.ofNat 64 w.outer → Ready w z s i →
    i < 256 → z.layer < 2^32 → z.kp < 2^32 → z.tree < 2^64 →
    8 ≤ z.base → z.base+w.a+28 ≤ 2^47 → s.mem.accessible (z.base-8) (8+w.a+28) true →
    ReachesRet image (BitVec.ofNat 64 w.hash.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.base-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.base+w.x) ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.base+w.a) ∧
      t.regs 1 = BitVec.ofNat 64 z.sk ∧ saved s t ∧
      t.mem = (prfAddr s.mem (z.base+w.a) z i).writeLE (z.base-8) 8 w.chain

macro "w_launch " head:num : tactic => `(tactic| (
  intro s z i pc h hi hl hk ht lo up hw
  obtain ⟨⟨h3,h4,h5,h13,h14⟩,h12,h8,h0,hsk,h7⟩ := h
  simp [n,Nat.add_assoc] at hsk h7 h13 up hw
  janus64_run until [$head]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_⟩
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (by omega : i < 4294967296)]
  all_goals rfl))

theorem launch16 : Launch w16 := by w_launch 0x21acf0
theorem launch24 : Launch w24 := by w_launch 0x21e2a0
theorem launch32 : Launch w32 := by w_launch 0x221bd0

end W
end HarnessX86.Process
