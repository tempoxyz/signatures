/- Assemble the TREE address from the parent index and preserved height. -/
import HarnessX86.XConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

def joinMem (x : X) (m : Memory) (z : Args) (i h : Nat) :=
  let m := m.writeLE (z.sp+16) 4 z.layer
  let m := m.writeLE (z.sp+8) 8 z.tree
  let m := m.writeLE (z.sp+20) 8 2
  let m := m.writeLE (z.sp+28) 4 (h+1)
  let m := m.writeLE (z.sp+32) 4 i
  m.writeLE (z.sp-8) 8 x.joined

def Join (x : X) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 x.right →
    s.regs 4 = BitVec.ofNat 64 z.sp → Tmp z s i h → 8 ≤ z.sp → z.sp+x.frame ≤ 2^47 →
    i < 2^32 → h+1 < 2^32 → z.layer < 2^32 → s.mem.accessible (z.sp-8) 64 true →
    s.mem.readLE (z.sp+40) 8 = h+1 → s.mem.readLE (z.sp+48) 8 = z.d →
    ReachesRet image (BitVec.ofNat 64 x.pair.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 z.d ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+8) ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+56) ∧ t.regs 8 = BitVec.ofNat 64 (z.sp+56+x.n) ∧
      t.mem = x.joinMem s.mem z i h

def Jump (x : X) : Prop :=
  ∀ s : State, s.rip = BitVec.ofNat 64 x.joined →
    ReachesRet image (BitVec.ofNat 64 x.epilogue) s fun t => t.regs = s.regs ∧ t.mem = s.mem

macro "x_join " head:num : tactic => `(tactic| (
  rintro z s i h pc h4 ⟨h3,h5,h12,h13,h14,h15⟩ lo up hi hh hl hw height dest
  simp [frame,n,W.n,Nat.add_assoc] at up ⊢
  janus64_run until [$head]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hi]
  all_goals repeat' first | constructor | bv_omega | rfl))

theorem join16 : Join x16 := by x_join 0x21c3e0
theorem jump16 : Jump x16 := by intro s pc; janus64_step; exact ReachesRet.done rfl ⟨rfl,rfl⟩

theorem join24 : Join x24 := by x_join 0x21fc00
theorem jump24 : Jump x24 := by intro s pc; janus64_step; exact ReachesRet.done rfl ⟨rfl,rfl⟩

theorem join32 : Join x32 := by x_join 0x2234b0
theorem jump32 : Jump x32 := by intro s pc; janus64_step; exact ReachesRet.done rfl ⟨rfl,rfl⟩

end X
end HarnessX86.Process
