/- Both recursive CALLs use the same SUB/PUSH frame. The parent stores the
destination and the original height across the two calls. -/
import HarnessX86.XConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

def leftMem (x : X) (m : Memory) (z : Args) (h : Nat) :=
  let m := m.writeLE z.sp 4 z.layer
  let m := m.writeLE (z.sp+48) 8 z.d
  let m := m.writeLE (z.sp+40) 8 (h+1)
  m.writeLE (z.sp-8) 8 x.left

def Left (x : X) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 x.inner →
    In z s i (h+1) → 8 ≤ z.sp → z.sp+x.frame ≤ 2^47 → z.d < 2^47 →
    2*i+1 < 2^32 → h+1 < 2^32 → z.layer < 2^32 → s.mem.accessible (z.sp-8) 64 true →
    ReachesRet image (BitVec.ofNat 64 x.entry) s fun t =>
      Regs (x.child z 0) t (2*i) h ∧ Tmp z t i h ∧
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.mem = x.leftMem s.mem z h

def Right (x : X) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 x.left →
    s.regs 4 = BitVec.ofNat 64 z.sp → Tmp z s i h →
    8 ≤ z.sp → z.sp+x.frame ≤ 2^47 → 2*i+1 < 2^32 → h < 2^32 → z.layer < 2^32 →
    s.mem.accessible (z.sp-8) 12 true →
    ReachesRet image (BitVec.ofNat 64 x.entry) s fun t =>
      Regs (x.child z 1) t (2*i+1) h ∧ Tmp z t i h ∧
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧
      t.mem = (s.mem.writeLE z.sp 4 z.layer).writeLE (z.sp-8) 8 x.right

macro "x_left " head:num : tactic => `(tactic| (
  rintro z s i h pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,h3⟩ lo up hd hi hh hl hw
  simp [frame,n,W.n] at up
  janus64_run until [$head]
  refine ⟨?_,?_,by bv_omega,by rw [Nat.mod_eq_of_lt hl]; all_goals rfl⟩
  all_goals constructor <;> simp [child,n,W.n,setRegF,h3,h4,h6,h8,h9] <;> bv_omega))

macro "x_right " head:num : tactic => `(tactic| (
  rintro z s i h pc h4 ⟨h3,h5,h12,h13,h14,h15⟩ lo up hi hh hl hw
  simp [frame,n,W.n] at up
  janus64_run until [$head]
  refine ⟨?_,?_,by bv_omega,by rw [Nat.mod_eq_of_lt hl]; all_goals rfl⟩
  all_goals constructor <;> simp [child,n,W.n,setRegF,h3,h5,h12,h13,h14,h15] <;> bv_omega))

theorem left16 : Left x16 := by x_left 0x21ba50
theorem right16 : Right x16 := by x_right 0x21ba50

theorem left24 : Left x24 := by x_left 0x21f1b0
theorem right24 : Right x24 := by x_right 0x21f1b0

theorem left32 : Left x32 := by x_left 0x222a70
theorem right32 : Right x32 := by x_right 0x222a70

end X
end HarnessX86.Process
