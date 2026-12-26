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

def Begin (w : W) : Prop :=
  ∀ (s : State) (sp i : Nat), s.rip = BitVec.ofNat 64 w.chain → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 5 = BitVec.ofNat 64 i → i < 256 → sp+w.iSlot+8 ≤ 2^47 →
    s.mem.accessible (sp+w.iSlot) 8 true →
    ReachesRet image (BitVec.ofNat 64 w.body) s fun t =>
      t.regs 3 = s.regs 3 ∧ t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 5 = BitVec.ofNat 64 (i*2^24) ∧
      t.regs 12 = 0 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧
      t.mem = s.mem.writeLE (sp+w.iSlot) 8 i

macro "w_begin " head:num : tactic => `(tactic| (
  intro s sp i pc h4 h5 hi up hw
  simp only [Nat.add_assoc,Nat.reduceAdd] at up hw
  janus64_run until [$head]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  all_goals omega))

theorem begin16 : Begin w16 := by w_begin 0x21c6f0
theorem begin24 : Begin w24 := by w_begin 0x21ff31
theorem begin32 : Begin w32 := by w_begin 0x2237c7

end W
end HarnessX86.Process
