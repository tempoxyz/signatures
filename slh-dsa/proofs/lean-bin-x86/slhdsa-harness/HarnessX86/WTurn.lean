/- The outer counter compares against 35, 51 or 67, in the linked code. -/
import HarnessX86.WStream
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def Turn (w : W) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat), s.rip = BitVec.ofNat 64 w.last.done → Live w z s →
    z.base+96 ≤ 2^47 → s.mem.accessible z.base 96 true →
    s.mem.readLE (z.base+w.iSlot) 8 = i →
    s.mem.readLE (z.base+w.kSlot) 4 = z.kp →
    s.mem.readLE (z.base+w.skSlot) 8 = z.sk →
    z.kp < 2^32 → i < w.len →
    ReachesRet image (BitVec.ofNat 64 (if i+1=w.len then w.finish else w.outer)) s fun t =>
      Ready w z t (i+1) ∧ t.mem = s.mem

macro "w_turn " loop:num last:num : tactic => `(tactic| (
  intro s z i pc h up hw slot kp sk hk hi
  obtain ⟨h3,h4,h8,h12,h13,h14⟩ := h
  simp [n,len] at h3 h13 slot kp sk hi ⊢
  janus64_run until [$loop,$last]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,rfl⟩ <;>
      simp [setRegF,n,h3,h4,h8,h12,h13,h14] <;> bv_omega))

theorem turn16 : Turn w16 := by w_turn 0x21c6ae 0x21ca40
theorem turn24 : Turn w24 := by w_turn 0x21fec0 0x220320
theorem turn32 : Turn w32 := by w_turn 0x22375e 0x223b80

end W
end HarnessX86.Process
