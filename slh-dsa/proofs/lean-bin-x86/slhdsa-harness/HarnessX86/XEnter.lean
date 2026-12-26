/- The entry test and return sequence of xmss_node. The 7th argument is
passed by value *above* the return address. -/
import HarnessX86.XConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

def Enter (x : X) : Prop :=
  ∀ (z : Args) (s : State) (i h : Nat), s.rip = BitVec.ofNat 64 x.entry →
    s.regs 4 = BitVec.ofNat 64 (z.sp+x.frame-8) → Regs z s i h →
    z.sp+x.frame+4 ≤ 2^47 → h < 2^32 → z.layer < 2^32 →
    s.mem.accessible z.sp (x.frame+4) true → s.mem.readLE (z.sp+x.frame) 4 = z.layer →
    ReachesRet image (BitVec.ofNat 64 (if h=0 then x.leaf else x.inner)) s fun t =>
      In z t i h ∧ t.mem = spill s (z.sp+x.localSize) W.pushes

def Return (x : X) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 x.epilogue →
    t.regs 4 = BitVec.ofNat 64 sp → sp+x.frame ≤ 2^47 → ret < 2^47 →
    t.mem.accessible (sp+x.localSize) 56 true →
    slots s t.mem (sp+x.localSize) W.pushes → t.mem.readLE (sp+x.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+x.frame) ∧ saved s u ∧ u.mem = t.mem

macro "x_enter " inner:num leaf:num : tactic => `(tactic| (
  rintro z s i h pc h4 ⟨h7,h6,h2,h1,h8,h9⟩ up hh hl hw arg
  simp [n,W.n,frame,localSize,Nat.add_assoc] at h4 up hw arg ⊢
  janus64_run until [$inner,$leaf]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl⟩ <;>
      simp [setRegF,h7,h6,h2,h1,h8,h9] <;> bv_omega))

macro "x_return" : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [n,W.n,frame,localSize,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem enter16 : Enter x16 := by x_enter 0x21ba6d 0x21bafb
theorem ret16 : Return x16 := by x_return

theorem enter24 : Enter x24 := by x_enter 0x21f1cd 0x21f25b
theorem ret24 : Return x24 := by x_return

theorem enter32 : Enter x32 := by x_enter 0x222a8d 0x222b1b
theorem ret32 : Return x32 := by x_return

end X
end HarnessX86.Process
