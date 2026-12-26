import HarnessX86.WThird
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


def Zero (w : W) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 w.copied →
    s.regs 4 = BitVec.ofNat 64 sp → sp%16 = 0 → sp+w.acc ≤ 2^47 →
    s.mem.accessible sp w.acc true →
    ReachesRet image (BitVec.ofNat 64 w.padPc) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem (w.live sp) ∧
      sponge t.mem (sp+w.a) = sponge s.mem (sp+w.a)

def Pad (w : W) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 w.padPc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 13 = BitVec.ofNat 64 (sp+w.a) → 248 ≤ sp → sp+w.acc ≤ 2^47 →
    s.mem.accessible (sp-248) (248+w.acc) true →
    s.mem.readLE (sp+w.a+200) 8 = w.n+32+w.n →
    ReachesRet image (0x21a3c0#64) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+w.a) ∧
      saved s t ∧ t.mem = (pad s.mem (sp+w.a) (w.n+32+w.n)).writeLE (sp-8) 8 w.result

macro "pad_chain" : tactic => `(tactic| (
  intro s sp pc h4 h13 lo up hw hm
  simp only [n,Nat.add_assoc,Nat.reduceAdd] at h13 up hw hm ⊢
  janus64_run until [0x21a3c0]
  exact ⟨by bv_omega,by simp [saved,setRegF],by
    simp only [pad,xorAt,ofNat_readLE_one,Nat.add_assoc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul,Nat.reduceMod]
    rw [bytes_writeLE_outside _ (by omega)]
    all_goals rfl⟩))

theorem zero16 : Zero w16 := by
  intro s sp pc h4 hal hs hw
  exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _,rfl⟩

theorem zero24 : Zero w24 := by
  intro s sp pc h4 hal hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  simp only [w24] at hs hw
  janus64_run [align] until [0x2201a2]
  have f : MemFrame s.mem ((s.mem.writeLE (sp+96) 16 0).writeLE (sp+112) 8 0) [(sp+96,sp+120)] := by
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  exact ⟨f.mono (by simp [live,w24];intros;omega),sponge_frame f _ (by simp [w24])⟩

theorem zero32 : Zero w32 := by
  intro s sp pc h4 hal hs hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  simp only [w32] at hs hw
  janus64_run [align] until [0x223a24]
  have f : MemFrame s.mem ((s.mem.writeLE (sp+320) 16 0).writeLE (sp+304) 16 0) [(sp+304,sp+336)] := by
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  exact ⟨f.mono (by simp [live,w32];intros;omega),sponge_frame f _ (by simp [w32])⟩

theorem pad16 : Pad w16 := by pad_chain
theorem pad24 : Pad w24 := by pad_chain
theorem pad32 : Pad w32 := by pad_chain

end W
end HarnessX86.Process
