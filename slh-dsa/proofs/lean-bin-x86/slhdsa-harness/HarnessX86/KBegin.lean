/- Create the root call, including the public seed copy and layer argument. -/
import HarnessX86.KBuffers
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

def Begin (k : K) : Prop :=
  ∀ (s : State) (sp layers h : Nat), s.rip = BitVec.ofNat 64 k.entry →
    s.regs 4 = BitVec.ofNat 64 (sp+k.frame-8) → s.regs 7 = BitVec.ofNat 64 layers →
    s.regs 6 = BitVec.ofNat 64 h → s.regs 2 = BitVec.ofNat 64 (sp+k.frame) →
    s.regs 1 = BitVec.ofNat 64 (sp+k.gap) → s.regs 8 = BitVec.ofNat 64 (sp+k.gap+128) →
    1 ≤ layers → layers ≤ 22 → h ≤ 9 → bssEnd ≤ sp → sp+k.gap+192 ≤ 2^47 →
    sp%16 = 0 → s.mem.accessible (sp-8) (8+k.frame) true → s.mem.accessible src 96 false →
    ReachesRet image (BitVec.ofNat 64 k.x.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+k.root) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+k.frame) ∧ t.regs 2 = 0 ∧ t.regs 1 = BitVec.ofNat 64 h ∧
      t.regs 8 = BitVec.ofNat 64 (sp+k.seed) ∧ t.regs 9 = 0 ∧
      t.regs 3 = BitVec.ofNat 64 (sp+k.gap+128) ∧ t.regs 14 = BitVec.ofNat 64 (sp+k.gap) ∧
      t.regs 15 = BitVec.ofNat 64 (sp+k.frame) ∧
      t.mem = k.beginMem s sp (layers-1)

macro "k_begin " head:num : tactic => `(tactic| (
  intro s sp layers h pc h4 h7 h6 h2 h1 h8 hl hu hh lo hi hal hw ha
  simp [src,bssEnd,inputBase,inputSize,Nat.add_assoc] at h4 h2 h1 h8 lo hi hw ha ⊢
  have align : ∀ k : Nat, (sp+k)%16 = k%16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$head]
  refine ⟨by bv_omega,by bv_omega,by bv_omega,by bv_omega,?_⟩
  rw [show (4294967295+layers%4294967296)%4294967296 = layers-1 by omega]
  simp [beginMem,n,X.n,W.n,src]
  all_goals first
  | rw [highFirst _ s.mem (sp+32) (src+48) 8]
  | rw [highFirst _ s.mem (sp+48) (src+64) 16]
  | rfl
  all_goals rfl))

theorem begin16 : Begin kg16 := by k_begin 0x21ba50
theorem begin24 : Begin kg24 := by k_begin 0x21f1b0
theorem begin32 : Begin kg32 := by k_begin 0x222a70

end K
end HarnessX86.Process
