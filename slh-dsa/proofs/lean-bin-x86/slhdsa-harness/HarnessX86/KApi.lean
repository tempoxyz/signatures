/- Machine path from the dispatch-table target, through the selected Rust
API wrapper, to the family implementation. -/
import HarnessX86.KBuffers
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

def Api (r : Row) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 (target r.id) → s.regs 0 = 0 →
    s.regs 1 = BitVec.ofNat 64 (3*r.k.n) → s.regs 4 = BitVec.ofNat 64 (sp+r.k.gap) →
    bssEnd ≤ sp → sp+r.k.gap ≤ 2^47 → sp%16 = 0 →
    s.mem.accessible sp r.k.gap true → s.mem.accessible src 96 false →
    ReachesRet image (BitVec.ofNat 64 r.k.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.frame-8) ∧ t.regs 7 = BitVec.ofNat 64 r.p.d ∧
      t.regs 6 = BitVec.ofNat 64 r.p.hp ∧ t.regs 2 = BitVec.ofNat 64 (sp+r.k.frame) ∧
      t.regs 1 = BitVec.ofNat 64 (sp+r.k.gap) ∧ t.regs 8 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.regs 3 = BitVec.ofNat 64 (sp+r.k.gap) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem = apiMem r s.mem sp

macro "k_api " en:num start:num : tactic => `(tactic| (
  intro s sp pc op len h4 lo hi hal hw ha
  change s.rip = BitVec.ofNat 64 $en at pc
  simp [n,X.n,W.n,src,bssEnd,inputBase,inputSize,Nat.add_assoc] at len h4 lo hi hw ha ⊢
  have align : ∀ k : Nat, (sp+k)%16 = k%16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$start]
  refine ⟨by bv_omega,rfl,rfl,by bv_omega,by bv_omega,by bv_omega,?_⟩
  simp [apiMem,n,X.n,W.n,src]
  all_goals first
  | rw [highFirst _ s.mem (sp+96) src 8]
  | rw [highFirst _ s.mem (sp+112) src 16]
  | rfl))

theorem api6 : Api r6 := by k_api 0x20496b 0x223c00
theorem api7 : Api r7 := by k_api 0x204827 0x223c00
theorem api8 : Api r8 := by k_api 0x204a42 0x223c90
theorem api9 : Api r9 := by k_api 0x2046ec 0x223c90
theorem api10 : Api r10 := by k_api 0x2049d4 0x223d60
theorem api11 : Api r11 := by k_api 0x204608 0x223d60

end K
end HarnessX86.Process
