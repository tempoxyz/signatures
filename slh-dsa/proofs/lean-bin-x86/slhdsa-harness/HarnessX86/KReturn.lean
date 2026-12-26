/- Restore the three nonvolatile registers, return through the wrapper and
enter write_all with exactly the secret key. -/
import HarnessX86.KBuffers
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

def Return (r : Row) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.k.storesEnd →
    s.regs 4 = BitVec.ofNat 64 sp → sp+r.k.gap+192 ≤ 2^47 →
    s.mem.accessible sp r.k.gap true →
    s.mem.readLE (sp+r.k.frame-32) 8 = sp+r.k.gap →
    s.mem.readLE (sp+r.k.frame-24) 8 = sp+r.k.gap+128 →
    s.mem.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet →
    s.mem.readLE (sp+r.k.gap-8) 8 = r.apiRet →
    ReachesRet image 0x205900 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.gap-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.k.gap) ∧
      t.regs 6 = BitVec.ofNat 64 (4*r.k.n) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem = s.mem.writeLE (sp+r.k.gap-8) 8 r.k.written

def Public (k : K) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 k.written →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 14 = BitVec.ofNat 64 (sp+128) →
    ReachesRet image 0x204aa3 s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 7 = BitVec.ofNat 64 (sp+128) ∧
      t.regs 6 = BitVec.ofNat 64 (2*k.n) ∧ t.mem = s.mem

macro "k_return" : tactic => `(tactic| (
  intro s sp pc h4 hi hw sv3 sv14 ra ra'
  simp [n,X.n,W.n,Nat.add_assoc] at sv3 sv14 ra ra' hi hw ⊢
  janus64_run until [0x205900]
  all_goals bv_omega))

macro "k_public" : tactic => `(tactic| (
  intro s sp pc h4 h14
  simp [n,X.n,W.n]
  janus64_run until [0x204aa3]
  all_goals exact ReachesRet.done rfl ⟨h4,h14,rfl,rfl⟩))

theorem ret6 : Return r6 := by k_return
theorem ret7 : Return r7 := by k_return
theorem ret8 : Return r8 := by k_return
theorem ret9 : Return r9 := by k_return
theorem ret10 : Return r10 := by k_return
theorem ret11 : Return r11 := by k_return
theorem pub16 : Public kg16 := by k_public
theorem pub24 : Public kg24 := by k_public
theorem pub32 : Public kg32 := by k_public

end K
end HarnessX86.Process
