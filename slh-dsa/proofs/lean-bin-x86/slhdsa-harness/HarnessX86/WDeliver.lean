import HarnessX86.WEnd
import HarnessX86.WCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


def regsNext (s t : State) (j : Nat) : Prop :=
  t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 12 = BitVec.ofNat 64 (j+1) ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14

theorem regsNext.prev (k : kept s t) (h : regsNext t u j) : regsNext s u j :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,h.2.2.2.1,
   h.2.2.2.2.1.trans k.2.2.2.2.1,h.2.2.2.2.2.trans k.2.2.2.2.2⟩

theorem Core.next (c : Core w z s i) (h : regsNext s t j) : Core w z t i :=
  ⟨h.1.trans c.r3,h.2.1.trans c.r4,h.2.2.1.trans c.r5,h.2.2.2.2.1.trans c.r13,
    h.2.2.2.2.2.trans c.r14⟩

def Update (w : W) (atPc src : Nat) : Prop :=
  ∀ (s : State) (sp j : Nat), s.rip = BitVec.ofNat 64 atPc →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 12 = BitVec.ofNat 64 j →
    j < 15 → sp%16 = 0 → sp+w.acc ≤ 2^47 → s.mem.accessible sp w.acc true →
    ReachesRet image (BitVec.ofNat 64 (if j+1=15 then w.done else w.body)) s fun t =>
      regsNext s t j ∧ t.mem = copyMem s.mem (sp+w.x) (sp+src) w.n

theorem update16 : Update w16 0x21c96d 96 := by
  intro s sp j pc h4 h12 hj hal hs hw
  simp only [n] at hs hw ⊢
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [0x21c984,0x21c6f0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_⟩
    · simp [regsNext,setRegF]
      bv_omega
    · exact store16 _ _ _

theorem update24 : Update w24 0x21ff10 96 := by
  intro s sp j pc h4 h12 hj hal hs hw
  simp only [n] at hs hw ⊢
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [0x220240,0x21ff31]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_⟩
    · simp [regsNext,setRegF]
      bv_omega
    · exact store24 s.mem (sp+96) (sp+32)

theorem wSetup24 (s : State) (pc : s.rip = 0x2201e1#64) :
    ReachesRet image (0x220229#64) s fun t =>
      t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ kept s t ∧ t.mem = s.mem := by
  janus64_run until [0x220229]
  simp [kept,setRegF]

theorem update32 : Update w32 0x2237a0 304 := by
  intro s sp j pc h4 h12 hj hal hs hw
  simp only [n] at hs hw ⊢
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [0x223ac0,0x2237c7]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_⟩
    · simp [regsNext,setRegF]
      bv_omega
    · exact store32 s.mem (sp+304) (sp+64)

theorem wSetup32 (s : State) (pc : s.rip = 0x223a60#64) :
    ReachesRet image (0x223aa9#64) s fun t =>
      t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ kept s t ∧ t.mem = s.mem := by
  janus64_run until [0x223aa9]
  simp [kept,setRegF]

end W
end HarnessX86.Process
