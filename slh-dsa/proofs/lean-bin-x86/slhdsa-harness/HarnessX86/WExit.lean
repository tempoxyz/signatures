/- The final copy, call, stores and ABI return. -/
import HarnessX86.WReady
import HarnessX86.Finalize
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def FinalCopy (w : W) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 w.finish → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp+w.acc+208 ≤ 2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+w.a) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+w.acc) ∧ t.regs 2 = 208 ∧
      t.regs 3 = BitVec.ofNat 64 (sp+w.a) ∧ t.mem = s.mem.writeLE (sp-8) 8 w.output

def Squeeze (w : W) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 w.output → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 3 = BitVec.ofNat 64 (sp+w.a) → 8 ≤ sp → sp%16 = 0 → sp+w.acc ≤ 2^47 →
    s.mem.accessible (sp-8) (8+w.acc) true →
    ReachesRet image 0x21a930 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+w.a) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+w.b) ∧ t.regs 2 = BitVec.ofNat 64 w.n ∧
      t.mem = (s.mem.writeLE (sp+w.b) w.n 0).writeLE (sp-8) 8 w.store

def Store (w : W) : Prop :=
  ∀ (s : State) (sp d : Nat), s.rip = BitVec.ofNat 64 w.store → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+w.acc ≤ d → d+w.n ≤ 2^47 → s.mem.accessible sp w.acc true →
    s.mem.accessible d w.n true → s.mem.readLE (sp+w.dSlot) 8 = d →
    ReachesRet image (BitVec.ofNat 64 w.ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = copyMem s.mem d (sp+w.b) w.n

def Return (w : W) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 w.ret → t.regs 4 = BitVec.ofNat 64 sp →
    sp+w.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible (sp+w.acc+208) 56 true →
    slots s t.mem (sp+w.acc+208) pushes → t.mem.readLE (sp+w.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+w.frame) ∧ saved s u ∧ u.mem = t.mem

macro "w_copy" : tactic => `(tactic| (
  rintro s sp pc h4 lo hi hw ⟨ha,got⟩
  simp [Nat.add_assoc] at hi
  janus64_run until [0x205990]
  all_goals bv_omega))

theorem zeros24 (m : Memory) (sp : Nat) :
    (m.writeLE (sp+336) 16 0).writeLE (sp+352) 8 0 = m.writeLE (sp+336) 24 0 := by
  refine mem_ext rfl (fun x => ?_)
  simp only [writeLE, Nat.zero_div]
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

theorem zeros32 (m : Memory) (sp : Nat) :
    (m.writeLE (sp+352) 16 0).writeLE (sp+336) 16 0 = m.writeLE (sp+336) 32 0 :=
  zeroPair m (sp+336) 16 16

macro "w_squeeze" : tactic => `(tactic| (
  intro s sp pc h4 h3 lo hal hi hw
  simp [n] at h3 hi hw ⊢
  have align : ∀ k : Nat, (sp+k)%16 = k%16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [0x21a930]
  repeat' first | constructor | bv_omega | rfl | rw [zeros24] | rw [zeros32]))

macro "w_store " head:num " via " store:ident " at " off:num : tactic => `(tactic| (
  intro s sp d pc h4 hal lo hi hw hd dst
  simp [n] at lo hi hw hd dst ⊢
  have align : ∀ k : Nat, (sp+k)%16 = k%16 := by
    intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$head]
  exact $store s.mem (sp+$off) d))

macro "w_ret" : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [frame,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem final16 : FinalCopy w16 := by w_copy
theorem squeeze16 : Squeeze w16 := by w_squeeze
theorem write16 : Store w16 := by w_store 0x21ca8b via store16 at 304
theorem ret16 : Return w16 := by w_ret

theorem final24 : FinalCopy w24 := by w_copy
theorem squeeze24 : Squeeze w24 := by w_squeeze
theorem write24 : Store w24 := by w_store 0x220386 via store24 at 336
theorem ret24 : Return w24 := by w_ret

theorem final32 : FinalCopy w32 := by w_copy
theorem squeeze32 : Squeeze w32 := by w_squeeze
theorem write32 : Store w32 := by w_store 0x223bdf via store32 at 336
theorem ret32 : Return w32 := by w_ret

end W
end HarnessX86.Process
