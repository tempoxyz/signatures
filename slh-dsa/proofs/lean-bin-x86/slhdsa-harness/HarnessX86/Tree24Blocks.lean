import HarnessX86.HashCode

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000


theorem tree24_enter : Hash.Enter tree24 := by
  simp only [Hash.Enter,tree24,Nat.reduceAdd,ite_true,ite_false,Bool.false_eq_true]
  intro s sp pc h4 lo hs hw
  rw [show sp+496-8 = sp+488 by omega] at h4
  janus64_run until [0x21fa20]
  all_goals repeat' first | constructor | rfl | bv_omega | simp

theorem tree24_clone : Hash.Clone tree24 := by
  simp only [Hash.Clone,tree24,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero]
  intro s sp pc h4 lo hs hw ha got
  janus64_run until [0x205990]
  all_goals simp [saved,setRegF] <;> first | bv_omega | (constructor <;> bv_omega)

theorem tree24_zero : Hash.Zero tree24 := by
  simp only [Hash.Zero,tree24,Nat.add_zero]
  intro s sp pc h4 hs hal hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [hal,align] until [0x21fd38]
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

theorem tree24_pad : Hash.Pad tree24 := by
  simp only [Hash.Pad,Hash.pos,tree24,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,ite_true,ite_false,Bool.false_eq_true]
  intro s sp pc h4 lo hs hw ha hm
  janus64_run until [0x21a3c0]
  all_goals
    simp only [pad,xorAt,ofNat_readLE_one,Nat.add_assoc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMul,Nat.reduceMod]
    repeat' first | constructor | rfl | bv_omega
    first
    | rw [bytes_writeLE_outside _ (by omega)]
    | rw [bytes_writeLE_inside _ (by omega) (by omega), Nat.add_sub_add_left]
      have bv (v : Nat) : BitVec.ofNat 8 (v % 256) = BitVec.ofNat 8 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [bv]
    all_goals rfl

theorem tree24_ret : Hash.Ret tree24 := by
  simp only [Hash.Ret,tree24,Nat.reduceAdd]
  intro s t sp ret pc h4 hs hr hw hm h r5 r13
  rw [show sp+496-8 = sp+488 by omega] at hm
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have eq5 := r5 (by decide)
  simp only [Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] at g3 g12 g13 g14 g15
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega

end HarnessX86.Process
