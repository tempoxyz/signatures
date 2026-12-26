import HarnessX86.HashCode

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000


theorem tree16_enter : Hash.Enter tree16 := by
  simp only [Hash.Enter,tree16,Nat.reduceAdd,ite_true,ite_false,Bool.false_eq_true]
  intro s sp pc h4 lo hs hw
  rw [show sp+480-8 = sp+472 by omega] at h4
  janus64_run until [0x21c200]
  all_goals repeat' first | constructor | rfl | bv_omega | simp

theorem tree16_clone : Hash.Clone tree16 := by
  simp only [Hash.Clone,tree16,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero]
  intro s sp pc h4 lo hs hw ha got
  janus64_run until [0x205990]
  all_goals simp [saved,setRegF] <;> first | bv_omega | (constructor <;> bv_omega)

theorem tree16_zero : Hash.Zero tree16 := by
  simp only [Hash.Zero,tree16,Nat.add_zero]
  intro s sp pc h4 hs hal hw
  exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _⟩

theorem tree16_pad : Hash.Pad tree16 := by
  simp only [Hash.Pad,Hash.pos,tree16,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,ite_true,ite_false,Bool.false_eq_true]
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

theorem tree16_ret : Hash.Ret tree16 := by
  simp only [Hash.Ret,tree16,Nat.reduceAdd]
  intro s t sp ret pc h4 hs hr hw hm h r5 r13
  rw [show sp+480-8 = sp+472 by omega] at hm
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp only [Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] at g3 g12 g13 g14 g15 g5
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega

end HarnessX86.Process
