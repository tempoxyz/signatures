/- Output moves for the three WOTS+ chain loops. -/
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem wPull24 : PullBodyAt 0x220229 0x21ff10 96 128 24 552 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x21ff10,0x220229]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 24)] | rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+128)) = sp+128+i by omega,copy_single]
    all_goals simp [Nat.add_comm,Nat.add_left_comm]

theorem wPull32 : PullBodyAt 0x223aa9 0x2237a0 304 96 32 552 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x2237a0,0x223aa9]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 32)] | rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+96)) = sp+96+i by omega,copy_single]
    all_goals simp [Nat.add_comm,Nat.add_left_comm]

end HarnessX86.Process
