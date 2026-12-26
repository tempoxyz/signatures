import HarnessX86.WAddr
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

macro "clear_chain " head:num : tactic => `(tactic| (
  intro s sp pc h4 hal hv hw
  simp only [Nat.reduceAdd,Nat.add_assoc] at hv hw
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$head]
  exact ⟨by simp [kept,setRegF],rfl⟩))

macro "emit_chain " head:num : tactic => `(tactic| (
  intro s z i j pc h4 h5 h12 hi hj hv hw words
  obtain ⟨hl,ht,hk,hz⟩ := words
  simp [lBE,kpBE,typBE,n,Nat.add_assoc] at hl ht hk hz hv hw
  have hb : revBytesNat 4 j < 2^32 := rev_bound _ _
  have hly : revBytesNat 4 z.layer < 2^32 := rev_bound _ _
  have hkp : revBytesNat 4 z.kp < 2^32 := rev_bound _ _
  janus64_run until [$head]
  refine ⟨by simp [kept,setRegF],?_⟩
  rw [Nat.mod_eq_of_lt hly,Nat.mod_eq_of_lt hkp,
      Nat.mod_eq_of_lt (by omega : i*16777216 < 4294967296),
      Nat.mod_eq_of_lt (by omega : j < 4294967296), Nat.mod_eq_of_lt hb]
  all_goals rfl))

theorem clear16 : Clear w16 := by clear_chain 0x21c769
theorem clear24 : Clear w24 := by clear_chain 0x21ffb9
theorem clear32 : Clear w32 := by clear_chain 0x223849
theorem ser16 : Serialize w16 := by emit_chain 0x21c829
theorem ser24 : Serialize w24 := by emit_chain 0x220089
theorem ser32 : Serialize w32 := by emit_chain 0x223909

end W
end HarnessX86.Process
