import HarnessX86.SeedCode
import HarnessX86.Feed16
import HarnessX86.Feed24
import HarnessX86.Feed32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

macro "start_pro " head:num : tactic => `(tactic| (
  simp only [SeedPro,Nat.reduceAdd]
  intro s pc sp h4 hs hwa hal
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$head]
  all_goals first | bv_omega | exact ⟨by bv_omega,rfl⟩))

macro "start_enc " head:num : tactic => `(tactic| (
  simp only [Serialize,Nat.reduceAdd]
  intro s pc sp a h4 hs h14 ha hwa hra hsep
  janus64_run until [$head]
  all_goals rfl))

macro "start_copy" : tactic => `(tactic| (
  simp only [CloneSeed,Nat.reduceAdd]
  intro s pc sp h4 hs hlo hwa hac got
  janus64_run until [0x205990]
  exact ⟨by bv_omega,by bv_omega,by simp [saved,setRegF]⟩))

macro "start_ret" : tactic => `(tactic| (
  simp only [SeedRet,Nat.reduceAdd]
  intro s t sp ret pc h4 hs hr hw hm h r5
  have h3 := h 0 3 rfl
  have h12 := h 1 12 rfl
  have h13 := h 2 13 rfl
  have h14 := h 3 14 rfl
  have h15 := h 4 15 rfl
  simp only [Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd,Nat.add_zero] at h3 h12 h13 h14 h15
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem codeStart16 : SeedCode 0x21c200 16 := by
  refine ⟨?_,start16_1_body,start16_1_latch,?_,start16_2_body,start16_2_latch,?_,?_⟩
  · start_pro 0x21c299
  · start_enc 0x21c359
  · start_copy
  · start_ret

theorem codeStart24 : SeedCode 0x21fa20 24 := by
  refine ⟨?_,start24_1_body,start24_1_latch,?_,start24_2_body,start24_2_latch,?_,?_⟩
  · start_pro 0x21fab9
  · start_enc 0x21fb79
  · start_copy
  · start_ret

theorem codeStart32 : SeedCode 0x2232d0 32 := by
  refine ⟨?_,start32_1_body,start32_1_latch,?_,start32_2_body,start32_2_latch,?_,?_⟩
  · start_pro 0x223369
  · start_enc 0x223429
  · start_copy
  · start_ret

end HarnessX86.Process
