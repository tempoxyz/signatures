import HarnessX86.HashCode
import HarnessX86.WordCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem out16_raw (m : Memory) (sp d p k : Nat) :
    let t := byteWrites (byteWrites m d (m.readLE p 8)) (d+8) (m.readLE (p+8) 8)
    MemFrame m t [(sp,sp+k),(d,d+16)] ∧ outBytes t d 16 = outBytes m p 16 := by
  dsimp only
  rw [byteWrites_ok,byteWrites_ok]
  constructor
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [out_join _ d 8 8,out_join m p 8 8,out_store,out_stable _ _ _ _ _ _ (by omega),
        out_store,out_read,out_read]

theorem hash16_out : Hash.Output hash16 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  change s.rip = 0x21add9#64 at pc
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.add_assoc] at he hd hw ho ⊢
  janus64_run until [0x21ae69]
  all_goals
    refine ⟨by simp,?_⟩
    exact out16_raw s.mem sp d (sp+208) 0

theorem tree16_out : Hash.Output tree16 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  change s.rip = 0x21c54c#64 at pc
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.add_assoc] at he hd hw ho ⊢
  janus64_run until [0x21c5dc]
  all_goals
    refine ⟨by simp,?_⟩
    exact out16_raw s.mem sp d (sp+216) 8

end HarnessX86.Process
