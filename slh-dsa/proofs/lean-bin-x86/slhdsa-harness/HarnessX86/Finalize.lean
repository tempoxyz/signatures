/- Nat-addressed call rule for the verified, linked Sponge::finish. -/
import HarnessX86.Frame
import HarnessX86.Spill
import HarnessX86.FinishProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem finish_call (s : State) (sp p d n ret : Nat) (pc : s.rip = 0x21a930#64)
    (r4 : s.regs 4 = BitVec.ofNat 64 (sp-8)) (r7 : s.regs 7 = BitVec.ofNat 64 p)
    (r6 : s.regs 6 = BitVec.ofNat 64 d) (r2 : s.regs 2 = BitVec.ofNat 64 n)
    (ra : s.mem.readLE (sp-8) 8 = ret) (hr : ret < 2^47)
    (lo : 296 ≤ sp) (up : sp ≤ p) (hp : p+208 ≤ 2^47) (hd : d+n ≤ 2^47)
    (hd' : sp ≤ d) (sep : d+n ≤ p ∨ p+208 ≤ d)
    (stack : s.mem.accessible (sp-296) 296 true)
    (input : s.mem.accessible p 208 true) (output : s.mem.accessible d n true)
    (pos : s.mem.readLE (p+200) 8 < 136) (g : program.DataLoaded s.mem) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp-296,sp-8),(p,p+200),(d,d+n)] ∧
      outBytes t.mem d n = Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem p)) 0 n := by
  have e4 := addrVal r4 (by omega)
  have e7 := addrVal r7 (by omega)
  have e6 := addrVal r6 (by omega)
  have e2 := addrVal r2 (by omega)
  have pre : FinPre s := by
    simp only [FinPre,e4,e7,e6,e2,ra,Nat.sub_sub,Nat.reduceAdd]
    exact ⟨hr,by omega,by omega,stack,by omega,accessible_mono _ input (by omega) (by omega),
      accessible_read_of_write _ (accessible_mono _ input (by omega) (by omega)),
      by omega,by omega,output,by omega,sep,by omega,g⟩
  have h := inImage (sponge_finish_correct s pc pre)
  rw [show retAddrOf s = BitVec.ofNat 64 ret by rw [retAddrOf,e4,ra]] at h
  refine h.mono ?_
  intro t ht
  simp only [FinOut,e4,e7,e6,e2,Nat.sub_sub,Nat.reduceAdd] at ht
  obtain ⟨et,t4,t3,t5,t12,t13,t14,t15,ft,_⟩ := ht
  exact ⟨by rw [t4,r4];bv_omega,⟨t3,t5,t12,t13,t14,t15⟩,ft,et⟩

end HarnessX86.Process
