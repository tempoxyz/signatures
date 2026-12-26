/- The indirect memcpy call: the target and return PC come from memory. -/
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def HasCopy (m : Memory) : Prop :=
  m.accessible 0x227da0 8 false = true ∧ m.readLE 0x227da0 8 = 0x205990

theorem HasCopy.frame {m t : Memory} {rs : List (Nat × Nat)}
    (h : HasCopy m) (f : MemFrame m t rs) (hsep : Outside 0x227da0 8 rs) : HasCopy t :=
  ⟨(f.accessible _ _ _).trans h.1, (f.readLE _ _ hsep).trans h.2⟩

theorem copy_call (s t : State) (sp d a ret : Nat) (pc : t.rip = 0x205990#64)
    (r4 : t.regs 4 = BitVec.ofNat 64 (sp-8)) (r7 : t.regs 7 = BitVec.ofNat 64 d)
    (r6 : t.regs 6 = BitVec.ofNat 64 a) (r2 : t.regs 2 = 208)
    (hm : t.mem = s.mem.writeLE (sp-8) 8 ret)
    (hlo : 8 ≤ sp) (hs : sp ≤ 2^47) (hr : ret < 2^47)
    (hd : d + 208 ≤ 2^47) (ha : a + 208 ≤ 2^47)
    (hna : sp ≤ a ∨ a+208 ≤ sp-8) (hnd : sp ≤ d ∨ d+208 ≤ sp-8)
    (hne : d+208 ≤ a ∨ a+208 ≤ d)
    (hwa : s.mem.accessible d 208 true) (hra : s.mem.accessible a 208 false)
    (hsp : s.mem.accessible (sp-8) 8 true) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-8,sp),(d,d+208)] ∧ sponge u.mem d = sponge s.mem a := by
  have e4 := addrVal r4 (by omega)
  have re : t.mem.readLE (t.regs 4).toNat 8 = ret := by
    rw [e4,hm,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have p : retAddrOf t = BitVec.ofNat 64 ret := by rw [retAddrOf,re]
  rw [← p]
  refine (copy208 t pc d a r7 r6 r2 hd ha hne (by rw [hm]; exact hwa)
    (by rw [hm]; exact hra) (by omega) (by omega)
    (by rw [e4,hm]; exact accessible_read_of_write _ hsp)).mono ?_
  rintro u ⟨_,u4,su,mu⟩
  have f := memFrame_writeLE' s.mem (sp-8) 8 ret
  rw [mu,hm,copy_sponge,sponge_frame f a (by simp; omega)]
  refine ⟨by rw [u4,r4]; bv_omega,su,?_,rfl⟩
  exact f.trans (copy_frame _ d a 208) (by intro x k h; exact ⟨⟨by have := h.1; omega,trivial⟩,h.2⟩)

end HarnessX86.Process
