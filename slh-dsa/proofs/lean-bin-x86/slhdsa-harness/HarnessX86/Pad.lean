/- The inlined padding and Keccak calls in SHAKE's small hash functions. -/
import HarnessX86.Tables
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem squeeze_get (m : Memory) (p i n : Nat) (h : i+n ≤ 136) :
    Spec.Keccak.squeeze (lanesAt m p) i n = outBytes m (p+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Spec.Keccak.squeeze,ite_eq_right (by omega : i ≠ 136)]
    simp only
    rw [extractByte_lanesAt _ _ _ (by omega),ih _ (by omega),out_cons,Nat.add_assoc]

theorem perm_call (s : State) (sp p ret : Nat) (pc : s.rip = 0x21a3c0#64)
    (r4 : s.regs 4 = BitVec.ofNat 64 (sp-8)) (r7 : s.regs 7 = BitVec.ofNat 64 p)
    (ra : s.mem.readLE (sp-8) 8 = ret) (hr : ret < 2^47)
    (ho : ret < 0x21a3c0 ∨ 0x21a3c0 + 1382 ≤ ret)
    (hs : 248 ≤ sp) (hd : sp ≤ p) (hu : p+200 ≤ 2^47)
    (hw : s.mem.accessible (sp-248) 248 true) (hp : s.mem.accessible p 200 true)
    (g : program.DataLoaded s.mem) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp-248,sp),(p,p+200)] ∧
      lanesAt t.mem p = Spec.Keccak.permute (lanesAt s.mem p) := by
  have e4 := addrVal r4 (by omega)
  have e7 := addrVal r7 (by omega)
  have et : retAddrOf s = BitVec.ofNat 64 ret := by rw [retAddrOf,e4,ra]
  have pre : PermPre s := by
    unfold PermPre
    rw [e4,e7,ra,show sp-8-240 = sp-248 by omega]
    exact ⟨hr,ho,by omega,hw,hp,by omega,g⟩
  rw [← et]
  refine (inImage (permute_summary s pc pre)).mono ?_
  rintro t ⟨l,t4,r3,r5,r12,r13,r14,r15,f,_⟩
  rw [e7] at l
  rw [e4,e7,show sp-8+8=sp by omega,show sp-8-240=sp-248 by omega] at f
  exact ⟨by rw [t4,r4];bv_omega,⟨r3,r5,r12,r13,r14,r15⟩,f,l⟩

def pad (m : Memory) (p pos : Nat) : Memory :=
  let m' := xorAt m p pos 0x1f
  m'.writeLE (p+135) 1 (m'.bytes (p+135) ^^^ 128#8).toNat

theorem pad_frame (m : Memory) (p pos : Nat) (h : pos < 136) :
    MemFrame m (pad m p pos) [(p,p+200)] := by
  unfold pad xorAt
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

theorem pad_correct (m : Memory) (p pos : Nat) (h : pos < 136)
    (eq : m.readLE (p+200) 8 = pos) :
    Spec.Keccak.permute (lanesAt (pad m p pos) p) = Spec.Keccak.finalize (sponge m p) := by
  unfold pad
  rw [lanesAt_xorByte _ _ _ (by decide), lanes_xorAt _ _ _ _ (by omega)]
  simp only [Spec.Keccak.finalize,sponge,eq]
  rfl

theorem pad_call (s t : State) (sp p pos ret : Nat) (pc : t.rip = 0x21a3c0#64)
    (r4 : t.regs 4 = BitVec.ofNat 64 (sp-8)) (r7 : t.regs 7 = BitVec.ofNat 64 p)
    (hm : t.mem = (pad s.mem p pos).writeLE (sp-8) 8 ret) (hr : ret < 2^47)
    (ho : ret < 0x21a3c0 ∨ 0x21a3c0 + 1382 ≤ ret)
    (hs : 248 ≤ sp) (hd : sp ≤ p) (hu : p+200 ≤ 2^47)
    (hw : s.mem.accessible (sp-248) 248 true) (hp : s.mem.accessible p 200 true)
    (g : program.DataLoaded s.mem) (h : pos < 136) (eq : s.mem.readLE (p+200) 8 = pos) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-248,sp),(p,p+200)] ∧
      lanesAt u.mem p = Spec.Keccak.finalize (sponge s.mem p) := by
  have f : MemFrame s.mem t.mem [(sp-248,sp),(p,p+200)] := by
    rw [hm]
    exact (pad_frame s.mem p pos h).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  have g' : program.DataLoaded t.mem := by
    rw [hm]
    unfold pad xorAt
    refine dataLoaded_writeLE ?_ ?_
    · refine dataLoaded_writeLE ?_ ?_
      · exact dataLoaded_writeLE g (accessible_mono _ hp (by omega) (by omega))
      · simp only [accessible_writeLE];exact accessible_mono _ hp (by omega) (by omega)
    · simp only [accessible_writeLE];exact accessible_mono _ hw (by omega) (by omega)
  have ra : t.mem.readLE (sp-8) 8 = ret := by
    rw [hm,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (perm_call t sp p ret pc r4 r7 ra hr ho hs hd hu
    (by rw [f.accessible];exact hw) (by rw [f.accessible];exact hp) g').mono ?_
  rintro u ⟨u4,sv,fu,l⟩
  refine ⟨u4,sv,f.trans fu (by intro a n x;exact ⟨x,x⟩),?_⟩
  rw [l,hm,lanesAt_write_apart _ _ _ _ _ (by omega),pad_correct _ _ _ h eq]

end HarnessX86.Process
