/- WOTS+ PRF call on the in-image SHAKE path. -/
import HarnessX86.WLaunch
import HarnessX86.WBegin
import HarnessX86.WLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def stage (w : W) (sp : Nat) :=
  [(sp-832,sp),(sp+w.x,sp+w.x+w.n),(sp+w.iSlot,sp+w.iSlot+8),(sp+96,sp+w.acc)]

theorem Env.stagePass {m m' : Memory} (e : Env w z m) (reg : m'.regions = m.regions)
    (f : MemFrame m m' (w.stage z.base)) : Env w z m' :=
  e.pass f reg (by have := e.lo; simp [stage];omega)

theorem prfAddr_eq (m : Memory) (a : Nat) (z : Args) (i : Nat) (hi : i < 256)
    (hl : z.layer < 2^32) (hk : z.kp < 2^32) (ht : z.tree < 2^64) :
    adrs (prfAddr m a z i) a = {Spec.wotsSkAdrs z.addr with word2 := i} := by
  unfold adrs prfAddr
  simp only
  repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (by omega : i < 256^4)]
  rfl

theorem prfAddr_frame (m : Memory) (a : Nat) (z : Args) (i : Nat) :
    MemFrame m (prfAddr m a z i) [(a,a+28)] := by
  unfold prfAddr
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

structure ChainCode (w : W) : Prop extends Step w where
  launch : Launch w
  prf : w.hash.Code
  start : Begin w

theorem chainCode16 : ChainCode w16 := ⟨step16,launch16,hash16_code,begin16⟩
theorem chainCode24 : ChainCode w24 := ⟨step24,launch24,hash24_code,begin24⟩
theorem chainCode32 : ChainCode w32 := ⟨step32,launch32,hash32_code,begin32⟩

theorem ChainCode.prfCall (h : ChainCode w) (e : Env w z s.mem)
    (pc : s.rip = BitVec.ofNat 64 w.outer) (r : Ready w z s i) (hi : i < 256)
    {p : Spec.Params} (fam : p.family = .shake) (hn : p.n = w.n) :
    ReachesRet image (BitVec.ofNat 64 w.chain) s fun t =>
      Pointers w z t i ∧ MemFrame s.mem t.mem (w.stage z.base) ∧
      outBytes t.mem (z.base+w.x) w.n = Spec.PRF p (outBytes s.mem z.seed w.n)
        (outBytes s.mem z.sk w.n) {Spec.wotsSkAdrs z.addr with word2 := i} := by
  have lo := e.lo
  have top := e.top
  have eq : w.frame = w.acc+264 := rfl
  obtain ⟨_,_,one,x,a,ab,bc,_,_,_,hr,_⟩ := h.shape.good
  obtain ⟨_,_,_,al,_,bound,_⟩ := h.prf.good
  have l := h.shape.layout
  have pk := e.pkLo
  have sk := e.skAway
  have n : w.hash.n = w.n := rfl
  let sp := z.base - w.hash.frame
  have sb : sp + w.hash.frame = z.base := Nat.sub_add_cancel (by omega)
  have sa : sp%16 = 0 := by have := e.al;omega
  refine bind (h.launch s z i pc r hi e.layer e.kp e.tree (by omega) (by omega)
    (e.wr (by omega) (by omega))) ?_
  rintro t pt rt ⟨t4,t7,t6,t2,t1,st,mt⟩
  have ft : MemFrame s.mem t.mem [(z.base-8,z.base),(z.base+w.a,z.base+w.a+28)] := by
    rw [mt]
    exact (prfAddr_frame _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  have et := e.pass ft rt (by simp;omega)
  have args : w.hash.Args t sp (z.base+w.x) z.seed (z.base+w.a) z.sk z.sk :=
    ⟨pt,by rw [sb,t4],t7,t6,t2,t1,by simp [one],by omega,sa,by omega,by omega,
      et.wr (by omega) (by omega),et.wr (by omega) (by omega),et.const,
      e.pkHi,by omega,e.skHi,e.skHi,by omega,by omega,by omega,by omega,
      et.pkRead,et.rd (by omega) (by omega),et.skRead,et.skRead⟩
  have ra : t.mem.readLE (sp+w.hash.frame-8) 8 = w.chain := by
    rw [sb,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (h.prf.correct args _ ra hr).mono ?_
  rintro u ⟨u4,su,fu,eu⟩
  have sv := st.trans su
  refine ⟨⟨sv.r3.trans r.r3,by rw [u4,sb],sv.r5.trans r.r5,sv.r13.trans r.r13,sv.r14.trans r.r14⟩,
    ft.trans fu (by simp [stage];intros;omega),?_⟩
  have ad : adrs t.mem (z.base+w.a) = {Spec.wotsSkAdrs z.addr with word2 := i} := by
    rw [mt,adrs_frame (memFrame_writeLE' _ _ _ _) _ (by simp;omega),
        prfAddr_eq _ _ _ _ hi e.layer e.kp e.tree]
  rw [← n,eu,Hash.message,ad,Hash.extra,one,Spec.PRF,fam,hn,n,
      bytes_frame ft z.seed _ (by simp;omega),bytes_frame ft z.sk _ (by simp;omega)]
  rfl

end W
end HarnessX86.Process
