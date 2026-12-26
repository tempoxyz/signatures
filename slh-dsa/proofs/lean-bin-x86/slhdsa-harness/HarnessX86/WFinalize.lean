/- Finish the public-key sponge, copy exactly n bytes, and return to the caller. -/
import HarnessX86.WExit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Finish (w : W) : Prop where
  shape : Shape w
  copy : FinalCopy w
  squeeze : Squeeze w
  store : Store w
  ret : Return w

theorem fin16 : Finish w16 := ⟨shape16,final16,squeeze16,write16,ret16⟩
theorem fin24 : Finish w24 := ⟨shape24,final24,squeeze24,write24,ret24⟩
theorem fin32 : Finish w32 := ⟨shape32,final32,squeeze32,write32,ret32⟩

def finalArea (w : W) (sp : Nat) := [(sp-296,sp),(sp+96,sp+w.acc)]

theorem Finish.run (h : Finish w) (e : Env w z s.mem) (pc : s.rip = BitVec.ofNat 64 w.finish)
    (r4 : s.regs 4 = BitVec.ofNat 64 z.base) (hp : w.lowPos z s.mem) :
    ReachesRet image (BitVec.ofNat 64 w.store) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.base ∧ MemFrame s.mem t.mem (w.finalArea z.base) ∧
      outBytes t.mem (z.base+w.b) w.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (z.base+w.acc))) 0 w.n := by
  obtain ⟨_,hu,_,x,a,b,c,_,_,_,_,_,_,_,_,hr,hs⟩ := h.shape.good
  have top := e.top
  have lo := e.lo
  have eq : w.frame = w.acc+264 := rfl
  refine Process.chain (h.copy s z.base pc r4 (by omega) (by omega)
    (e.wr (by omega) (by omega)) e.const.copy) ?_
  rintro t pt ⟨t4,t7,t6,t2,t3,mt⟩
  refine bind (copy_call s t z.base _ _ _ pt t4 t7 t6 t2 mt (by omega) (by omega) hr (by omega)
    (by omega) (by omega) (by omega) (by omega) (e.wr (by omega) (by omega))
    (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))) ?_
  rintro u pu ru ⟨u4,su,fu,eu⟩
  have et := e.pass fu (ru.trans (by rw [mt];rfl)) (by simp;omega)
  refine bind (h.squeeze u z.base pu u4 (su.r3.trans t3) (by omega) e.al (by omega)
    (et.wr (by omega) (by omega))) ?_
  rintro v pv rv ⟨v4,v7,v6,v2,mv⟩
  have fv : MemFrame u.mem v.mem [(z.base-8,z.base),(z.base+w.b,z.base+w.b+w.n)] := by
    rw [mv]
    exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  have e' := et.pass fv rv (by simp;omega)
  have ep := (sponge_frame fv (z.base+w.a) (by simp;omega)).trans eu
  have pos : v.mem.readLE (z.base+w.a+200) 8 < 136 :=
    by change (sponge v.mem (z.base+w.a)).2 < 136;rw [ep];exact hp
  have ra : v.mem.readLE (z.base-8) 8 = w.store := by
    rw [mv,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (finish_call v z.base _ _ _ _ pv v4 v7 v6 v2 ra hs (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (e'.wr (by omega) (by omega)) (e'.wr (by omega) (by omega))
    (e'.wr (by omega) (by omega)) pos e'.const.data).mono ?_
  rintro y ⟨y4,_,fy,ey⟩
  rw [ey,ep]
  exact ⟨y4,(fu.trans (rs'' := w.finalArea z.base) fv (by simp [finalArea];intros;omega)).trans fy
    (by simp [finalArea];intros;omega),rfl⟩

end W
end HarnessX86.Process
