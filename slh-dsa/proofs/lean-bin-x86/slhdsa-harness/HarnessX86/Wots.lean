/- End-to-end contracts of all three WOTS+ public-key generators. -/
import HarnessX86.WFinalize
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Code (w : W) : Prop where
  pro : Start w
  body : Body w
  finish : Finish w

theorem code16 : Code w16 := ⟨ws16,body16,fin16⟩
theorem code24 : Code w24 := ⟨ws24,body24,fin24⟩
theorem code32 : Code w32 := ⟨ws32,body32,fin32⟩

variable {p : Spec.Params} {a : Nat}

theorem Code.hash (h : Code w) (e : Call w z s a)
    (fam : p.family = .shake) (hn : p.n = w.n) (hw : p.w = 16) (hl : p.len = w.len) :
    ReachesRet image (BitVec.ofNat 64 w.store) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.base ∧ t.mem.readLE (z.base+w.dSlot) 8 = z.d ∧
      slots s t.mem (z.base+w.acc+208) pushes ∧ MemFrame s.mem t.mem (w.inFrame z.base) ∧
      outBytes t.mem (z.base+w.b) w.n =
        Spec.wotsPkGen p (outBytes s.mem z.sk w.n) (outBytes s.mem z.seed w.n) z.addr := by
  have lo := e.lo
  have sk := e.skAway
  have pk := e.pkLo
  have eq : w.frame = w.acc+264 := rfl
  have layout := h.pro.shape.layout
  obtain ⟨_,hu,_,x,aa,b,g,_⟩ := h.pro.shape.good
  refine bind (h.pro.run e) ?_
  rintro t pt rt ⟨ready,d,tp,ts,ft,et⟩
  have e' := e.internal rt ft
  refine bind (h.body.run e' pt ready d tp fam hn hw w.len (Nat.le_refl _)) ?_
  rintro u pu ru ⟨r,fu,up,eu⟩
  rw [ite_eq_left rfl] at pu
  have f := ft.trans (rs'' := w.inFrame z.base) fu (by simp [used,stage,inFrame];intros;omega)
  have su := ts.frame fu (by simp [pushes,used,stage];omega)
  have du := d.pass h.pro.shape fu
  refine (h.finish.run (e'.advance ru fu) pu r.r4 up).mono ?_
  rintro v ⟨v4,fv,ev⟩
  refine ⟨v4,(fv.readLE _ _ (by simp [finalArea];omega)).trans du.dst,
    su.frame fv (by simp [pushes,finalArea];omega),
    f.trans fv (by simp [inFrame,finalArea];intros;omega),?_⟩
  rw [ev,eu,et,bytes_frame ft z.seed _ (by simp [inFrame];omega),
      bytes_frame ft z.sk _ (by simp [inFrame];omega)]
  simp only [Spec.wotsPkGen,Spec.T,fam,hn,hl,Spec.shake256,List.foldl_append,mix]
  rfl

/-- Algorithm 6 on the complete program. All stack writes are below the
return slot. The caller may retain or reuse any other memory. -/
theorem Code.correct (h : Code w) (e : Call w z s a)
    (fam : p.family = .shake) (hn : p.n = w.n) (hw : p.w = 16) (hl : p.len = w.len)
    (ret : Nat) (ra : s.mem.readLE (z.base+w.frame-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.base+w.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem [(z.base-832,z.base+w.frame-8),(z.d,z.d+w.n)] ∧
      outBytes t.mem z.d w.n =
        Spec.wotsPkGen p (outBytes s.mem z.sk w.n) (outBytes s.mem z.seed w.n) z.addr := by
  have lo := e.lo
  have top := e.top
  have dl := e.dLo
  have eq : w.frame = w.acc+264 := rfl
  refine bind (h.hash e fam hn hw hl) ?_
  rintro t pt rt ⟨t4,td,ts,ft,et⟩
  have e' := e.internal rt ft
  refine Process.chain (h.finish.store t z.base z.d pt t4 e.al (by omega) e.dHi
    (e'.wr (by omega) (by omega)) e'.write td) ?_
  rintro u pu ⟨u4,mu⟩
  have fu : MemFrame t.mem u.mem [(z.d,z.d+w.n)] := by rw [mu];exact copy_frame _ _ _ _
  have f := ft.trans (rs'' := [(z.base-832,z.base+w.frame-8),(z.d,z.d+w.n)]) fu
    (fun _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩)
  refine (h.finish.ret s u z.base ret pu u4 top hr (by rw [fu.accessible];exact e'.wr (by omega) (by omega))
    (ts.frame fu (by simp [pushes];omega)) ((f.readLE _ _ (by simp;omega)).trans ra)).mono ?_
  rintro v ⟨v4,sv,mv⟩
  rw [mv]
  exact ⟨v4,sv,f,by rw [mu,copy_out,et]⟩

end W
end HarnessX86.Process
