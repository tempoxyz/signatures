/- Composition of chain generation, streaming T_l (including rate crossings)
and the loop latch. A single induction serves all six SHAKE rows of Table 2. -/
import HarnessX86.WTurn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Body (w : W) : Prop extends ChainCode w where
  pack : Pack w
  rate : RateCode w.stream w.wrapPc
  turn : Turn w

theorem body16 : Body w16 := ⟨chainCode16,pack16,wots_rate16,turn16⟩
theorem body24 : Body w24 := ⟨chainCode24,pack24,wots_rate24,turn24⟩
theorem body32 : Body w32 := ⟨chainCode32,pack32,wots_rate32,turn32⟩

theorem Env.advance {m m' : Memory} (e : Env w z m) (reg : m'.regions = m.regions)
    (f : MemFrame m m' (w.used z.base)) : Env w z m' :=
  e.pass f reg (by have := e.lo; simp [used,stage];omega)

def lowPos (w : W) (z : Args) (m : Memory) := m.readLE (z.base+w.acc+200) 8 < 136

theorem Body.absorb (h : Body w) (e : Env w z s.mem) (pc : s.rip = BitVec.ofNat 64 w.done)
    (c : Core w z s i) (d : Static w z s.mem) (hi : i < w.len)
    (ix : s.mem.readLE (z.base+w.iSlot) 8 = i) (pos : w.lowPos z s.mem) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=w.len then w.finish else w.outer)) s fun t =>
      Ready w z t (i+1) ∧ MemFrame s.mem t.mem (w.used z.base) ∧ w.lowPos z t.mem ∧
      sponge t.mem (z.base+w.acc) = (outBytes s.mem (z.base+w.x) w.n).foldl
        Spec.Keccak.feed (sponge s.mem (z.base+w.acc)) := by
  obtain ⟨hn,hu,_,hx,a,b,g,_⟩ := h.shape.good
  have l := h.shape.layout
  have top := e.top
  have eq : w.frame = w.acc+264 := rfl
  have lo := e.lo
  refine bind (h.pack s z i pc c e.al (by omega) (e.wr (by omega) (by omega))
    d.layer d.tree e.layer) ?_
  rintro t pt rt ⟨v,t15,t0,mt⟩
  have ft : MemFrame s.mem t.mem [(z.base+w.a,z.base+w.a+w.n)] := by
    rw [mt];exact copy_frame _ _ _ _
  have et := e.pass ft rt (by simp;omega)
  have tp := ft.readLE (z.base+w.acc+200) 8 (by simp;omega)
  refine bind (h.rate.run t z.base pt v.r4 t15 (by simp only [stream,t0,tp])
    (by simp only [stream,tp];exact pos) (by omega) (by simp [stream];omega)
    (et.wr (by omega) (by simp [stream];omega)) et.const) ?_
  rintro u pu ru ⟨vu,fu,up,eu⟩
  simp only [stream] at fu up eu
  have f : MemFrame s.mem u.mem (w.used z.base) :=
    ft.trans fu (by simp [used,stage,rateAreas];intros;omega)
  have du := d.pass h.shape f
  have ix' : u.mem.readLE (z.base+w.iSlot) 8 = i := by
    rw [fu.readLE _ _ (by simp [rateAreas];omega),ft.readLE _ _ (by simp;omega),ix]
  refine (h.turn u z i pu (v.pass vu) (by omega) (by rw [f.accessible];exact e.wr (by omega) (by omega))
    ix' du.kp du.sk e.kp hi).mono ?_
  rintro t' ⟨r',mt'⟩
  rw [mt',eu,sponge_frame ft _ (by simp;omega)]
  exact ⟨r',f,up,by rw [mt,copy_out]⟩

variable {p : Spec.Params}

theorem Body.run (h : Body w) (e : Env w z s.mem)
    (pc : s.rip = BitVec.ofNat 64 w.outer) (r : Ready w z s 0)
    (d : Static w z s.mem) (pos : w.lowPos z s.mem)
    (fam : p.family = .shake) (hn : p.n = w.n) (hw : p.w = 16) (j : Nat) (hj : j ≤ w.len) :
    ReachesRet image (BitVec.ofNat 64 (if j=w.len then w.finish else w.outer)) s fun t =>
      Ready w z t j ∧ MemFrame s.mem t.mem (w.used z.base) ∧ w.lowPos z t.mem ∧
      sponge t.mem (z.base+w.acc) =
        ((List.range j).flatMap (endpoint p z (outBytes s.mem z.seed w.n) (outBytes s.mem z.sk w.n))).foldl
          Spec.Keccak.feed (sponge s.mem (z.base+w.acc)) := by
  induction j with
  | zero =>
    rw [ite_eq_right (by unfold len;omega : 0 ≠ w.len)]
    exact ReachesRet.done pc ⟨r,MemFrame.refl _ _,pos,rfl⟩
  | succ j ih =>
    refine bind (ih (by omega)) ?_
    rintro t pt rt ⟨r',ft,tp,et⟩
    rw [ite_eq_right (by omega : j ≠ w.len)] at pt
    have e' := e.advance rt ft
    have d' := d.pass h.shape ft
    have h256 : j < 256 := by have := h.shape.good.2.1;unfold len at hj;omega
    refine bind (h.endpoint e' pt r' h256 d' fam hn hw) ?_
    rintro u pu ru ⟨c,fu,ix,eu⟩
    have tp' : w.lowPos z u.mem := by
      unfold lowPos
      rw [fu.readLE _ _ ((h.shape.apart _).of_sub (by omega) (by omega))]
      exact tp
    refine (h.absorb (e'.stagePass ru fu) pu c (d'.pass h.shape (fu.mono (fun _ _ f => f.2)))
      (by omega) ix tp').mono ?_
    rintro v ⟨rv,fv,vp,ev⟩
    have f := ft.trans (rs' := w.stage z.base) (rs'' := w.used z.base) fu (fun _ _ f => ⟨f,f.2⟩)
    refine ⟨rv,f.trans fv (fun _ _ f => ⟨f,f⟩),vp,?_⟩
    have out := seedOutside e h.shape
    rw [ev,eu,sponge_frame fu _ (h.shape.apart _),et,bytes_frame ft z.seed _ out.1,
        bytes_frame ft z.sk _ out.2,List.range_succ,List.flatMap_append,List.foldl_append]
    simp

end W
end HarnessX86.Process
