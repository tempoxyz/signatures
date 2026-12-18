/- Connect the prologue to the loop invariant. -/
import HarnessX86.WStatic
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Call (w : W) (z : Args) (s : State) (a : Nat) : Prop extends Env w z s.mem where
  pc : s.rip = BitVec.ofNat 64 w.entry
  r4 : s.regs 4 = BitVec.ofNat 64 (z.base+w.frame-8)
  r7 : s.regs 7 = BitVec.ofNat 64 z.d
  r6 : s.regs 6 = BitVec.ofNat 64 z.sk
  r2 : s.regs 2 = BitVec.ofNat 64 z.seed
  r1 : s.regs 1 = BitVec.ofNat 64 a
  aLo : z.base+w.frame ≤ a
  aHi : a+20 ≤ 2^47
  readAddr : s.mem.accessible a 20 false
  srcTree : s.mem.readLE a 8 = z.tree
  srcLayer : s.mem.readLE (a+8) 4 = z.layer
  srcKp : s.mem.readLE (a+16) 4 = z.kp
  srcType : s.mem.readLE (a+12) 4 = 0

structure Start (w : W) : Prop extends Pro w where
  hoist : Hoist w
  prepare : Prepared w

theorem ws16 : Start w16 := ⟨pro16,hoist16,prep16⟩
theorem ws24 : Start w24 := ⟨pro24,hoist24,prep24⟩
theorem ws32 : Start w32 := ⟨pro32,hoist32,prep32⟩

theorem Env.internal {m m' : Memory} (e : Env w z m) (reg : m'.regions = m.regions)
    (f : MemFrame m m' (w.inFrame z.base)) : Env w z m' :=
  e.pass f reg (by have := e.lo; simp [inFrame];omega)

theorem Start.run (h : Start w) {a : Nat} (e : Call w z s a) :
    ReachesRet image (BitVec.ofNat 64 w.outer) s fun t =>
      Ready w z t 0 ∧ Static w z t.mem ∧ w.lowPos z t.mem ∧
      slots s t.mem (z.base+w.acc+208) pushes ∧ MemFrame s.mem t.mem (w.inFrame z.base) ∧
      sponge t.mem (z.base+w.acc) = mix (outBytes s.mem z.seed w.n ++ (Spec.wotsPkAdrs z.addr).bytes) := by
  have lo := e.lo
  have top := e.top
  have sk := e.skHi
  have dx := e.dHi
  have alo := e.aLo
  have pk := e.pkLo
  have eq : w.frame = w.acc+264 := rfl
  obtain ⟨_,hu,_,_,a0,b,g,_,_,hr,_⟩ := h.shape.good
  refine bind (h.enter s z a e.pc e.r4 e.r7 e.r6 e.r2 e.r1 (by omega) e.aLo e.aHi
    (by omega) (by omega) e.layer e.kp (e.wr (by omega) (by omega))
    e.readAddr e.srcTree e.srcLayer e.srcKp) ?_
  rintro t pt rt ⟨t4,t7,t6,t2,sv,mt⟩
  obtain ⟨early,ts,ft,ad,ra⟩ := h.installed s e.toBounds
  rw [← mt] at early ts ft ad ra
  have e' := e.internal rt ft
  refine bind (h.seed t z.base (z.base+w.acc) z.seed (z.base+w.a) w.seeded pt t4 t7 t6 t2 ra hr
    (by omega) (by omega) e.al (by omega) (by omega) e.pkHi (by omega) (by omega) (by omega)
    (e'.wr (by omega) (by omega)) (e'.wr (by omega) (by omega)) e'.pkRead
    (e'.rd (by omega) (by omega)) e'.const.copy) ?_
  rintro u pu ru ⟨u4,su,fu,up,eu⟩
  have f := ft.trans (rs'' := w.inFrame z.base) fu (by simp [inFrame];intros;omega)
  have e'' := e.internal (ru.trans rt) f
  refine (h.hoist u z a pu u4 (sv.pass su) (early.pass h.shape fu (by simp;omega))
    e.layer e.kp (by omega) e.tree (by omega) e.aHi (e''.wr (by omega) (by omega))
    (by rw [f.accessible];exact e.readAddr) (by rw [f.readLE _ _ (by simp [inFrame];omega),e.srcType])).mono ?_
  rintro v ⟨ready,mv⟩
  have fv : MemFrame u.mem v.mem [(z.base,z.base+96)] := by rw [mv];exact prepare_frame h.shape _ _
  refine ⟨ready,by rw [mv];exact h.prepare _ z (early.pass h.shape fu (by simp;omega)) e.toBounds,?_,
    (ts.frame fu (by simp [pushes];omega)).frame fv (by simp [pushes];omega),
    f.trans fv (by simp [inFrame];intros;omega),?_⟩
  · unfold lowPos
    rw [fv.readLE _ _ (by simp;omega),up];omega
  · rw [sponge_frame fv _ (by simp;omega),eu,ad,bytes_frame ft z.seed _ (by simp [inFrame];omega)]

end W
end HarnessX86.Process
