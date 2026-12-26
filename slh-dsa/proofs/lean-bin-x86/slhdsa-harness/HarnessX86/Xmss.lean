/- The two syntactic recursive calls are discharged by the same induction
hypothesis, at the child height. No hardware or evaluator shortcut. -/
import HarnessX86.XBase
import HarnessX86.XEnter
import HarnessX86.XMerge
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {p : Spec.Params}

theorem Fork.step (k : Fork x) (m : Match x p) (ih : x.Correct p h)
    (e : Env x z (h+1) s.mem) (pc : s.rip = BitVec.ofNat 64 x.inner)
    (r : In z s i (h+1)) (f : fits i (h+1)) (hh : h+1 < 2^32) :
    ReachesRet image (BitVec.ofNat 64 x.epilogue) s (x.Result p z i (h+1) s) := by
  refine bind (children k.layout k.l k.r ih e pc r f hh) ?_
  rintro t pt rt ⟨t4,kt,ft,ht,dt,lt',rt'⟩
  refine (k.merge m (e.inside rt ft) pt t4 kt f hh ht dt).mono ?_
  rintro u ⟨u4,fu,eu⟩
  refine ⟨u4,ft.trans fu (fun _ _ h => ⟨⟨h.1,trivial⟩,h⟩),?_⟩
  rw [eu,lt',rt',(e.seeds ft).2,fromChildren,fromChildren,fromChildren,Spec.xmssNode]

structure Code (x : X) : Prop where
  enter : Enter x
  leaf : Leaf x
  wots : x.w.Code
  fork : Fork x
  ret : Return x

theorem code16 : Code x16 := ⟨enter16,leaf16,W.code16,fork16,ret16⟩
theorem code24 : Code x24 := ⟨enter24,leaf24,W.code24,fork24,ret24⟩
theorem code32 : Code x32 := ⟨enter32,leaf32,W.code32,fork32,ret32⟩

theorem Code.wrap (c : Code x) (exec :
    ∀ (z : Args) (s : State) (i : Nat), Env x z h s.mem →
      s.rip = BitVec.ofNat 64 (if h=0 then x.leaf else x.inner) →
      In z s i h → fits i h → h < 2^32 →
      ReachesRet image (BitVec.ofNat 64 x.epilogue) s (x.Result p z i h s)) : x.Correct p h := by
  intro s z i r ret ra hr
  have top := r.top c.fork.layout
  have lo := r.lo
  have dl := r.dest
  have pk := r.pkLo
  have sk := r.skAway
  have eq : x.frame = x.localSize+56 := by unfold frame localSize;omega
  refine bind (c.enter z s i h r.pc r.r4 r.toRegs top r.height r.layer
    (r.wr (by omega) (by omega)) r.arg) ?_
  rintro t pt rt ⟨v,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp+x.localSize,z.sp+x.frame-8)] := by
    rw [mt]
    exact (spill_frame _ _ _).mono (by simp [W.pushes];intros;omega)
  have st : slots s t.mem (z.sp+x.localSize) W.pushes := by rw [mt];exact spill_ok _ _ _
  have e' := r.pass rt ft (by simp;omega)
  refine Process.chain (exec z t i e' pt v r.fit r.height) ?_
  rintro u pu ⟨u4,fu,eu⟩
  have f := ft.trans (rs'' := x.writes z h) fu (by simp [writes,exitWrites];intros;omega)
  refine (c.ret s u z.sp ret pu u4 (by omega) hr
    (by rw [f.accessible];exact r.wr (by omega) (by omega))
    (st.frame fu (by simp [exitWrites,W.pushes];omega))
    ((f.readLE _ _ (by simp [writes];omega)).trans ra)).mono ?_
  rintro v ⟨v4,sv,mv⟩
  rw [mv,eu,fromChildren,bytes_frame ft z.sk _ (by simp;omega),
      bytes_frame ft z.seed _ (by simp;omega)]
  exact ⟨v4,sv,f,rfl⟩

/-- For any fitting subtree, return with the exact Algorithm 9 node, restored
nonvolatile registers and stack pointer, and a depth-indexed write frame. -/
theorem Code.correct (c : Code x) (m : Match x p) (h : Nat) : x.Correct p h := by
  induction h with
  | zero =>
    apply c.wrap
    intro z s i e pc r f _
    exact base c.fork.layout c.leaf c.wots m e pc r f
  | succ h ih =>
    apply c.wrap
    intro z s i e pc r f hh
    exact c.fork.step m ih e pc r f hh

end X
end HarnessX86.Process
