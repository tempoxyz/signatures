/- Height zero dispatches through the actual leaf call to Algorithm 6. -/
import HarnessX86.XFrame
import HarnessX86.XLeaf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {p : Spec.Params}

theorem leafFacts (l : Layout x) (e : Env x z 0 s.mem) (f : fits i 0)
    (m : t.mem = x.leafMem s.mem z i) :
    MemFrame s.mem t.mem (x.subframe z 0) ∧ t.mem.readLE (z.sp-8) 8 = x.epilogue ∧
    t.mem.readLE (z.sp+8) 8 = z.tree ∧ t.mem.readLE (z.sp+8+8) 4 = z.layer ∧
    t.mem.readLE (z.sp+8+12) 4 = 0 ∧ t.mem.readLE (z.sp+8+16) 4 = i := by
  have lo := e.lo
  have hi := f.lt
  have hl := e.layer
  have ht := e.tree
  have live := l.live
  rw [m]
  unfold leafMem
  constructor
  · repeat apply memFrame_write_in _ _ _ _ (by simp [subframe,room,localSize];intros;omega)
    exact MemFrame.refl _ _
  · simp only [Nat.add_assoc,Nat.reduceAdd]
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega

theorem base (l : Layout x) (a : Leaf x) (w : W.Code x.w) (m : Match x p) (e : Env x z 0 s.mem)
    (pc : s.rip = BitVec.ofNat 64 x.leaf) (r : In z s i 0) (f : fits i 0) :
    ReachesRet image (BitVec.ofNat 64 x.epilogue) s (x.Result p z i 0 s) := by
  have lo := e.lo
  have hi := e.top l
  have eq : x.frame = 112+2*x.n := rfl
  have rm : room 0 = 1664 := rfl
  have al := e.al
  have dl := e.dest
  have pl := e.pkLo
  have sl := e.skAway
  have size : x.w.n = x.n := rfl
  have fa : x.w.frame%16 = 0 := w.pro.shape.good.2.2.2.2.2.2.2.1
  have fu : x.w.frame ≤ 832 := w.pro.shape.good.2.2.2.2.2.2.2.2.1
  have sb : z.sp-x.w.frame+x.w.frame = z.sp := Nat.sub_add_cancel (by omega)
  refine bind (a z s i pc r (by omega) (by omega) f.lt e.layer (e.wr (by omega) (by omega))) ?_
  rintro t pt rt ⟨t4,t7,t6,t2,t1,mt⟩
  obtain ⟨ft,ra,tr,ly,ty,kp⟩ := leafFacts l e f mt
  have et := e.inside rt ft
  have args : W.Call x.w (z.wots x i) t (z.sp+8) := by
    refine ⟨⟨⟨?_,?_,?_,e.hi,?_,e.pkHi,?_,e.skHi,e.layer,e.tree,f.lt⟩,
      et.wr ?_ ?_,et.pkRead,et.skRead,et.write,et.const⟩,
      pt,?_,t7,t6,t2,t1,?_,?_,et.rd ?_ ?_,tr,ly,kp,ty⟩ <;>
      (try simp only [Args.wots,sb]) <;> first | exact t4 | omega
  refine (w.correct args m.fam m.hn m.hw m.len x.epilogue
    (by simp only [Args.wots,sb];exact ra) l.live).mono ?_
  rintro u ⟨u4,_,f',eu⟩
  simp only [Args.wots,sb] at u4 f' eu
  refine ⟨u4,ft.trans f' (by simp [exitWrites,subframe,localSize,n];intros;omega),?_⟩
  obtain ⟨sk,pk⟩ := e.seeds ft
  change outBytes u.mem z.d x.n = _
  rw [fromChildren,Spec.xmssNode,← sk,← pk]
  exact eu

end X
end HarnessX86.Process
