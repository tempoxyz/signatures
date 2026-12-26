/- A full WOTS+ endpoint. The public-key accumulator is held outside the
transient write set, even when the 15 individual F calls clobber the stack. -/
import HarnessX86.WPrf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def used (w : W) (sp : Nat) := (sp+w.acc,sp+w.acc+208) :: w.stage sp

structure Static (w : W) (z : Args) (m : Memory) : Prop extends PreWords w z m where
  layer : m.readLE (z.base+w.lSlot) 4 = z.layer
  tree : m.readLE (z.base+w.tSlot) 8 = z.tree
  kp : m.readLE (z.base+w.kSlot) 4 = z.kp
  sk : m.readLE (z.base+w.skSlot) 8 = z.sk
  dst : m.readLE (z.base+w.dSlot) 8 = z.d

theorem Static.pass {m m' : Memory} (h : Static w z m) (d : Shape w)
    (f : MemFrame m m' (w.used z.base)) : Static w z m' := by
  obtain ⟨a,b,c⟩ := d.dynamic
  obtain ⟨_,_,_,x,aa,ab,bc,_⟩ := d.good
  have l := d.layout
  have v := d.avoid
  have i := d.separate
  constructor
  · constructor
    · rw [f.readLE _ _ (by simp [used,stage,lBE] <;> omega),h.l]
    · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.t]
    · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.k]
    · rw [f.readLE _ _ (by simp [used,stage,typBE] <;> omega),h.typ]
  · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.layer]
  · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.tree]
  · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.kp]
  · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.sk]
  · rw [f.readLE _ _ (by simp [used,stage] <;> omega),h.dst]

theorem Shape.apart (d : Shape w) (sp : Nat) :
    Outside (sp+w.acc) 208 (w.stage sp) := by
  obtain ⟨_,_,_,x,a,b,c,_⟩ := d.good
  have l := d.layout
  simp [stage];omega

theorem seedOutside (e : Env w z s.mem) (d : Shape w) :
    Outside z.seed w.n (w.used z.base) ∧ Outside z.sk w.n (w.used z.base) := by
  obtain ⟨_,_,_,x,a,b,c,_⟩ := d.good
  have l := d.layout
  have g := e.skAway
  have pk := e.pkLo
  simp [frame,used,stage] at g pk ⊢
  omega

def endpoint (p : Spec.Params) (z : Args) (pk sk : Bytes) (i : Nat) :=
  Spec.chain p (Spec.PRF p pk sk {Spec.wotsSkAdrs z.addr with word2 := i}) 0
    (p.w-1) pk {z.addr with word2 := i}

theorem ChainCode.endpoint (h : ChainCode w) (e : Env w z s.mem)
    (pc : s.rip = BitVec.ofNat 64 w.outer) (r : Ready w z s i) (hi : i < 256)
    (d : Static w z s.mem) {p : Spec.Params}
    (fam : p.family = .shake) (hn : p.n = w.n) (hw : p.w = 16) :
    ReachesRet image (BitVec.ofNat 64 w.done) s fun t =>
      Core w z t i ∧ MemFrame s.mem t.mem (w.stage z.base) ∧
      t.mem.readLE (z.base+w.iSlot) 8 = i ∧
      outBytes t.mem (z.base+w.x) w.n =
        W.endpoint p z (outBytes s.mem z.seed w.n) (outBytes s.mem z.sk w.n) i := by
  have top := e.top
  have eq : w.frame = w.acc+264 := rfl
  have a := h.shape.layout
  have b := h.shape.avoid
  refine bind (h.prfCall e pc r hi fam hn) ?_
  rintro t pt rt ⟨ct,ft,et⟩
  have e' := e.stagePass rt ft
  refine bind (h.start t z.base i pt ct.r4 ct.r5 hi (by omega) (e'.wr (by omega) (by omega))) ?_
  rintro u pu ru ⟨u3,u4,u5,u12,u13,u14,mu⟩
  have cu : Core w z u i := ⟨u3.trans ct.r3,u4,u5,u13.trans ct.r13,u14.trans ct.r14⟩
  have fu : MemFrame s.mem u.mem (w.stage z.base) := by
    rw [mu];exact ft.trans (memFrame_writeLE' _ _ _ _) (fun _ _ h => ⟨h,h.2.2.1,trivial⟩)
  have du := d.pass h.shape (fu.mono (rs':=w.used z.base) (fun _ _ f => f.2))
  refine (h.loop (e.stagePass (ru.trans rt) fu) cu pu u12 hi du.toPreWords fam hn 15 (by decide)).mono ?_
  rintro v ⟨cv,_,fv,ev⟩
  refine ⟨cv,fu.trans fv (by simp [stage,work];intros;omega),?_,?_⟩
  · rw [fv.readLE _ _ (by simp [work];omega),mu,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [ev,bytes_frame fu z.seed _ (seedOutside e h.shape).1.2,mu,
        out_stable _ _ _ _ _ _ (by omega),et,W.endpoint,hw]

end W
end HarnessX86.Process
