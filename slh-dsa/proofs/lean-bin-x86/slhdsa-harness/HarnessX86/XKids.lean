/- In particular, the right recursive call cannot overwrite the left child. -/
import HarnessX86.XRec
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {p : Spec.Params}

theorem children (l : Layout x) (a : Left x) (b : Right x) (ih : x.Correct p h)
    (e : Env x z (h+1) s.mem) (pc : s.rip = BitVec.ofNat 64 x.inner) (r : In z s i (h+1))
    (f : fits i (h+1)) (hh : h+1 < 2^32) :
    ReachesRet image (BitVec.ofNat 64 x.right) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ Tmp z t i h ∧ MemFrame s.mem t.mem (x.subframe z (h+1)) ∧
      t.mem.readLE (z.sp+40) 8 = h+1 ∧ t.mem.readLE (z.sp+48) 8 = z.d ∧
      outBytes t.mem (z.sp+56) x.n = x.fromChildren z h s.mem p (2*i) ∧
      outBytes t.mem (z.sp+56+x.n) x.n = x.fromChildren z h s.mem p (2*i+1) := by
  have lo := e.lo
  have up := e.top l
  have k : x.frame = 112+2*x.n := rfl
  have low : 1664 ≤ room (h+1) := Nat.le_add_right _ _
  have hr : x.right < 2^47 := by have := l.live;unfold epilogue at this;unfold right;omega
  have fj := f.children.2
  refine bind (leftRun l a ih e pc r f hh) ?_
  rintro t pt rt ⟨t4,kt,ft,ht,dt,et⟩
  have e' := e.inside rt ft
  refine bind (b z t i h pt t4 kt (by omega) (by omega) fj.lt (by omega) e.layer
    (e'.wr (by omega) (by omega))) ?_
  rintro u pu ru ⟨r',k',u4,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp-8,z.sp+4)] := by
    rw [mu];exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  have ft' := ft.trans (rs'' := x.subframe z (h+1)) fu (by simp [subframe,localSize];intros;omega)
  have ly : u.mem.readLE z.sp 4 = z.layer := by
    rw [mu,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt e.layer]
  have ra : u.mem.readLE (z.sp-8) 8 = x.right := by
    rw [mu,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (recurse l ih (e.inside (ru.trans rt) ft') 1 (by decide) x.right hr fj
    (by omega) pu r' u4 ly ra).mono ?_
  rintro v ⟨v4,sv,fv,ev⟩
  obtain ⟨sk,pk⟩ := e.seeds ft'
  simp only [fromChildren,Nat.one_mul,sk,pk] at ev
  have keep : Outside (z.sp+40) (16+x.n) (x.childFrame z 1 h) := by simp [childFrame];omega
  exact ⟨v4,k'.pass sv,ft'.trans fv (by simp [subframe,childFrame,localSize];intros;omega),
    by rw [fv.readLE _ _ (keep.of_sub (by omega) (by omega)),fu.readLE _ _ (by simp <;> omega),ht],
    by rw [fv.readLE _ _ (keep.of_sub (by omega) (by omega)),fu.readLE _ _ (by simp <;> omega),dt],
    by rw [bytes_frame fv _ _ (keep.of_sub (by omega) (by omega)),bytes_frame fu _ _ (by simp <;> omega),et],ev⟩

end X
end HarnessX86.Process
