/- Call rule derived from the induction hypothesis. The child has sufficient
stack space and can change only that space and its own designated output. -/
import HarnessX86.XFrame
import HarnessX86.XChildren
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {p : Spec.Params}

def childFrame (x : X) (z : Args) (k h : Nat) :=
  [(z.sp-room (h+1),z.sp-8),(z.sp+56+k*x.n,z.sp+56+k*x.n+x.n)]

theorem recurse (l : Layout x) (ih : x.Correct p h) (e : Env x z (h+1) s.mem)
    (k : Nat) (hk : k ≤ 1) (ret : Nat) (hr : ret < 2^47) (f : fits i h) (hh : h < 2^32)
    (pc : s.rip = BitVec.ofNat 64 x.entry) (r : Regs (x.child z k) s i h)
    (sp : s.regs 4 = BitVec.ofNat 64 (z.sp-8)) (ly : s.mem.readLE z.sp 4 = z.layer)
    (ra : s.mem.readLE (z.sp-8) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ saved s t ∧ MemFrame s.mem t.mem (x.childFrame z k h) ∧
      outBytes t.mem (z.sp+56+k*x.n) x.n = x.fromChildren z h s.mem p i := by
  have u := e.lo
  have a := l.max
  have eq : x.frame = 112+2*x.n := rfl
  have rl : room (h+1) = room h+176 := by unfold room;omega
  have sb : (x.child z k).sp+x.frame = z.sp := Nat.sub_add_cancel (by omega)
  have c : Call x (x.child z k) s i h :=
    ⟨e.down l k hk,r,pc,by rw [sb,sp],by rw [sb];exact ly,f,hh⟩
  refine (ih _ _ _ c ret (by rw [sb];exact ra) hr).mono ?_
  rintro t ⟨t4,v,ft,et⟩
  rw [sb] at t4
  exact ⟨t4,v,ft.mono (by simp [writes,child,childFrame];intros;omega),et⟩

theorem leftFrame (x : X) (z : Args) (m : Memory) (h : Nat) :
    MemFrame m (x.leftMem m z h) [(z.sp-8,z.sp+56)] := by
  unfold leftMem
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

theorem leftWords (x : X) (z : Args) (m : Memory) (h : Nat)
    (hl : z.layer < 2^32) (hr : x.left < 2^47) (hh : h+1 < 2^32)
    (hd : z.d < 2^47) (lo : 8 ≤ z.sp) :
    (x.leftMem m z h).readLE z.sp 4 = z.layer ∧
    (x.leftMem m z h).readLE (z.sp-8) 8 = x.left ∧
    (x.leftMem m z h).readLE (z.sp+40) 8 = h+1 ∧
    (x.leftMem m z h).readLE (z.sp+48) 8 = z.d := by
  unfold leftMem
  repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  all_goals omega


theorem leftRun (l : Layout x) (go : Left x) (ih : x.Correct p h) (e : Env x z (h+1) s.mem)
    (pc : s.rip = BitVec.ofNat 64 x.inner) (r : In z s i (h+1))
    (f : fits i (h+1)) (hh : h+1 < 2^32) :
    ReachesRet image (BitVec.ofNat 64 x.left) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ Tmp z t i h ∧ MemFrame s.mem t.mem (x.subframe z (h+1)) ∧
      t.mem.readLE (z.sp+40) 8 = h+1 ∧ t.mem.readLE (z.sp+48) 8 = z.d ∧
      outBytes t.mem (z.sp+56) x.n = x.fromChildren z h s.mem p (2*i) := by
  have lo := e.lo
  have up := e.top l
  have d := e.hi
  have min := l.min
  have k : x.frame = 112+2*x.n := rfl
  have low : 1664 ≤ room (h+1) := Nat.le_add_right _ _
  have hr : x.left < 2^47 := by have := l.live;unfold epilogue at this;unfold left;omega
  obtain ⟨fi,fj⟩ := f.children
  refine bind (go z s i h pc r (by omega) (by omega) (by omega) fj.lt hh e.layer
    (e.wr (by omega) (by omega))) ?_
  rintro t pt rt ⟨r',k',t4,mt⟩
  have ft : MemFrame s.mem t.mem (x.subframe z (h+1)) :=
    mt.symm ▸ (leftFrame x z s.mem h).mono (by simp [subframe,localSize];intros;omega)
  obtain ⟨ly,ra,ht,dt⟩ := leftWords x z s.mem h e.layer hr hh (by omega) (by omega)
  rw [← mt] at ly ra ht dt
  refine (recurse l ih (e.inside rt ft) 0 (by decide) x.left hr fi (by omega) pt r' t4 ly ra).mono ?_
  rintro u ⟨u4,sv,fu,eu⟩
  obtain ⟨sk,pk⟩ := e.seeds ft
  simp only [fromChildren,Nat.zero_mul,Nat.add_zero,sk,pk] at eu
  exact ⟨u4,k'.pass sv,ft.trans fu (by simp [subframe,childFrame,localSize];intros;omega),
    (fu.readLE _ _ (by simp [childFrame];omega)).trans ht,
    (fu.readLE _ _ (by simp [childFrame];omega)).trans dt,eu⟩

end X
end HarnessX86.Process
