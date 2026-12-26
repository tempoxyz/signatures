/- The final call hashes the left child followed by the right child. -/
import HarnessX86.XJoin
import HarnessX86.XKids
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

variable {p : Spec.Params}

theorem joinFacts (l : Layout x) (e : Env x z (h+1) s.mem) (f : fits i (h+1))
    (hh : h+1 < 2^32) (m : t.mem = x.joinMem s.mem z i h) :
    MemFrame s.mem t.mem [(z.sp-8,z.sp+36)] ∧ t.mem.readLE (z.sp-8) 8 = x.joined ∧
    adrs t.mem (z.sp+8) = {z.addr.setTypeAndClear Spec.TREE with word2 := h+1,word3 := i} := by
  have lo : 8 ≤ z.sp := by have := e.lo;omega
  have hi := f.lt
  have hl := e.layer
  have ht := e.tree
  have live : x.joined < 2^47 := by have := l.live;unfold epilogue at this;unfold joined;omega
  rw [m]
  unfold joinMem
  refine ⟨?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · unfold adrs
    simp only [Nat.add_assoc,Nat.reduceAdd]
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)] | rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hi]
    simp only [Nat.add_sub_add_left,Nat.sub_self]
    rfl

structure Fork (x : X) : Prop where
  layout : Layout x
  l : Left x
  r : Right x
  pair : x.pair.Code
  callPair : Join x
  jump : Jump x

theorem fork16 : Fork x16 := ⟨layout16,left16,right16,tree16_code,join16,jump16⟩
theorem fork24 : Fork x24 := ⟨layout24,left24,right24,tree24_code,join24,jump24⟩
theorem fork32 : Fork x32 := ⟨layout32,left32,right32,tree32_code,join32,jump32⟩

theorem Fork.merge (k : Fork x) (m : Match x p) (e : Env x z (h+1) s.mem)
    (pc : s.rip = BitVec.ofNat 64 x.right) (r4 : s.regs 4 = BitVec.ofNat 64 z.sp)
    (r : Tmp z s i h) (f : fits i (h+1)) (hh : h+1 < 2^32)
    (ht : s.mem.readLE (z.sp+40) 8 = h+1) (dt : s.mem.readLE (z.sp+48) 8 = z.d) :
    ReachesRet image (BitVec.ofNat 64 x.epilogue) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (x.exitWrites z (h+1)) ∧
      outBytes t.mem z.d x.n = Spec.H p (outBytes s.mem z.seed x.n)
        {z.addr.setTypeAndClear Spec.TREE with word2 := h+1,word3 := i}
        (outBytes s.mem (z.sp+56) x.n ++ outBytes s.mem (z.sp+56+x.n) x.n) := by
  have l := k.layout
  have lo := e.lo
  have top := e.top l
  have pk := e.pkLo
  have dl := e.dest
  have eq : x.frame = 112+2*x.n := rfl
  have rm : 1664 ≤ room (h+1) := Nat.le_add_right _ _
  have size := l.pairSize
  have al := e.al
  obtain ⟨_,_,_,fa,_,bound,_⟩ := k.pair.good
  let sp := z.sp-x.pair.frame
  have sb : sp+x.pair.frame = z.sp := Nat.sub_add_cancel (by omega)
  have sa : sp%16 = 0 := by omega
  have hr : x.joined < 2^47 := by have := l.live;unfold epilogue at this;unfold joined;omega
  refine bind (k.callPair z s i h pc r4 r (by omega) (by omega) f.lt hh e.layer
    (e.wr (by omega) (by omega)) ht dt) ?_
  rintro t pt rt ⟨t4,t7,t6,t2,t1,t8,mt⟩
  obtain ⟨ft,ra,ad⟩ := joinFacts l e f hh mt
  have e' := e.pass rt ft (by simp;omega)
  have args : x.pair.Args t sp z.d z.seed (z.sp+8) (z.sp+56) (z.sp+56+x.n) :=
    ⟨pt,by rw [sb,t4],t7,t6,t2,t1,fun _ => t8,by omega,sa,by omega,by rw [size];exact e.hi,
     e'.wr (by omega) (by omega),by rw [size];exact e'.write,e'.const,
     by rw [size];exact e.pkHi,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
     by rw [size];exact e'.pkRead,e'.rd (by omega) (by omega),e'.rd (by omega) (by omega),
     e'.rd (by omega) (by omega)⟩
  refine Process.chain (k.pair.correct args _ (by rw [sb];exact ra) hr) ?_
  rintro u pu ⟨u4,_,fu,eu⟩
  refine (k.jump u pu).mono ?_
  rintro v ⟨vr,vm⟩
  rw [vr,vm,u4,sb]
  rw [Hash.message,ad,Hash.extra,l.two,size,bytes_frame ft z.seed _ (by simp;omega),
    bytes_frame ft (z.sp+56) _ (by simp <;> omega),bytes_frame ft (z.sp+56+x.n) _ (by simp <;> omega)] at eu
  rw [Spec.H,m.fam,m.hn]
  exact ⟨rfl,ft.trans fu (by simp [exitWrites,localSize];intros;omega),eu⟩

end X
end HarnessX86.Process
