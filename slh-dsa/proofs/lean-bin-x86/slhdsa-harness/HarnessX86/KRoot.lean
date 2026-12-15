/- The family-specific call invokes Algorithm 9 at (index 0, height h')
with tree 0 and layer d-1. All arguments and stack obligations are derived. -/
import HarnessX86.KParent
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

variable {sk prf pk : Bytes}

def rootBytes (p : Spec.Params) (sk pk : Bytes) :=
  Spec.xmssNode p sk 0 p.hp pk {Spec.Adrs.zero with layer := p.d-1}

structure Root (r : Row) : Prop where
  shape : Shape r.k
  row : ShapeRow r
  api : Api r
  start : Begin r.k
  xmss : X.Code r.k.x

theorem Root.invoke (c : Root r) (e : Space r.k sp s.mem) (a : Parent r sp s.mem sk prf pk)
    (key : outBytes s.mem (sp+r.k.seed) r.k.n = pk)
    (ly : s.mem.readLE sp 4 = r.p.d-1) (ra : s.mem.readLE (sp-8) 8 = r.k.nodeRet)
    (pc : s.rip = BitVec.ofNat 64 r.k.x.entry) (s4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (s7 : s.regs 7 = BitVec.ofNat 64 (sp+r.k.root)) (s6 : s.regs 6 = BitVec.ofNat 64 (sp+r.k.frame))
    (s2 : s.regs 2 = 0) (s1 : s.regs 1 = BitVec.ofNat 64 r.p.hp)
    (s8 : s.regs 8 = BitVec.ofNat 64 (sp+r.k.seed)) (s9 : s.regs 9 = 0) :
    ReachesRet image (BitVec.ofNat 64 r.k.nodeRet) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ Space r.k sp t.mem ∧ Parent r sp t.mem sk prf pk ∧
      outBytes t.mem (sp+r.k.root) r.k.n = rootBytes r.p sk pk := by
  have lo : src+96 ≤ sp-4096 ∧ 0x240000+4096 ≤ sp := by
    have := e.lo;unfold bssEnd inputBase inputSize at this;unfold src;omega
  have hi := e.hi
  have al := e.al
  have l := c.shape.slots
  have g := c.shape.gap
  have u := c.shape.size
  have layers := c.row.layers
  have hp := c.row.hp
  have len : r.k.x.n = r.k.n := rfl
  have rm : X.room r.p.hp ≤ 3248 := by unfold X.room;omega
  have xf : r.k.x.frame ≤ 176 := by unfold X.frame;omega
  have align := c.xmss.fork.layout.mod16
  let z := r.k.node sp r.p
  have sb : z.sp+r.k.x.frame = sp := Nat.sub_add_cancel (by omega)
  have env : X.Env r.k.x z r.p.hp s.mem := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,e.wr ?_ ?_,e.wr ?_ ?_,
      accessible_read_of_write _ (e.wr ?_ ?_), accessible_read_of_write _ (e.wr ?_ ?_),e.const⟩
    all_goals simp only [z,node]
    all_goals omega
  have call : X.Call r.k.x z s 0 r.p.hp := ⟨env,⟨s7,s6,s2,s1,s8,s9⟩,pc,
    by rw [sb];exact s4, by rw [sb];exact ly,c.row.fit,by omega⟩
  refine bind (c.xmss.correct c.row.good r.p.hp _ _ _ call r.k.nodeRet
    (by rw [sb];exact ra) c.shape.live.1) ?_
  rintro t pt rt ⟨t4,sv,ft,et⟩
  rw [sb] at t4
  rw [X.writes,sb] at ft
  simp only [z,node] at ft
  simp only [X.fromChildren,z,node] at et
  have out : Outside src 96 [(sp-r.k.x.frame-X.room r.p.hp,sp-8),(sp+r.k.root,sp+r.k.root+r.k.x.n)] :=
    by simp;omega
  refine ReachesRet.done pt ⟨t4,sv,e.pass rt ft (by simp;unfold src at lo;omega),
    a.pass c.shape ft out (by simp;omega),?_⟩
  rw [← len,et,len,key,a.secret]
  rfl

theorem Root.run (c : Root r) (e : Space r.k sp s.mem) (data : Data r.k s.mem sk prf pk)
    (pc : s.rip = BitVec.ofNat 64 (target r.id)) (op : s.regs 0 = 0)
    (size : s.regs 1 = BitVec.ofNat 64 (3*r.k.n)) (s4 : s.regs 4 = BitVec.ofNat 64 (sp+r.k.gap)) :
    ReachesRet image (BitVec.ofNat 64 r.k.nodeRet) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap) ∧ t.regs 15 = BitVec.ofNat 64 (sp+r.k.frame) ∧
      Space r.k sp t.mem ∧ Parent r sp t.mem sk prf pk ∧
      outBytes t.mem (sp+r.k.root) r.k.n = rootBytes r.p sk pk := by
  have lo := e.lo
  have hi := e.hi
  have g := c.shape.gap
  have b : 0x240000+4096 ≤ sp := by unfold bssEnd inputBase inputSize at lo;omega
  refine bind (c.api s sp pc op size s4 (by omega) (by omega) e.al
    (e.wr (by omega) (by omega)) e.input) ?_
  rintro t pt rt ⟨t4,t7,t6,t2,t1,t8,t3,t14,mt⟩
  obtain ⟨o,ft⟩ := outer c.shape c.row e data mt
  have et := e.pass rt ft (by simp;omega)
  refine bind (c.start t sp _ _ pt t4 t7 t6 t2 t1 t8 c.row.layers.1 c.row.layers.2 c.row.hp
    (by omega) hi e.al (et.wr (by omega) (by omega)) et.input) ?_
  rintro u pu ru ⟨u4,u7,u6,u2,u1,u8,u9,u3,u14,u15,mu⟩
  obtain ⟨a,fu,key,ly,ra⟩ := inner c.shape c.row et o t3 t14 mu
  refine (c.invoke (et.pass ru fu (by simp;omega)) a key ly ra pu u4 u7 u6 u2 u1 u8 u9).mono ?_
  rintro v ⟨v4,sv,ev,av,hv⟩
  exact ⟨v4,sv.r3.trans u3,sv.r14.trans u14,sv.r15.trans u15,ev,av,hv⟩

end K
end HarnessX86.Process
