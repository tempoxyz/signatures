/- The bytes and return addresses that must survive the recursive call.
The parent never assumes the root is computed by an oracle. -/
import HarnessX86.KBegin
import HarnessX86.KApi
import HarnessX86.Input
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

variable {m m' : Memory} {sk prf pk : Bytes} {rs : List (Nat × Nat)}

structure Parent (r : Row) (sp : Nat) (m : Memory) (sk prf pk : Bytes) : Prop where
  secret : outBytes m (sp+r.k.frame) r.k.n = sk
  prf : outBytes m (src+r.k.n) r.k.n = prf
  pubkey : outBytes m (src+2*r.k.n) r.k.n = pk
  b : m.readLE (sp+r.k.frame-32) 8 = sp+r.k.gap
  c : m.readLE (sp+r.k.frame-24) 8 = sp+r.k.gap+128
  ra : m.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet
  ret : m.readLE (sp+r.k.gap-8) 8 = r.apiRet

theorem Parent.pass (a : Parent r sp m sk prf pk) (d : Shape r.k) (f : MemFrame m m' rs)
    (low : Outside src 96 rs) (upper : Outside (sp+r.k.seed) (r.k.gap-r.k.seed) rs) :
    Parent r sp m' sk prf pk := by
  have x := d.gap
  have l := d.slots
  have u := d.size
  exact ⟨(bytes_frame f _ _ (upper.of_sub (by omega) (by omega))).trans a.secret,
    (bytes_frame f _ _ (low.of_sub (by omega) (by omega))).trans a.prf,
    (bytes_frame f _ _ (low.of_sub (by omega) (by omega))).trans a.pubkey,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.b,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.c,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.ra,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.ret⟩

structure Outer (r : Row) (sp : Nat) (m : Memory) (sk prf pk : Bytes) : Prop where
  inputs : Data r.k m sk prf pk
  secret : outBytes m (sp+r.k.frame) r.k.n = sk
  ra : m.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet
  ret : m.readLE (sp+r.k.gap-8) 8 = r.apiRet

theorem outer (d : Shape r.k) (q : ShapeRow r) (e : Space r.k sp m)
    (a : Data r.k m sk prf pk) (eq : m' = apiMem r m sp) :
    Outer r sp m' sk prf pk ∧ MemFrame m m' [(sp+r.k.frame-8,sp+r.k.gap)] := by
  have x := d.gap
  have l := d.slots
  have u := d.size
  have lo : src+96 ≤ sp-4096 := by have := e.lo;unfold bssEnd inputBase inputSize at this;unfold src;omega
  have f : MemFrame m m' [(sp+r.k.frame-8,sp+r.k.gap)] := by
    rw [eq,apiMem]
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  refine ⟨⟨⟨by rw [bytes_frame f _ _ (by simp;omega),a.first],
    by rw [bytes_frame f _ _ (by simp;omega),a.second],
    by rw [bytes_frame f _ _ (by simp;omega),a.third]⟩,?_,?_,?_⟩,f⟩
  · rw [eq,apiMem,out_stable _ _ _ _ _ _ (by omega),out_store,out_read,a.first]
  · have := d.live
    rw [eq,apiMem,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · have := q.pc
    rw [eq,apiMem,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem inner (d : Shape r.k) (q : ShapeRow r) (e : Space r.k sp s.mem)
    (o : Outer r sp s.mem sk prf pk)
    (h3 : s.regs 3 = BitVec.ofNat 64 (sp+r.k.gap))
    (h14 : s.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128))
    (eq : m' = r.k.beginMem s sp (r.p.d-1)) :
    Parent r sp m' sk prf pk ∧ MemFrame s.mem m' [(sp-8,sp+r.k.frame-8)] ∧
    outBytes m' (sp+r.k.seed) r.k.n = pk ∧ m'.readLE sp 4 = r.p.d-1 ∧
    m'.readLE (sp-8) 8 = r.k.nodeRet := by
  have x := d.gap
  have l := d.slots
  have u := d.size
  have lo : src+96 ≤ sp-4096 := by have := e.lo;unfold bssEnd inputBase inputSize at this;unfold src;omega
  have top := e.hi
  have f : MemFrame s.mem m' [(sp-8,sp+r.k.frame-8)] := by
    rw [eq,beginMem]
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact (spill_frame _ _ _).mono (by simp;intros;omega)
  refine ⟨⟨by rw [bytes_frame f _ _ (by simp <;> omega),o.secret],
    by rw [bytes_frame f _ _ (by simp;omega),o.inputs.second],
    by rw [bytes_frame f _ _ (by simp;omega),o.inputs.third],?_,?_,
    by rw [f.readLE _ _ (by simp <;> omega),o.ra],
    by rw [f.readLE _ _ (by simp;omega),o.ret]⟩,f,?_,?_,?_⟩
  · rw [eq,beginMem]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [spill,readLE_self8,addrVal h3 (by omega)]
  · rw [eq,beginMem]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [spill,readLE_writeLE_disjoint _ _ (by omega),spill,
      show sp+r.k.frame-32+8 = sp+r.k.frame-24 by omega,readLE_self8,addrVal h14 (by omega)]
  · rw [eq,beginMem,out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega),
      out_store,out_read,o.inputs.third]
  · have := q.layers
    rw [eq,beginMem,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · have := d.live
    rw [eq,beginMem,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

end K
end HarnessX86.Process
