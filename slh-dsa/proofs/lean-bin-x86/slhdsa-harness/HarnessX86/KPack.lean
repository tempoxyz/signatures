/- The exact FIPS 205 SK and PK arrays, and the write-side frame. -/
import HarnessX86.KRoot
import HarnessX86.KStores
import HarnessX86.KReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

variable {m m' : Memory} {sk prf pk : Bytes}

def KeyArrays (p : Spec.Params) (sp : Nat) (m : Memory) (sk prf pk : Bytes) :=
  let keys := Spec.slhKeygenInternal p sk prf pk
  outBytes m sp (4*p.n) = keys.1 ∧ outBytes m (sp+128) (2*p.n) = keys.2

theorem arrays (d : Shape r.k) (q : ShapeRow r) (a : Parent r sp m sk prf pk)
    (b : outBytes m (sp+r.k.root) r.k.n = rootBytes r.p sk pk)
    (eq : m' = r.k.storeMem m sp) :
    KeyArrays r.p (sp+r.k.gap) m' sk prf pk ∧
    MemFrame m m' [(sp+r.k.gap,sp+r.k.gap+192)] := by
  have len : r.p.n = r.k.n := q.good.hn
  have size := d.size
  rw [eq]
  constructor
  · unfold KeyArrays Spec.slhKeygenInternal storeMem
    simp only [len]
    rw [show 4*r.k.n = 3*r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) (3*r.k.n) r.k.n,
      show 3*r.k.n = 2*r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) (2*r.k.n) r.k.n,
      show 2*r.k.n = r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) r.k.n r.k.n,
      out_join _ (sp+r.k.gap+128) r.k.n r.k.n]
    repeat first | rw [out_store] | rw [out_stable _ _ _ _ _ _ (by omega)]
    simp only [out_read,a.secret,a.prf,← Nat.two_mul,a.pubkey,b,rootBytes]
    all_goals trivial
  · unfold storeMem
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _

structure Code (r : Row) : Prop extends Root r where
  store : Store r.k
  ret : Return r
  publicKey : Public r.k

theorem code6 : Code r6 := ⟨⟨shape16,shape6,api6,begin16,X.code16⟩,store16,ret6,pub16⟩
theorem code7 : Code r7 := ⟨⟨shape16,shape7,api7,begin16,X.code16⟩,store16,ret7,pub16⟩
theorem code8 : Code r8 := ⟨⟨shape24,shape8,api8,begin24,X.code24⟩,store24,ret8,pub24⟩
theorem code9 : Code r9 := ⟨⟨shape24,shape9,api9,begin24,X.code24⟩,store24,ret9,pub24⟩
theorem code10 : Code r10 := ⟨⟨shape32,shape10,api10,begin32,X.code32⟩,store32,ret10,pub32⟩
theorem code11 : Code r11 := ⟨⟨shape32,shape11,api11,begin32,X.code32⟩,store32,ret11,pub32⟩

theorem Code.toWrite (c : Code r) (e : Space r.k sp s.mem) (data : Data r.k s.mem sk prf pk)
    (pc : s.rip = BitVec.ofNat 64 (target r.id)) (op : s.regs 0 = 0)
    (size : s.regs 1 = BitVec.ofNat 64 (3*r.k.n)) (s4 : s.regs 4 = BitVec.ofNat 64 (sp+r.k.gap)) :
    ReachesRet image 0x205900 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.gap-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.k.gap) ∧
      t.regs 6 = BitVec.ofNat 64 (4*r.k.n) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem.readLE (sp+r.k.gap-8) 8 = r.k.written ∧ KeyArrays r.p (sp+r.k.gap) t.mem sk prf pk ∧
      t.mem.accessible (sp+r.k.gap-16) 208 true := by
  have low := e.lo
  have hi := e.hi
  have n := c.shape.size
  have l := c.shape.slots
  have g := c.shape.gap
  have len : r.p.n = r.k.n := c.row.good.hn
  refine Process.chain (c.run e data pc op size s4) ?_
  rintro t pt ⟨t4,t3,t14,t15,et,par,b⟩
  refine Process.chain (c.store t sp pt t4 t3 t14 t15 (by omega) hi (et.wr (by omega) (by omega)) et.input) ?_
  rintro u pu ⟨u4,mu⟩
  obtain ⟨keys,fu⟩ := arrays c.shape c.row par b mu
  have ht : src+96 ≤ sp := by unfold bssEnd inputBase inputSize at low;unfold src;omega
  have a := par.pass c.shape fu (by simp;omega) (by simp;omega)
  refine (c.ret u sp pu u4 hi (by rw [fu.accessible];exact et.wr (by omega) (by omega))
    a.b a.c a.ra a.ret).mono ?_
  rintro v ⟨v4,v7,v6,v14,mv⟩
  rw [mv]
  have hr := c.shape.live
  refine ⟨v4,v7,v6,v14,by rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)],?_,?_⟩
  · unfold KeyArrays at keys ⊢
    rw [out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega)]
    exact keys
  · rw [accessible_writeLE,fu.accessible]
    exact et.wr (by omega) (by omega)

end K
end HarnessX86.Process
