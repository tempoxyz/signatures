/- Block moves in keygen. Both store orders occur (e.g., SK versus PK);
the source is a snapshot, not the progressively overwritten memory. -/
import HarnessX86.KConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

theorem sameBlock {m m' : Memory} {a n : Nat} (f : MemFrame m m' [(a,a+n)]) (v : Nat)
    (b : outBytes m' a n = leBytes v n) (hr : m'.regions = m.regions) :
    m' = m.writeLE a n v := by
  refine mem_ext hr (fun x => ?_)
  by_cases h : a ≤ x ∧ x < a+n
  · have e := b.trans (out_store m a n v).symm
    have i : x-a < n := by omega
    have e' := congrArg (fun bs : Bytes => bs[x-a]?) e
    have g (q : Memory) : (outBytes q a n)[x-a]? = some (q.bytes (a+(x-a))) := by
      rw [List.getElem?_eq_getElem (by rw [out_len];exact i),out_get _ _ _ _ i]
    simp only [g,Option.some.injEq] at e'
    rwa [show a+(x-a)=x by omega] at e'
  · rw [bytes_writeLE_outside _ (by omega)]
    exact bytes_of_frame f ⟨by omega,trivial⟩

theorem highFirst (m q : Memory) (d a k : Nat) :
    (m.writeLE (d+16) k (q.readLE (a+16) k)).writeLE d 16 (q.readLE a 16) =
      m.writeLE d (16+k) (q.readLE a (16+k)) := by
  refine sameBlock ?_ _ ?_ rfl
  · exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  · rw [out_read,out_join _ d 16 k,out_join q a 16 k,out_store,out_stable _ _ _ _ _ _ (by omega),
      out_store,out_read,out_read]

theorem lowFirst (m q : Memory) (d a k : Nat) :
    (m.writeLE d 16 (q.readLE a 16)).writeLE (d+16) k (q.readLE (a+16) k) =
      m.writeLE d (16+k) (q.readLE a (16+k)) := by
  refine sameBlock ?_ _ ?_ rfl
  · exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  · rw [out_read,out_join _ d 16 k,out_join q a 16 k,out_store,out_stable _ _ _ _ _ _ (by omega),
      out_store,out_read,out_read]

def apiMem (r : Row) (m : Memory) (sp : Nat) : Memory :=
  let m' := m.writeLE (sp+r.k.gap-8) 8 r.apiRet
  let m' := m'.writeLE (sp+r.k.frame) r.k.n (m.readLE src r.k.n)
  m'.writeLE (sp+r.k.frame-8) 8 r.k.wrapRet

def beginMem (k : K) (s : State) (sp layer : Nat) : Memory :=
  let m := spill s (sp+k.frame-32) [3,14,15]
  let m := m.writeLE (sp+k.seed) k.n (s.mem.readLE (src+2*k.n) k.n)
  let m := m.writeLE sp 4 layer
  m.writeLE (sp-8) 8 k.nodeRet

end K
end HarnessX86.Process
