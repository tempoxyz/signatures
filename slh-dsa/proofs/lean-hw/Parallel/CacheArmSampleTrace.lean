import Parallel.CacheArmCellEvents
import Parallel.CacheArmCoherence

namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill

open Aeneas Aeneas.Std ParallelCached

/-- A sparse index of modifying events, keyed by live address and issued
    stamp. A caller load uses the source chosen by the Arm execution. -/
structure SampleTrace {N : Usize} (out : PhysicalReturn N) (xmss fors last : Nat)
    {E A : Type} (g : ArmCoherence.Execution E A) where
  attributes : RC11.Events E
  callerReturn : E
  poTrans : ∀ {a b c}, attributes.po a b → attributes.po b c → attributes.po a c
  entry : Nat → Nat → Option E
  stamp : E → Nat
  order : ∀ addr s t w v, entry addr s = some w → entry addr t = some v → s < t → g.co w v
  flag : Fin (xmss+fors) → E
  byte : Fin (xmss+fors) → Fin N.val → E
  time : E → Nat
  sourceAt : ∀ addr r, (∃ i : Fin (xmss+fors), addr = out.flagAddress xmss i ∧ r = flag i) ∨
    (∃ (i : Fin (xmss+fors)) (k : Fin N.val), addr = out.payloadByte xmss i k.val ∧ r = byte i k) →
    entry addr (stamp (g.source r)) = some (g.source r) ∧ attributes.read r ∧
    ∀ t, entry addr t ≠ some r
  flagIssued : ∀ i, last ≤ time (flag i) ∧ stamp (g.source (flag i)) ≤ time (flag i)
  byteIssued : ∀ i, ∀ k, last ≤ time (byte i k) ∧ stamp (g.source (byte i k)) ≤ time (byte i k)

namespace SampleTrace

/-- All read edges, including the guard and RMW halves, use the Arm
    execution's source function at the projected footprint. -/
def model {E A : Type} {g : ArmCoherence.Execution E A} (s : SampleTrace out xmss fors last g) : RC11.Events E :=
  {s.attributes with co := g.co, rf := fun w r => s.attributes.read r ∧ g.source r = w}

def location (s : SampleTrace out xmss fors last g) (addr : Nat) : RC11.Location s.model.candidate where
  event t := (s.entry addr t).getD s.callerReturn
  modified t := (s.entry addr t).isSome
  order := by
    intro i j hi hj before
    cases a : s.entry addr i with
    | none => simp [a] at hi
    | some w =>
      cases b : s.entry addr j with
      | none => simp [b] at hj
      | some v => simpa [a,b,model,RC11.Events.candidate] using s.order addr i j w v a b before

private def read {E A : Type} {g : ArmCoherence.Execution E A} (s : SampleTrace out xmss fors last g) (addr : Nat) (r : E)
    (hit : s.entry addr (s.stamp (g.source r)) = some (g.source r) ∧ s.attributes.read r ∧
      ∀ t, s.entry addr t ≠ some r) : RC11.Read s.model.candidate (s.location addr) where
  event := r
  source := s.stamp (g.source r)
  valid := by simp [location,hit.1]
  readsFrom := by simpa [location,hit.1,model,RC11.Events.candidate] using hit.2.1
  distinct := by
    intro t mod eq
    cases h : s.entry addr t with
    | none => simp [location,h] at mod
    | some w =>
      have same : r = w := by simpa [location,h] using eq
      exact hit.2.2 t (same ▸ h)

def samples {N : Usize} {out : PhysicalReturn N} {E A : Type} {g : ArmCoherence.Execution E A}
    (s : SampleTrace out xmss fors last g) : ReadSamples out xmss fors last where
  events := E
  model := s.model
  callerReturn := s.callerReturn
  programOrder := s.poTrans
  location := s.location
  flag i hi := s.read _ _ (s.sourceAt _ _ (.inl ⟨⟨i,hi⟩,rfl,rfl⟩))
  byte i hi k := s.read _ _ (s.sourceAt _ _ (.inr ⟨⟨i,hi⟩,k,rfl,rfl⟩))
  flagTime i := if hi : i < xmss+fors then s.time (s.flag ⟨i,hi⟩) else 0
  byteTime i k := if hi : i < xmss+fors then s.time (s.byte ⟨i,hi⟩ k) else 0
  flagIssued i hi := by simpa [hi,read] using s.flagIssued ⟨i,hi⟩
  byteIssued i hi k := by simpa [hi,read] using s.byteIssued ⟨i,hi⟩ k

end SampleTrace
end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
