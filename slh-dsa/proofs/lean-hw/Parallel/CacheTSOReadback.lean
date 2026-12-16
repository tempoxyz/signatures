import Parallel.CacheArmEpoch

namespace ParallelCached.TSOReadback
open ArmReadback

/-- Ordinary explicit memory events for herdtools7 7.58's x86tso.cat.
    Only the relations needed for readback are projected. -/
structure Events (E : Type) where
  thread : E → Nat
  po : E → E → Prop
  rf : E → E → Prop
  co : E → E → Prop
  sameLoc : E → E → Prop
  write : E → Prop
  read : E → Prop

variable {E : Type} (m : Events E)

/-- WW(po) orders any earlier store before the retiring write. RM(po)
    orders the guard read before later memory operations. This gives the
    two program-order edges of the shared visibility proof. -/
def Events.explicit : ArmReadback.Events E where
  thread := m.thread
  po := m.po
  rf := m.rf
  co := m.co
  sameLoc := m.sameLoc
  mem a := m.read a ∨ m.write a
  write := m.write
  read := m.read
  release := m.write
  acquire := m.read

/-- Used alternatives of ghb and of the uniprocessor check. -/
def GHB (a b : E) :=
  (m.po a b ∧ ((m.write a ∧ m.write b) ∨ (m.read a ∧ (m.read b ∨ m.write b)))) ∨
  (m.rf a b ∧ m.thread a≠m.thread b) ∨ Fr m.explicit a b ∨ m.co a b

def Uni (a b : E) := (m.po a b ∧ m.sameLoc a b) ∨ m.rf a b ∨ Fr m.explicit a b ∨ m.co a b

structure Legal : Prop where
  tso : ∀ a, ¬Relation.TransGen (GHB m) a a
  uniproc : ∀ a, ¬Relation.TransGen (Uni m) a a

theorem edge_ghb (edge : Edge m.explicit a b) : GHB m a b := by
  cases edge with
  | toRelease mem po write =>
    rcases mem with read|store
    · exact .inl ⟨po,.inr ⟨read,.inr write⟩⟩
    · exact .inl ⟨po,.inl ⟨store,write⟩⟩
  | fromAcquire read po mem => exact .inl ⟨po,.inr ⟨read,mem⟩⟩
  | observedRF _ rf other _ => exact .inr (.inl ⟨rf,other⟩)
  | observedCA _ ca _ _ => exact .inr (.inr ca)

theorem visibility (legal : Legal m) : ArmReadback.Legal m.explicit := by
  constructor
  · intro a cycle
    apply legal.tso a
    exact Relation.TransGen.mono (fun _ _ => edge_ghb m) a a cycle
  · intro w r _ po address _ _ fr
    exact legal.uniproc w ((Relation.TransGen.single (r:=Uni m) (.inl ⟨po,address⟩)).tail (.inr (.inr (.inl fr))))

/-- Reuse the epoch and public-signature readback proof with x86 memory
    classification (retire = write, join = read). -/
def projection {src : RC11.Events E} (legal : Legal m) (po : m.po=src.po)
    (rf : m.rf=src.rf) (co : m.co=src.co)
    (thread : ∀ {a b}, m.po a b → m.thread a=m.thread b) : Projection src where
  toEvents := m.explicit
  legal := visibility m legal
  po_eq := po
  rf_eq := rf
  co_eq := co
  po_thread := thread

end ParallelCached.TSOReadback
