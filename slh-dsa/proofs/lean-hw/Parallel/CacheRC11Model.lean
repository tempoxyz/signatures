import Parallel.CacheRC11

namespace ParallelCached.RC11

inductive Order where
  | relaxed | acquire | release | acqRel | seqCst
  deriving DecidableEq

/-- Event sets and base relations appearing in herdtools7 7.58's rc11.cat.
    An absent order designates an ordinary access. -/
structure Events (E : Type) where
  po : E → E → Prop
  rf : E → E → Prop
  co : E → E → Prop
  loc : E → E → Prop
  rmw : E → E → Prop
  singleRMW : E → Prop
  write : E → Prop
  read : E → Prop
  fence : E → Prop
  order : E → Option Order

variable {E : Type} (m : Events E)

def Events.release (w : E) := m.order w=some .release ∨ m.order w=some .acqRel ∨ m.order w=some .seqCst
def Events.acquire (r : E) := m.order r=some .acquire ∨ m.order r=some .acqRel ∨ m.order r=some .seqCst

def Events.candidate : Candidate E where
  sb := m.po
  rf := m.rf
  mo := m.co
  rmw a b := (a=b ∧ m.singleRMW a) ∨ m.rmw a b
  atomicWrite w := m.write w ∧ (m.order w).isSome
  release := m.release
  acquireRead r := m.read r ∧ (m.order r).isSome ∧ m.acquire r

/-- rs allows the optional same-location sequenced-before step followed by
    any number of reads-from/RMW pairs. -/
def Events.rs (w last : E) :=
  m.write w ∧ ∃ head, (w=head ∨ (m.po w head ∧ m.loc w head)) ∧
    m.write head ∧ (m.order head).isSome ∧ Chain m.candidate head last

/-- sw includes both optional fence steps. -/
def Events.sw (a b : E) :=
  m.release a ∧ ∃ w last r, (a=w ∨ (m.fence a ∧ m.po a w)) ∧
    m.rs w last ∧ m.rf last r ∧ m.read r ∧ (m.order r).isSome ∧
    (r=b ∨ (m.po r b ∧ m.fence b)) ∧ m.acquire b

abbrev Events.hb := Relation.TransGen fun a b => m.po a b ∨ m.sw a b

/-- irreflexive hb; eco? -/
def Events.coherence1 := ∀ a b, m.hb a b → ¬(b=a ∨ ECO m.candidate b a)

theorem Events.sw_of_sequence (seq : Synchronizes m.candidate w r) : m.sw w r := by
  obtain ⟨⟨write,atomic⟩,release,⟨read,typed,acquire⟩,last,chain,rf⟩ := seq
  exact ⟨release,w,last,r,.inl rfl,⟨write,w,.inl rfl,write,atomic,chain⟩,
    rf,read,typed,.inl rfl,acquire⟩

theorem Events.hb_of_fragment (path : HB m.candidate w r) : m.hb w r := by
  induction path with
  | single edge => exact .single (edge.imp id (m.sw_of_sequence))
  | tail _ edge ih => exact ih.tail (edge.imp id (m.sw_of_sequence))

theorem Events.fragment_coherent (legal : m.coherence1) : Coherent m.candidate := by
  intro w r hb eco
  exact legal w r (m.hb_of_fragment hb) (.inr eco)

end ParallelCached.RC11
