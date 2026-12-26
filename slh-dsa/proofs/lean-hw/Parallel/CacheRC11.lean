import Mathlib.Logic.Relation

namespace ParallelCached.RC11

/-- The atomic release/acquire fragment of RC11 used by the pool. A
    read-modify-write may use split read/write events or one marked event. -/
structure Candidate (E : Type) where
  sb : E → E → Prop
  rf : E → E → Prop
  mo : E → E → Prop
  rmw : E → E → Prop
  atomicWrite : E → Prop
  release : E → Prop
  acquireRead : E → Prop

variable {E : Type} (g : Candidate E)

def RmwNext (a b : E) := ∃ r, g.rf a r ∧ g.rmw r b
abbrev Chain := Relation.ReflTransGen (RmwNext g)

/-- A release sequence headed by the release write itself. Each subsequent
    RMW reads the preceding write, and the acquire reads the final write. -/
def Synchronizes (w r : E) := g.atomicWrite w ∧ g.release w ∧ g.acquireRead r ∧
  ∃ last, Chain g w last ∧ g.rf last r

abbrev HB := Relation.TransGen (fun a b => g.sb a b ∨ Synchronizes g a b)
def ReadsBefore (r w : E) := r≠w ∧ ∃ s, g.rf s r ∧ g.mo s w
abbrev ECO := Relation.TransGen (fun a b => g.rf a b ∨ g.mo a b ∨ ReadsBefore g a b)

/-- The relevant irreflexivity check from coherence1: a happens-before
    path cannot return to its origin through extended coherence order. -/
def Coherent := ∀ w r, HB g w r → ECO g r w → False

inductive Publication : E → E → Prop where
  | caller (po : g.sb w r) : Publication w r
  | helper (retired : g.sb w dec) (atomic : g.atomicWrite dec) (release : g.release dec)
      (rmws : Chain g dec final) (joined : g.rf final join) (acquire : g.acquireRead join)
      (readAfter : g.sb join r) : Publication w r

/-- A single observed RMW history shared by every post-join read. Writes
    appear newest first. Each neighboring pair is connected by reads-from
    followed by the retiring read-modify-write. -/
inductive Retirement (g : Candidate E) : List E → E → Prop where
  | first (w : E) : Retirement g [w] w
  | next (prior : Retirement g history old) (step : RmwNext g old new) :
    Retirement g (new::history) new

theorem Retirement.to_final {g : Candidate E} (run : Retirement g history final)
    (member : w ∈ history) : Chain g w final := by
  induction run with
  | first => obtain rfl := List.mem_singleton.mp member; exact .refl
  | next prior step ih =>
    rcases List.mem_cons.mp member with rfl|before
    · exact .refl
    · exact (ih before).tail step

/-- Direct dispatch requires only caller program order. In a claimed pool
    all helpers use the very same retirement history and terminal acquire. -/
inductive Guard (g : Candidate E) : Nat → Type where
  | direct : Guard g 0
  | joined (decrement : Fin workers → E) (history : List E) (final join : E)
      (retired : Retirement g history final) (member : ∀ w, decrement w ∈ history)
      (atomic : ∀ w, g.atomicWrite (decrement w)) (release : ∀ w, g.release (decrement w))
      (loaded : g.rf final join) (acquire : g.acquireRead join) : Guard g workers

def Guard.ordered {g : Candidate E} (guard : Guard g workers) (write read : E) : Prop :=
  g.sb write read ∨ match guard with
    | .direct => False
    | .joined dec _ _ join _ _ _ _ _ _ => ∃ helper, g.sb write (dec helper) ∧ g.sb join read

def Guard.beforeReturn {g : Candidate E} (guard : Guard g workers) (caller write : E) : Prop :=
  g.sb write caller ∨ match guard with
    | .direct => False
    | .joined dec _ _ _ _ _ _ _ _ _ => ∃ helper, g.sb write (dec helper)

def Guard.afterReturn {g : Candidate E} (guard : Guard g workers) (caller read : E) : Prop :=
  g.sb caller read ∧ match guard with
    | .direct => True
    | .joined _ _ _ join _ _ _ _ _ _ => g.sb join read

theorem Guard.order_of_return {g : Candidate E} (guard : Guard g workers) (trans : ∀ {a b c}, g.sb a b → g.sb b c → g.sb a c)
    (store : guard.beforeReturn caller w) (load : guard.afterReturn caller r) : guard.ordered w r := by
  rcases store with localWrite|helper
  · exact .inl (trans localWrite load.1)
  cases guard with
  | direct => contradiction
  | joined =>
    obtain ⟨worker,previous⟩ := helper
    exact .inr ⟨worker,previous,load.2⟩

theorem Guard.publication {g : Candidate E} (guard : Guard g workers) (po : guard.ordered w r) :
    Publication g w r := by
  rcases po with caller|helper
  · exact .caller caller
  cases guard with
  | direct => contradiction
  | joined dec history final join retired member atomic rel loaded acquire =>
    obtain ⟨worker,wrote,read⟩ := helper
    exact .helper wrote (atomic worker) (rel worker) (retired.to_final (member worker)) loaded acquire read

theorem Publication.happens_before (path : Publication g w r) : HB g w r := by
  cases path with
  | caller po => exact .single (.inl po)
  | helper retired atomic rel rmws joined acquire readAfter =>
    exact (Relation.TransGen.single (.inl retired)).tail (.inr ⟨atomic,rel,acquire,_,rmws,joined⟩)
      |>.tail (.inl readAfter)

/-- A conflict between different threads is a data race in RC11 only
    when neither access happens before the other and they are not both atomic. -/
def Race (externalConflict bothAtomic : Prop) (w r : E) :=
  externalConflict ∧ ¬HB g w r ∧ ¬HB g r w ∧ ¬bothAtomic

theorem Guard.race_free {g : Candidate E} (guard : Guard g workers)
    (trans : ∀ {a b c}, g.sb a b → g.sb b c → g.sb a c)
    (store : guard.beforeReturn caller w) (load : guard.afterReturn caller r) :
    ¬Race g externalConflict bothAtomic w r := by
  intro race
  exact race.2.1 ((guard.publication (guard.order_of_return trans store load)).happens_before g)

theorem excludes_stale (co : Coherent g) (publish : Publication g w r) (different : r≠w)
    (read : g.rf src r) : ¬ g.mo src w := by
  intro earlier
  exact co _ _ (publish.happens_before g) (.single (.inr (.inr ⟨different,src,read,earlier⟩)))

/-- Zero denotes initialization. A store at tick t has stamp t+1. The
    physical address and the allocation's lifetime scope the modification
    order, so an unrelated location cannot constrain a read. -/
structure Location (g : Candidate E) where
  event : Nat → E
  modified : Nat → Prop
  order : ∀ s t, modified s → modified t → s<t → g.mo (event s) (event t)

structure Read (g : Candidate E) (loc : Location g) where
  event : E
  source : Nat
  valid : loc.modified source
  readsFrom : g.rf (loc.event source) event
  distinct : ∀ t, loc.modified t → event ≠ loc.event t

theorem Read.after_publication {loc : Location g} (r : Read g loc) (co : Coherent g)
    (write : loc.modified t) (path : Publication g (loc.event t) r.event) : t≤r.source := by
  apply Nat.le_of_not_gt
  intro stale
  exact excludes_stale g co path (r.distinct t write) r.readsFrom (loc.order _ _ r.valid write stale)

end ParallelCached.RC11
