import Batteries.Data.List.Basic
import Parallel.CacheRC11Model

namespace ParallelCached.PowerReadback
open RC11

/-- Relations used below from ppc.cat, ppo.cat and ppc-checks.cat in
    herdtools7 7.58. Data dependencies give an initial ii/cc edge;
    ctrl;isync gives ci, hence ii. -/
structure Events (E : Type) where
  thread : E → Nat
  po : E → E → Prop
  rf : E → E → Prop
  co : E → E → Prop
  sameLoc : E → E → Prop
  read : E → Prop
  write : E → Prop
  strong : E → E → Prop
  data : E → E → Prop
  ctrlIsync : E → E → Prop

variable {E : Type} (p : Events E)
def Fr (r w : E) := r≠w ∧ ∃ s, p.rf s r ∧ p.co s w
def Uni (a b : E) := (p.po a b ∧ p.sameLoc a b) ∨ p.rf a b ∨ Fr p a b ∨ p.co a b

/-- Subrelations of ppo | fence | rfe. -/
inductive HEdge : E → E → Prop where
  | dataRW : p.read a → p.data a b → p.write b → HEdge a b
  | acquireRR : p.read a → p.ctrlIsync a b → p.read b → HEdge a b
  | externalRF : p.rf a b → p.thread a≠p.thread b → HEdge a b

abbrev HStar := Relation.ReflTransGen (HEdge p)

/-- ppc-checks.cat rejects fre;prop;hb*. An actual sync is in prop via
    the empty chapo, propbase* and trailing hb* alternatives. -/
structure Legal : Prop where
  uniproc : ∀ a, ¬Relation.TransGen (Uni p) a a
  observation : ∀ r w dec, Fr p r w → p.thread r≠p.thread w → p.strong w dec → HStar p dec r → False

structure Projection {E : Type} (src : RC11.Events E) extends Events E where
  legal : Legal toEvents
  po_eq : toEvents.po=src.po
  rf_eq : toEvents.rf=src.rf
  co_eq : toEvents.co=src.co
  po_thread : ∀ {a b}, po a b → thread a=thread b

/-- A sequence of successful counter RMWs on distinct consecutive threads.
    Each reservation reads the preceding modification and the conditional
    store's value depends on that reservation. -/
inductive Handoff (p : Events E) : E → E → Prop where
  | same : Handoff p w w
  | next : Handoff p w old → p.rf old reserve → p.thread old≠p.thread reserve →
      p.read reserve → p.data reserve new → p.write new → Handoff p w new

theorem Handoff.path (h : Handoff p w final) : HStar p w final := by
  induction h with
  | same => exact .refl
  | next _ rf ext rd dep wr ih => exact (ih.tail (.externalRF rf ext)).tail (.dataRW rd dep wr)

def Adjacent (new old : E) := ∃ r, p.rf old r ∧ p.thread old≠p.thread r ∧
  p.read r ∧ p.data r new ∧ p.write new

/-- Decode only neighboring modifications. A suffix starting at any
    worker's decrement then supplies the entire cumulative handoff. -/
theorem handoff_of_history (ordered : List.IsChain (Adjacent p) (final::prior))
    (member : w ∈ final::prior) : Handoff p w final := by
  induction prior generalizing final with
  | nil =>
    obtain rfl := List.mem_singleton.mp member
    exact .same
  | cons prev rest ih =>
    rcases List.mem_cons.mp member with rfl|before
    · exact .same
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp ordered
    obtain ⟨r,rf,diff,rd,data,wr⟩ := edge
    exact .next (ih tail before) rf diff rd data wr

def GuardEvents {src : RC11.Events E} (p : Projection src) (g : Guard src.candidate n) :=
  match g with
  | .direct => True
  | .joined dec _ final join _ _ _ _ _ _ =>
    p.thread final≠p.thread join ∧ p.read join ∧ ∀ h, Handoff p.toEvents (dec h) final

/-- Bind the sync before each retiring loop and the control-isync after
    the selected guard load for the actual payload/flag access. -/
def Access {src : RC11.Events E} (p : Projection src) (g : Guard src.candidate n) (w r : E) :=
  p.sameLoc w r ∧ p.read r ∧ match g with
    | .direct => True
    | .joined dec _ _ join _ _ _ _ _ _ =>
      p.ctrlIsync join r ∧ ∀ h, p.po w (dec h) → p.strong w (dec h) ∧ p.thread (dec h)≠p.thread join

theorem Projection.after_guard {src : RC11.Events E} (p : Projection src) {loc : Location src.candidate}
    (rd : Read src.candidate loc) (store : loc.modified t) (g : Guard src.candidate n)
    (binding : GuardEvents p g) (access : Access p g (loc.event t) rd.event)
    (path : g.ordered (loc.event t) rd.event) : t≤rd.source := by
  apply Nat.le_of_not_gt
  intro stale
  have rf : p.rf (loc.event rd.source) rd.event := p.rf_eq ▸ rd.readsFrom
  have co : p.co (loc.event rd.source) (loc.event t) := p.co_eq ▸ loc.order _ _ rd.valid store stale
  have fr : Fr p.toEvents rd.event (loc.event t) := ⟨rd.distinct t store,_,rf,co⟩
  obtain ⟨locEq,read,localEdges⟩ := access
  rcases path with po|helper
  · have before : p.po (loc.event t) rd.event := p.po_eq ▸ po
    exact p.legal.uniproc _ ((Relation.TransGen.single (r:=Uni p.toEvents)
      (.inl ⟨before,locEq⟩)).tail (.inr (.inr (.inl fr))))
  cases g with
  | direct => contradiction
  | joined dec history final join retired member atomic rel loaded acq =>
    obtain ⟨h,older,later⟩ := helper
    have before : p.po (loc.event t) (dec h) := p.po_eq ▸ older
    have after : p.po join rd.event := p.po_eq ▸ later
    have joined : p.rf final join := p.rf_eq ▸ loaded
    obtain ⟨other,jr,chain⟩ := binding
    obtain ⟨ordered,syncs⟩ := localEdges
    obtain ⟨sync,different⟩ := syncs h before
    have externalRead : p.thread rd.event≠p.thread (loc.event t) := fun eq =>
      different ((p.po_thread before).symm.trans (eq.symm.trans (p.po_thread after).symm))
    exact p.legal.observation _ _ _ fr externalRead sync
      ((((chain h).path p.toEvents).tail (.externalRF joined other)).tail (.acquireRR jr ordered read))

end ParallelCached.PowerReadback
