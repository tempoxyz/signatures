import Init.Data.List.Lemmas
import Lean.Elab.Tactic

namespace ParallelCached.SlotLifetime

inductive Event where
  | init | access | drop | finish | exit
  deriving DecidableEq

inductive Phase where
  | fresh | live | closed
  deriving DecidableEq

def advance (phase : Phase) : Event → Option Phase
  | .init => if phase=.fresh then some .live else none
  | .access => if phase=.live then some .live else none
  | .drop => if phase=.live then some .closed else none
  | .finish | .exit => if phase=.live then none else some phase

structure Edge where
  src : Nat
  op : Event
  dst : Nat

abbrev Certificate := Nat → List Phase

def check (edges : List Edge) (cert : Certificate) (entry : Nat) : Bool :=
  (cert entry).contains .fresh && edges.all fun e => (cert e.src).all fun phase =>
    match advance phase e.op with
    | none => false
    | some after => (cert e.dst).contains after

inductive Walk (edges : List Edge) (entry : Nat) : Nat → List Event → Prop where
  | start : Walk edges entry entry []
  | next (prev : Walk edges entry here history) (edge : e∈edges) (fromPC : e.src=here) :
      Walk edges entry e.dst (e.op::history)

/-- Histories are newest first. An access always follows the installation
    of the current vector and precedes its drop or lifetime end. -/
def replay : List Event → Option Phase
  | [] => some .fresh
  | op::history => (replay history).bind (fun phase => advance phase op)

theorem checked_walk (ok : check edges cert entry=true) (path : Walk edges entry pc history) :
    ∃ phase, replay history=some phase ∧ phase∈cert pc := by
  obtain ⟨initial,allEdges⟩ := Bool.and_eq_true_iff.mp ok
  induction path with
  | start => exact ⟨.fresh,rfl,List.contains_iff_mem.mp initial⟩
  | next _ edge source ih =>
    obtain ⟨phase,prior,inside⟩ := ih
    have valid := List.all_eq_true.mp (List.all_eq_true.mp allEdges _ edge) phase (source ▸ inside)
    simp only [replay,prior,Option.bind_some]
    split at valid
    · contradiction
    · rename_i after found
      exact ⟨after,found,List.contains_iff_mem.mp valid⟩

theorem access_live (ok : check edges cert entry=true) (path : Walk edges entry pc (.access::history)) :
    replay history=some .live := by
  obtain ⟨_,success,_⟩ := checked_walk ok path
  cases prior : replay history with
  | none => simp [replay,prior] at success
  | some phase => cases phase <;> simp_all [replay,advance]

/-- Closing the generation is irreversible along a successful path. -/
theorem closed_suffix (closed : replay history=some .closed) (later : replay (suffix++history)=some phase) :
    phase=.closed := by
  induction suffix generalizing phase with
  | nil => simpa [closed] using later.symm
  | cons op tail ih =>
    simp only [List.cons_append,replay] at later
    cases before : replay (tail++history) with
    | none => simp [before] at later
    | some state =>
      obtain rfl := ih before
      cases op <;> simp_all [advance]

theorem checked_return (ok : check edges cert entry=true) (path : Walk edges entry pc (.exit::history)) :
    replay history≠some .live := by
  intro alive
  obtain ⟨_,ran,_⟩ := checked_walk ok path
  simp [replay,alive,advance] at ran

end ParallelCached.SlotLifetime
