import Parallel.PoolVisibleLease

namespace ParallelPool.Lease
open Borrow

/-- An interleaving projected onto stores to the single raw job cell.
Stamps respect happens-before, and each store in the log corresponds to
the stamped installation or clear. Other instants can contain no store. -/
structure CellLog (epochs : (e : Nat) → Epoch e) where
  stamp : Event → Nat
  ordered : ∀ {a b}, HB epochs a b → stamp a < stamp b
  store : Nat → Option Write
  stores : ∀ t s, store t = some s ↔ stamp s.event = t

/-- Replay the ordinary cell up to, but excluding, the read instant. -/
def CellLog.load (log : CellLog epochs) : Nat → Option Write
  | 0 => none
  | t+1 => (log.store t).or (log.load t)

private theorem CellLog.lastStore (log : CellLog epochs) (t : Nat) :
    match log.load t with
    | none => ∀ i < t, log.store i = none
    | some s => ∃ i < t, log.store i = some s ∧ ∀ j, i < j → j < t → log.store j = none := by
  induction t with
  | zero => simp [load]
  | succ t ih =>
    cases h : log.store t with
    | some s =>
      simp only [load,h,Option.or]
      exact ⟨t,by omega,h,by intros; omega⟩
    | none =>
      simp only [load,h,Option.or]
      cases old : log.load t with
      | none =>
        rw [old] at ih
        intro i hi
        by_cases eq : i = t
        · exact eq ▸ h
        · exact ih i (by omega)
      | some s =>
        rw [old] at ih
        obtain ⟨i,hi,write,after⟩ := ih
        refine ⟨i,by omega,write,?_⟩
        intro j hj endTime
        by_cases eq : j = t
        · exact eq ▸ h
        · exact after j hj (by omega)

private theorem write_copy_order (co : Coherent epochs) (s : Write) (w : Fin (epochs e).workers) :
    HB epochs s.event (.copyJob e w) ∨ HB epochs (.copyJob e w) s.event := by
  cases s with
  | install i =>
    exact job_cell_race_free epochs co i e .initialize (.copy w) trivial w.isLt (by simp) (Or.inl rfl)
  | clear i =>
    exact job_cell_race_free epochs co i e .clear (.copy w) trivial w.isLt (by simp) (Or.inl rfl)

theorem CellLog.visible (log : CellLog epochs) (co : Coherent epochs) (e : Nat)
    (w : Fin (epochs e).workers) :
    Visible epochs (.copyJob e w) (log.load (log.stamp (.copyJob e w))) := by
  let t := log.stamp (.copyJob e w)
  have last := log.lastStore t
  change Visible epochs (.copyJob e w) (log.load t)
  cases eq : log.load t with
  | none =>
    rw [eq] at last
    intro s before
    have empty := last _ (log.ordered before)
    have present := (log.stores _ s).2 rfl
    simp_all
  | some s =>
    rw [eq] at last
    obtain ⟨i,hi,write,latest⟩ := last
    have origin := (log.stores i s).1 write
    refine ⟨(write_copy_order co s w).resolve_right (fun after => ?_),?_⟩
    · have := log.ordered after
      change t < _ at this
      omega
    · intro middle before after
      have lo := log.ordered before
      have empty := latest _ (origin ▸ lo) (log.ordered after)
      have present := (log.stores _ middle).2 rfl
      simp_all

theorem CellLog.load_copy (log : CellLog epochs) (co : Coherent epochs) (e : Nat)
    (w : Fin (epochs e).workers) : log.load (log.stamp (.copyJob e w)) = some (.install e) :=
  visible_source epochs co e w w.isLt _ (log.visible co e w)

end ParallelPool.Lease
