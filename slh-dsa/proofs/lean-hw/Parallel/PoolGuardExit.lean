import Std

namespace ParallelPool.GuardExit

/-- Predicates on the MIR edges leaving the outer acquire test, the saved
failure flag test, and the call to thread::panicking. Earlier unsuccessful
polls may have read a different counter word. -/
inductive Test where
  | always | low | failed | clean | unwinding | running
  deriving DecidableEq

abbrev Edge := Nat × Test × Nat

def enabled (word : Nat) (unwind : Bool) : Test → Bool
  | .always => true
  | .low => decide (word < 2)
  | .failed => decide (word = 1)
  | .clean => decide (word ≠ 1)
  | .unwinding => unwind
  | .running => !unwind

inductive Path (graph : List Edge) (word : Nat) (unwind : Bool) : Nat → Prop where
  | start : Path graph word unwind 0
  | step : Path graph word unwind pc → (pc,test,dest) ∈ graph →
      enabled word unwind test = true → Path graph word unwind dest

def check (graph : List Edge) (word : Nat) (unwind : Bool) (states : List Nat) : Bool :=
  states.contains 0 && graph.all fun (src,test,dest) =>
    !states.contains src || !enabled word unwind test || states.contains dest

theorem Path.covered (path : Path graph word unwind pc) (valid : check graph word unwind states = true) :
    pc ∈ states := by
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at valid
  induction path with
  | start => exact valid.1
  | step before edge ok ih =>
    have covered := valid.2 _ edge
    simpa [ih,ok] using covered

/-- Every word at least two has exactly the same control-flow predicates. -/
theorem Path.large (path : Path graph word unwind pc) (high : 2 ≤ word) : Path graph 2 unwind pc := by
  induction path with
  | start => exact .start
  | @step _ test _ _ edge ok ih =>
    apply Path.step ih edge
    cases test <;> simp_all [enabled] <;> omega

structure Exits (graph : List Edge) (ret panicPC : Nat) : Prop where
  high : ∀ unwind, ∃ states, check graph 2 unwind states = true ∧ ret ∉ states ∧ panicPC ∉ states
  clean : ∀ unwind, ∃ states, check graph 0 unwind states = true ∧ panicPC ∉ states
  report : ∃ states, check graph 1 false states = true ∧ ret ∉ states
  suppress : ∃ states, check graph 1 true states = true ∧ panicPC ∉ states

theorem Exits.normal (valid : Exits graph ret panicPC) (path : Path graph word unwind ret) :
    word = 0 ∨ (word = 1 ∧ unwind = true) := by
  by_cases high : 2 ≤ word
  · obtain ⟨_,ok,absent,_⟩ := valid.high unwind
    exact False.elim (absent ((path.large high).covered ok))
  by_cases zero : word = 0
  · exact .inl zero
  have one : word = 1 := by omega
  subst word
  cases unwind with
  | true => exact .inr ⟨rfl,rfl⟩
  | false =>
    obtain ⟨_,ok,absent⟩ := valid.report
    exact False.elim (absent (path.covered ok))

theorem Exits.panic_exit (valid : Exits graph ret panicPC) (path : Path graph word unwind panicPC) :
    word = 1 ∧ unwind = false := by
  by_cases high : 2 ≤ word
  · obtain ⟨_,ok,_,absent⟩ := valid.high unwind
    exact False.elim (absent ((path.large high).covered ok))
  by_cases zero : word = 0
  · subst word
    obtain ⟨_,ok,absent⟩ := valid.clean unwind
    exact False.elim (absent (path.covered ok))
  have one : word = 1 := by omega
  subst word
  cases unwind with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    obtain ⟨_,ok,absent⟩ := valid.suppress
    exact False.elim (absent (path.covered ok))

/-- Evidence from a non-unwinding destructor return, using its observed
counter read and certified branch graph. -/
structure NormalExit (word : Nat) : Prop where
  witness : ∃ graph ret panicPC, Exits graph ret panicPC ∧ Path graph word false ret

theorem NormalExit.zero (exit : NormalExit word) : word = 0 := by
  obtain ⟨_,_,_,valid,path⟩ := exit.witness
  simpa using valid.normal path

end ParallelPool.GuardExit
