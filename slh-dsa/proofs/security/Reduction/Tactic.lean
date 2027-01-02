import Lean

/-!
# `krfl`, `kexact`

`krfl` closes `a = b` by `Eq.refl a`, and `kexact t` closes the goal with `t` elaborated without
the goal as expected type; in both, the definitional equality between the goal and the proof's
type is left to the kernel. The elaborator's check can be far slower or fail: it does not unfold
stuck `match` auxiliaries whose parameters differ, and on goals about adversary structures (the
two-phase machines and the classical adversaries they are built from) it times out in `whnf`. No
axiom; the kernel still checks the equality when the declaration is added.
-/

/-- Close a goal `a = b` by `Eq.refl a`, checked by the kernel only. -/
elab "krfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "krfl: not an equality"
  let pf ← Lean.Meta.mkEqRefl a
  g.assign pf
  Lean.Elab.Tactic.replaceMainGoal []

/-- Close the goal with the term `t`, the type being checked by the kernel only. -/
elab "kexact " t:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let e ← Lean.Elab.Tactic.elabTerm t none
  g.assign e
  Lean.Elab.Tactic.replaceMainGoal []
