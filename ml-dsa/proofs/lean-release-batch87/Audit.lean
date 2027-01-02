import Release
import Lean

open Lean Elab Command

#print axioms ml_dsa_gate_a.batch87
#print axioms ml_dsa_gate_a.verify87

/- Inspect all proof declarations, including private lemmas and generated auxiliaries. -/
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut targets := #[``ml_dsa_gate_a.batch87, ``ml_dsa_gate_a.verify87]
  for (n, c) in env.constants do
    if c.isTheorem && ((`MlRelease).isPrefixOf (privateToUserName n) ||
        (`ReleaseAdapters).isPrefixOf (privateToUserName n)) then
      targets := targets.push n
  for n in targets do
    let deps ← collectAxioms n
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency of {n}: {dep}"
    unless n == ``ml_dsa_gate_a.batch87 || n == ``ml_dsa_gate_a.verify87 || (privateToUserName n).isInternal do
      elabCommand (← `(#print axioms $(mkIdent n)))
    count := count + 1
  unless count > 2 do throwError "no proof declarations found"
  logInfo m!"Checked {count} declarations"
