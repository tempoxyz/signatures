import Release
import Lean

open Lean Elab Command

#print axioms ml_dsa_gate_a.verify65
#print axioms MlRelease65.verify65_of_samples
#print axioms MlRelease65.verify65_accepts
#print axioms MlRelease65.accept_example
#print axioms MlRelease65.reject_example

/- Check every verifier proof, including private helpers, and the MIR root.
The named references above also ensure the end-to-end results are imported. -/
run_cmd do
  let env ← getEnv
  let mut targets := #[``ml_dsa_gate_a.verify65]
  for (n, c) in env.constants do
    let user := privateToUserName n
    if c.isTheorem && ((`MlRelease).isPrefixOf user || (`MlRelease65).isPrefixOf user ||
        (`ReleaseAdapters).isPrefixOf user) then
      targets := targets.push n
  unless targets.size > 1 do throwError "no proof declarations found"
  for n in targets do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency of {n}: {dep}"
  logInfo m!"Checked {targets.size} declarations"
