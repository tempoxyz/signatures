import Release
import Lean

open Lean Elab Command

#print axioms ml_dsa_gate_a.keygen87

#print axioms MlRelease87.keygen87_of_samples
#print axioms MlRelease87.keygen87_refines_fips204
#print axioms MlRelease87.keygen87_iff
#print axioms MlRelease87.samples_iff
#print axioms MlRelease87.zero_example
#print axioms MlRelease87.kat_example

/- Inspect all proof declarations, including private lemmas and generated auxiliaries. -/
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut targets := #[``ml_dsa_gate_a.keygen87]
  for (n, c) in env.constants do
    let user := privateToUserName n
    if c.isTheorem && ((`MlRelease).isPrefixOf user || (`MlRelease87).isPrefixOf user ||
        (`ReleaseAdapters).isPrefixOf user) then
      targets := targets.push n
  for n in targets do
    let deps ← collectAxioms n
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency of {n}: {dep}"
    count := count + 1
  unless count > 1 do throwError "no proof declarations found"
  logInfo m!"Checked {count} declarations"
