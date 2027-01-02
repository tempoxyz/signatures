import MlReleaseAvx2
import Lean

open Lean Elab Command

#print axioms ml_dsa_gate_a.verify44

/- Include the scalar lemmas and private proofs as well as the AVX2 suite. -/
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut targets := #[``ml_dsa_gate_a.verify44]
  for (n, c) in env.constants do
    let u := privateToUserName n
    if c.isTheorem && ((`MlReleaseAvx2).isPrefixOf u || (`MlRelease).isPrefixOf u ||
        (`ml_dsa_gate_a).isPrefixOf u || (`ReleaseAdapters).isPrefixOf u ||
        (`Spec).isPrefixOf u) then
      targets := targets.push n
      if (`MlReleaseAvx2).isPrefixOf u then count := count + 1
  for n in #[``MlReleaseAvx2.swap_middle_refines, ``MlReleaseAvx2.swap_halves_refines,
      ``MlReleaseAvx2.interleave_64_refines, ``MlReleaseAvx2.inverse_scaling_refines,
      ``MlReleaseAvx2.row_scaling_refines, ``MlReleaseAvx2.row_finish_pair_refines, ``MlReleaseAvx2.dispatch_fixed, ``MlReleaseAvx2.ntt_layer_refines,
      ``MlReleaseAvx2.ntt_inverse_layer_refines, ``MlReleaseAvx2.forward_adjacent_refines,
      ``MlReleaseAvx2.inverse_adjacent_refines, ``MlReleaseAvx2.pair_agrees,
      ``MlReleaseAvx2.finish_forward_refines, ``MlReleaseAvx2.row_agrees,
      ``MlReleaseAvx2.Row.dot_minus_montgomery_refines, ``MlReleaseAvx2.keccak_agrees,
      ``MlReleaseAvx2.Keccak.permute_refines, ``MlReleaseAvx2.Keccak.output_boundary] do
    unless targets.contains n do throwError "missing theorem {n}"
  for n in targets do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency of {n}: {dep}"
  logInfo m!"Checked {targets.size} declarations, including {count} in MlReleaseAvx2"
