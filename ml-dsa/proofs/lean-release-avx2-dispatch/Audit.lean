import Avx2Dispatch
import Lean

open Lean Elab Command

#print axioms ml_dsa_gate_a.verify44

run_cmd do
  let env ← getEnv
  let mut targets := #[``ml_dsa_gate_a.verify44, ``Aeneas.Std.Mono.storeu256_u64]
  let mut localCount : Nat := 0
  for (n, c) in env.constants do
    let u := privateToUserName n
    if c.isTheorem && [`Avx2Dispatch, `MlReleaseAvx2, `MlRelease, `ml_dsa_gate_a,
        `ReleaseAdapters, `Spec].any (·.isPrefixOf u) then
      targets := targets.push n
      if (`Avx2Dispatch).isPrefixOf u then localCount := localCount + 1
  for n in #[``Avx2Dispatch.ml_features, ``Avx2Dispatch.forward_selects,
      ``Avx2Dispatch.inverse_row_selects, ``Avx2Dispatch.norm_agrees,
      ``Avx2Dispatch.sub_agrees, ``Avx2Dispatch.unpack_z_agrees,
      ``Avx2Dispatch.decode_t1_agrees, ``Avx2Dispatch.use_hint_agrees,
      ``Avx2Dispatch.p1600_avx2_lanes_agrees, ``Avx2Dispatch.p1600_avx2_lanes_refines, ``Avx2Dispatch.output_word] do
    unless targets.contains n do throwError "missing declaration: {n}"
  for n in targets do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "unexpected dependency of {n}: {dep}"
  logInfo m!"Checked {targets.size} declarations, including {localCount} in Avx2Dispatch"
