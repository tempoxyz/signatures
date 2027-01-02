import Release
import Lean

#print axioms slh_dsa_gate_b.parallel_sign
#print axioms SlhParallel.production
#print axioms slh_dsa_gate_b.slh_dsa.parallel_sign.run_job
#print axioms slh_dsa_gate_b.sign
#print axioms SlhSignRelease.sign_refines_fips205
#print axioms SlhParallel.parallel_sign_refines_signInternal
#print axioms SlhParallel.parallel_sign_refines_fips205
#print axioms SlhParallel.parallel_sign_eq_sign
#print axioms SlhParallel.parallel_signature_bytes

-- Include the whole library, including helper theorems outside the main
-- namespace. Inspect actual dependencies rather than matching log output.
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← Lean.getEnv
  let targets := env.constants.fold (init := #[``slh_dsa_gate_b.parallel_sign,
      ``slh_dsa_gate_b.sign, ``SlhParallel.production, ``slh_dsa_gate_b.slh_dsa.parallel_sign.run_job]) fun acc n ci => Id.run do
    if !ci.isTheorem then return acc
    let some idx := env.getModuleIdxFor? n | return acc
    if (`Release).isPrefixOf env.header.moduleNames[idx.toNat]! then return acc.push n
    return acc
  unless targets.contains ``SlhSignRelease.sign_refines_fips205 &&
      targets.contains ``SlhParallel.parallel_sign_refines_signInternal &&
      targets.contains ``SlhParallel.parallel_sign_refines_fips205 &&
      targets.contains ``SlhParallel.parallel_sign_eq_sign &&
      targets.contains ``SlhParallel.parallel_signature_bytes do
    throwError "signing theorem missing from audit"
  for declName in targets do
    for dep in ← Lean.collectAxioms declName do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{declName} depends on {dep}"
  Lean.logInfo m!"Checked {targets.size} declarations including both extracted roots"
