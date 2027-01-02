import Release

#print axioms slh_dsa_gate_a.batch_with_context
#print axioms slh_dsa_gate_a.verify
#print axioms SlhRelease.verify_refines_fips205
#print axioms SlhRelease.batch_eq_single
#print axioms SlhRelease.batch_refines_fips205
#print axioms SlhRelease.batch_item_refines_fips205
#print axioms SlhRelease.batch_length_mismatch
#print axioms SlhRelease.f_many_refines
#print axioms SlhRelease.h_many_refines
#print axioms SlhRelease.Lanes.keccak_lanes_refines_fips205
#print axioms SlhRelease.backend_refines

-- Include every theorem declared by a module of this package, also when
-- a helper is added outside the main namespace.
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← Lean.getEnv
  let targets := env.constants.fold (init := #[``slh_dsa_gate_a.batch_with_context,
      ``slh_dsa_gate_a.verify]) fun acc n ci => Id.run do
    if !ci.isTheorem then return acc
    let some idx := env.getModuleIdxFor? n | return acc
    if (`Release).isPrefixOf env.header.moduleNames[idx.toNat]! then return acc.push n
    return acc
  unless targets.contains ``SlhRelease.batch_eq_single &&
      targets.contains ``SlhRelease.batch_refines_fips205 do
    throwError "batch theorem missing from audit"
  for declName in targets do
    for dep in ← Lean.collectAxioms declName do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{declName} depends on {dep}"
  Lean.logInfo m!"Checked {targets.size} declarations including both extracted roots"
