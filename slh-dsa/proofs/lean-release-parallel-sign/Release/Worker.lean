import Release.Funs

open Aeneas Aeneas.Std slh_dsa_gate_b

/-- Interpret the sole map callback by calling the extracted worker with
    the exact environment captured at the Rust call site. -/
noncomputable instance SlhParallel.production : slh_dsa_gate_b.Calls where
  worker env j := slh_dsa.parallel_sign.run_job env.1 env.2.1 env.2.2 j
