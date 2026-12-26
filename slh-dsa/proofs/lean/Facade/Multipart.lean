import Facade.SetNames
import Slhdsa.Proofs.Adapter

open Aeneas Aeneas.Std Result

namespace slh_dsa.multipart

/-- The adapter passes every part in order, including empty parts, to the byte-level core. -/
theorem join_spec (parts : Slice (Slice U8))
    (fits : (parts.val.flatMap (fun (s : Slice U8) => s.val)).length ≤ Usize.max) :
    join parts ⦃ r => r.val = parts.val.flatMap (fun (s : Slice U8) => s.val) ⦄ := by
  unfold join
  exact slhdsa.adapter_join_spec parts fits

#print axioms join_spec
end slh_dsa.multipart
