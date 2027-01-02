import Release.Wire
import MlDsaGateB.WitnessFastScheme
import MlDsaGateB.SignCorrect

namespace MlRelease65.TestVector
open Spec.Fips204 MlDsaGateB.WitnessFast
set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

noncomputable def checkFirst (p : Params) : Bool :=
  Option.rec false (fun ks => Prod.rec (fun _ sk =>
    force sk fun key => signOkF p key 327680 3 0) ks) (keyGenF p 0)

theorem computed : checkFirst mlDsa65 = true := by decide +kernel

end MlRelease65.TestVector
