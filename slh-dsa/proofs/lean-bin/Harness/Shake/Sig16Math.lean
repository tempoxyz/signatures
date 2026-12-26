/-
Address-free facts for `slh_sign_internal::<16>`: what the sponge computations of the signer
equal in terms of `Spec`. No registers, addresses or step counts here.
-/
import Harness.Sponge.Ref
import Harness.Shake.Xmss16Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish

namespace Harness.Shake.Sig16

/-- A 16-byte SHAKE256 output is the first two lanes of the permuted, padded state after
absorbing the message (in two parts). -/
theorem shake16_lanes (pre m : List (BitVec 8)) (l0 l1 : BitVec 64) (t : List (BitVec 64))
    (h : Ref.keccakF (Sponge.pad (Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0) pre) m).1
      (Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0) pre) m).2) = l0 :: l1 :: t) :
    Spec.shake256 (pre ++ m) 16 = unpack64 l0 ++ unpack64 l1 := by
  rw [Sponge.shake256_eq, Sponge.absorbL_append]
  unfold Sponge.finishRef
  rw [h]
  simp [Sponge.sqz, Sponge.byteAt, unpack64, Xmss16.byte0, Xmss16.shift_ext]

end Harness.Shake.Sig16
