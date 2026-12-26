/-
`slh_sign_internal::<16>` against FIPS 205 Algorithm 19 for the two SHAKE parameter sets with
`n = 16` (Table 2's `SLH-DSA-SHAKE-128s` and `SLH-DSA-SHAKE-128f`): the signature the binary
assembles (`Sig16.signB`) is `Spec.slhSignInternal`.
-/
import Harness.Shake.Sig16Spec
open Arm64 ProofLib

namespace Harness.Shake.Sign16

/-- Table 2's `SLH-DSA-SHAKE-128s` is a valid parameter set. -/
theorem shake_128s_valid : _root_.Spec.shake_128s.Valid := by
  constructor <;> decide

/-- Table 2's `SLH-DSA-SHAKE-128f` is a valid parameter set. -/
theorem shake_128f_valid : _root_.Spec.shake_128f.Valid := by
  constructor <;> decide

/-- On any valid SHAKE parameter set with `n = 16` and `lg w = 4`, the binary's signature is
FIPS 205's. -/
theorem sign16_eq_spec (p : _root_.Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (hl : p.lgw = 4) (hv : p.Valid) (msg sk addrnd : List (BitVec 8)) :
    _root_.Spec.slhSignInternal p msg sk addrnd = Sig16.signB p msg sk addrnd :=
  Sig16.sign16_eq_spec p hf hn hl hv msg sk addrnd

/-- `SLH-DSA-SHAKE-128s`: the binary's signature is FIPS 205's. -/
theorem sign16_eq_spec_128s (msg sk addrnd : List (BitVec 8)) :
    _root_.Spec.slhSignInternal _root_.Spec.shake_128s msg sk addrnd =
      Sig16.signB _root_.Spec.shake_128s msg sk addrnd :=
  sign16_eq_spec _ (by decide) (by decide) (by decide) shake_128s_valid msg sk addrnd

/-- `SLH-DSA-SHAKE-128f`: the binary's signature is FIPS 205's. -/
theorem sign16_eq_spec_128f (msg sk addrnd : List (BitVec 8)) :
    _root_.Spec.slhSignInternal _root_.Spec.shake_128f msg sk addrnd =
      Sig16.signB _root_.Spec.shake_128f msg sk addrnd :=
  sign16_eq_spec _ (by decide) (by decide) (by decide) shake_128f_valid msg sk addrnd

end Harness.Shake.Sign16
