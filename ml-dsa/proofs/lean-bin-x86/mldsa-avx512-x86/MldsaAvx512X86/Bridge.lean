/-
Machine-checked bridging theorems connecting the x86 ELF-level definitions
in `MldsaAvx512X86` to the parametric Aeneas-extracted AVX-512F NTT
specifications in `MlDsaAvx512` (`ml-dsa/proofs/lean-avx512`).
-/
import MldsaAvx512X86.Spec
import MlDsaAvx512.NttEquiv
import MlDsaAvx512.NttAlgebra
import MlDsaAvx512.VerifyPath

namespace MldsaAvx512X86

/-! ## Constant equivalences -/

private theorem negQ32_eq_neg_Q32 : negQ32 = -(MlDsaAvx512.Q32) := by
  unfold negQ32 MlDsaAvx512.Q32; decide

private theorem posQ32_eq_Q32 : posQ32 = MlDsaAvx512.Q32 := by
  unfold posQ32 MlDsaAvx512.Q32; decide

private theorem half23_val : half23 = (4194304 : BitVec 32) := by
  unfold half23; decide

private theorem Q_sub_one : Q - 1 = 8380416 := by unfold Q; rfl

/-! ## Building-block equivalences -/

theorem shoupMul_eq_shoupMulLane (b z zbar : BitVec 32) :
    shoupMul b z zbar = MlDsaAvx512.shoupMulLane b z zbar := by
  unfold shoupMul MlDsaAvx512.shoupMulLane
  rw [negQ32_eq_neg_Q32]; ring

theorem reduceLane_eq (a : BitVec 32) :
    reduceLane a = MlDsaAvx512.reduceLane a := by
  simp only [reduceLane, MlDsaAvx512.reduceLane, half23_val, negQ32_eq_neg_Q32,
    mul_neg, ← sub_eq_add_neg]
  rfl

theorem canonicalLane_eq (a : BitVec 32) :
    canonicalLane a = MlDsaAvx512.canonicalLane a := by
  unfold canonicalLane canonicalCenteredLane MlDsaAvx512.canonicalLane
  simp only [posQ32_eq_Q32, Q_sub_one]
  by_cases h : a.toInt < 0
  · have hslt : BitVec.slt a 0#32 = true := by
      simp only [BitVec.slt]; exact decide_eq_true (by simpa using h)
    simp [h, hslt]
  · have hslt : BitVec.slt a 0#32 = false := by
      simp only [BitVec.slt]; exact decide_eq_false (by simpa using h)
    simp [h, hslt]

theorem scalarFwdLayer_eq (len : Nat) (z zb f : Nat → BitVec 32) (i : Nat) :
    scalarFwdLayer len z zb f i = MlDsaAvx512.scalarFwdLayer len z zb f i := by
  unfold scalarFwdLayer MlDsaAvx512.scalarFwdLayer
  simp only []
  split
  · congr 1; exact shoupMul_eq_shoupMulLane _ _ _
  · congr 1; exact shoupMul_eq_shoupMulLane _ _ _

theorem scalarInvLayer_eq (len : Nat) (z zb f : Nat → BitVec 32) (i : Nat) :
    scalarInvLayer len z zb f i = MlDsaAvx512.scalarInvLayer len z zb f i := by
  unfold scalarInvLayer MlDsaAvx512.scalarInvLayer
  simp only []
  split
  · rfl
  · exact shoupMul_eq_shoupMulLane _ _ _

/-! ## Twiddle-factor equivalences -/

private theorem mlDsaPowMod_eq (base e : Nat) :
    mlDsaPowMod base e = MlDsaAvx512.mlDsaPowMod base e := by
  induction e with
  | zero => unfold mlDsaPowMod MlDsaAvx512.mlDsaPowMod; rfl
  | succ e ih =>
    unfold mlDsaPowMod MlDsaAvx512.mlDsaPowMod
    rw [ih]; unfold Q MlDsaAvx512.QNat; rfl

private theorem mlDsaBitRev8_eq (i : Nat) :
    mlDsaBitRev8 i = MlDsaAvx512.mlDsaBitRev8 i := by
  unfold mlDsaBitRev8 MlDsaAvx512.mlDsaBitRev8; rfl

private theorem mlDsaCenterModQ_eq (x : Nat) :
    mlDsaCenterModQ x = MlDsaAvx512.mlDsaCenterModQ x := by
  unfold mlDsaCenterModQ MlDsaAvx512.mlDsaCenterModQ Q MlDsaAvx512.QNat MlDsaAvx512.QInt; rfl

private theorem mlDsaShoupBarInt_eq (z : Int) :
    mlDsaShoupBarInt z = MlDsaAvx512.mlDsaShoupBarInt z := by
  unfold mlDsaShoupBarInt MlDsaAvx512.mlDsaShoupBarInt Q MlDsaAvx512.QInt; rfl

private theorem mlDsaZetaStdInt_eq (i : Nat) :
    mlDsaZetaStdInt i = MlDsaAvx512.mlDsaZetaStdInt i := by
  unfold mlDsaZetaStdInt MlDsaAvx512.mlDsaZetaStdInt MlDsaAvx512.mlDsaZeta
  rw [mlDsaCenterModQ_eq, mlDsaPowMod_eq, mlDsaBitRev8_eq]

theorem mlDsaZetaStd_eq (i : Nat) : mlDsaZetaStd i = MlDsaAvx512.mlDsaZetaStd i := by
  unfold mlDsaZetaStd MlDsaAvx512.mlDsaZetaStd; rw [mlDsaZetaStdInt_eq]

theorem mlDsaZetaBar_eq (i : Nat) : mlDsaZetaBar i = MlDsaAvx512.mlDsaZetaBar i := by
  unfold mlDsaZetaBar MlDsaAvx512.mlDsaZetaBar; rw [mlDsaShoupBarInt_eq, mlDsaZetaStdInt_eq]

theorem mlDsaNegZetaStd_eq (i : Nat) : mlDsaNegZetaStd i = MlDsaAvx512.mlDsaNegZetaStd i := by
  unfold mlDsaNegZetaStd MlDsaAvx512.mlDsaNegZetaStd; rw [mlDsaZetaStdInt_eq]

-- Note: mlDsaNegZetaBar DIFFERS between packages:
-- x86:  BitVec.ofInt 32 (shoupBarInt (-(zetaStdInt i)))   — bar of negated zeta
-- avx:  BitVec.ofInt 32 (-(shoupBarInt (zetaStdInt i)))   — negated bar of zeta
-- Both are valid Shoup approximations but produce different intermediate values.
-- The inverse NTT bridge uses x86 twiddle factors to avoid this mismatch.

private theorem mlDsaScalingLastInt_eq : mlDsaScalingLastInt = MlDsaAvx512.mlDsaScalingLastInt := by
  unfold mlDsaScalingLastInt MlDsaAvx512.mlDsaScalingLastInt
  rw [mlDsaPowMod_eq, mlDsaBitRev8_eq, mlDsaCenterModQ_eq]
  unfold Q MlDsaAvx512.QNat mlDsaInv256 MlDsaAvx512.mlDsaInv256 MlDsaAvx512.mlDsaZeta; rfl

private theorem mlDsaScalingScaleInt_eq : mlDsaScalingScaleInt = MlDsaAvx512.mlDsaScalingScaleInt := by
  unfold mlDsaScalingScaleInt MlDsaAvx512.mlDsaScalingScaleInt
  rw [mlDsaCenterModQ_eq]; unfold mlDsaInv256 MlDsaAvx512.mlDsaInv256; rfl

theorem mlDsaScalingLast_eq : mlDsaScalingLast = MlDsaAvx512.mlDsaScalingLast := by
  unfold mlDsaScalingLast MlDsaAvx512.mlDsaScalingLast; rw [mlDsaScalingLastInt_eq]
theorem mlDsaScalingLastBar_eq : mlDsaScalingLastBar = MlDsaAvx512.mlDsaScalingLastBar := by
  unfold mlDsaScalingLastBar MlDsaAvx512.mlDsaScalingLastBar; rw [mlDsaShoupBarInt_eq, mlDsaScalingLastInt_eq]
theorem mlDsaScalingScale_eq : mlDsaScalingScale = MlDsaAvx512.mlDsaScalingScale := by
  unfold mlDsaScalingScale MlDsaAvx512.mlDsaScalingScale; rw [mlDsaScalingScaleInt_eq]
theorem mlDsaScalingScaleBar_eq : mlDsaScalingScaleBar = MlDsaAvx512.mlDsaScalingScaleBar := by
  unfold mlDsaScalingScaleBar MlDsaAvx512.mlDsaScalingScaleBar; rw [mlDsaShoupBarInt_eq, mlDsaScalingScaleInt_eq]

/-! ## Function-level layer rewriting -/

/-- x86 and avx `scalarFwdLayer` are identical (for any twiddle factors). -/
private theorem fwdLayer_rw (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) :
    scalarFwdLayer len z zb f = MlDsaAvx512.scalarFwdLayer len z zb f := by
  funext i; exact scalarFwdLayer_eq len z zb f i

/-- x86 and avx `scalarInvLayer` are identical (for any twiddle factors). -/
private theorem invLayer_rw (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) :
    scalarInvLayer len z zb f = MlDsaAvx512.scalarInvLayer len z zb f := by
  funext i; exact scalarInvLayer_eq len z zb f i

/-- Forward-NTT layer with zeta-to-avx rewrite (the bar values match). -/
private theorem fwdLayer_zeta_rw (len off : Nat) (f : Nat → BitVec 32) :
    scalarFwdLayer len (fun b => mlDsaZetaStd (off + b)) (fun b => mlDsaZetaBar (off + b)) f =
    MlDsaAvx512.scalarFwdLayer len (fun b => MlDsaAvx512.mlDsaZetaStd (off + b))
      (fun b => MlDsaAvx512.mlDsaZetaBar (off + b)) f := by
  rw [← fwdLayer_rw]; congr 1 <;> (ext b; simp only [mlDsaZetaStd_eq, mlDsaZetaBar_eq])

/-! ## Helper: avx layer-128 case split -/

private theorem avx_invLayer128_cases (z zb : BitVec 32) (f : Nat → BitVec 32) (i : Nat)
    (hi : i < 256) :
    MlDsaAvx512.scalarInvLayer 128 (fun _ => z) (fun _ => zb) f i =
    if i < 128 then f i + f (i + 128)
    else MlDsaAvx512.shoupMulLane (f (i - 128) - f i) z zb := by
  unfold MlDsaAvx512.scalarInvLayer
  simp [show i % (2 * 128) = i from by omega]

/-! ## Main bridge theorems -/

set_option maxHeartbeats 1600000 in
/-- The unreduced ELF reference uses exactly the verify-path layers and twiddles. -/
theorem scalarFwdNtt256Unreduced_bridge (f : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256Unreduced f i =
    MlDsaAvx512.scalarFwdNtt256Unreduced MlDsaAvx512.mlDsaZetaStd MlDsaAvx512.mlDsaZetaBar f i := by
  unfold scalarFwdNtt256Unreduced MlDsaAvx512.scalarFwdNtt256Unreduced
  simp only [fwdLayer_zeta_rw]

/-- **Bridge: forward NTT.** The x86 ELF binary's forward NTT equals the
Aeneas-extracted `MlDsaAvx512.scalarFwdNtt256` instantiated with
the ML-DSA zeta constants. -/
theorem scalarFwdNtt256_bridge (f : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256 f i =
    MlDsaAvx512.scalarFwdNtt256 MlDsaAvx512.mlDsaZetaStd MlDsaAvx512.mlDsaZetaBar f i := by
  unfold scalarFwdNtt256 scalarFwdNtt256Unreduced MlDsaAvx512.scalarFwdNtt256
  simp only [fwdLayer_zeta_rw, canonicalLane_eq, reduceLane_eq]

set_option maxHeartbeats 1600000 in
/-- **Bridge: inverse NTT.** The x86 ELF binary's inverse NTT equals the
Aeneas-extracted `MlDsaAvx512.scalarInvNtt256` instantiated with
the x86 binary's own twiddle factors (which differ from the avx package's
`mlDsaNegZetaBar` in Shoup bar approximation sign convention). -/
theorem scalarInvNtt256_bridge (f : Nat → BitVec 32) (i : Nat) (hi : i < 256) :
    scalarInvNtt256 f i =
    MlDsaAvx512.scalarInvNtt256
      mlDsaNegZetaStd mlDsaNegZetaBar
      mlDsaScalingLast mlDsaScalingLastBar
      mlDsaScalingScale mlDsaScalingScaleBar
      f i := by
  unfold scalarInvNtt256
  -- Rewrite all 8 layers from x86 to avx (keeping the same twiddle factors)
  simp only [invLayer_rw]
  -- Unfold avx layer 128 into an explicit case split
  simp only [avx_invLayer128_cases _ _ _ _ hi]
  -- Convert remaining x86 building blocks to avx
  simp only [shoupMul_eq_shoupMulLane, canonicalLane_eq]
  -- Unfold the avx definition (parameterised by x86 twiddle factors)
  unfold MlDsaAvx512.scalarInvNtt256
  -- Case split on i < 128 and simplify both branches
  by_cases h : i < 128
  · simp [h]
  · simp [h]

end MldsaAvx512X86
