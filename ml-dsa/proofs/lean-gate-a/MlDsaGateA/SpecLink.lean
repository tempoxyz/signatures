import Spec.Fips204
import Spec.Rounding
import MlDsaGateA.Params
import MlDsaGateA.BatchEqSingle
import MlDsaGateA.DispatchAgrees

/-!
# ML-DSA Gate A — Shared `proofs/Spec` Link

Connects `MlDsaGateA` parameter sets, rounding constants,
and dispatched single/batch verification directly to the shared zero-dependency
`Spec.Fips204` and `Spec.Rounding` package.
-/

namespace MlDsaGateA.SpecLink

/-- Exact field-for-field agreement between `MlDsaGateA.ParamSet` and `Spec.Fips204.Params`. -/
structure ParamSetMatchesSpec (p : ParamSet) (sp : Spec.Fips204.Params) : Prop where
  k_eq : p.k = sp.k
  l_eq : p.l = sp.l
  eta_eq : p.eta = sp.eta
  tau_eq : p.tau = sp.tau
  gamma1_eq : p.gamma1 = sp.gamma1
  gamma2_eq : p.gamma2 = sp.gamma2
  omega_eq : p.omega = sp.omega
  lambdaBytes_eq : p.lambdaBytes = sp.lambdaBytes
  beta_eq : p.beta = sp.beta
  zBits_eq : p.zBits = sp.zBits
  zPolyBytes_eq : p.zPolyBytes = sp.zPolyBytes
  pkBytes_eq : p.pkBytes = sp.pkBytes
  sigBytes_eq : p.sigBytes = sp.sigBytes

theorem constants_and_params_match_spec :
    Q = Spec.Rounding.q ∧
    Q = Spec.Ntt.q ∧
    D = Spec.Rounding.d ∧
    N = Spec.Ntt.n ∧
    ParamSetMatchesSpec mlDsa44 Spec.Fips204.mlDsa44 ∧
    ParamSetMatchesSpec mlDsa65 Spec.Fips204.mlDsa65 ∧
    ParamSetMatchesSpec mlDsa87 Spec.Fips204.mlDsa87 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem rounding_useHint_matches_spec (h : Bool) (x : Nat) (hx : x < Q) :
    Spec.Rounding.useHint h x mlDsa44.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa44.gamma2 ∧
    Spec.Rounding.useHint h x mlDsa65.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa65.gamma2 ∧
    Spec.Rounding.useHint h x mlDsa87.gamma2 = Spec.Rounding.useHintNat h x Spec.Fips204.mlDsa87.gamma2 := by
  have hx' : x < Spec.Rounding.q := hx
  exact ⟨Spec.Rounding.useHint_eq_useHintNat h x _ hx',
         Spec.Rounding.useHint_eq_useHintNat h x _ hx',
         Spec.Rounding.useHint_eq_useHintNat h x _ hx'⟩

theorem verify_agrees_spec_fips204
    (sp : Spec.Fips204.Params)
    (suite : DispatchAgrees.BackendSuite Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes)
    (hRef : suite.Refines (Spec.Fips204.verify sp))
    (p1 p2 : DispatchAgrees.CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid) :
    DispatchAgrees.dispatchVerify suite p1 = DispatchAgrees.dispatchVerify suite p2 ∧
    DispatchAgrees.dispatchVerify suite p1 = Spec.Fips204.verify sp ∧
    DispatchAgrees.dispatchNoUD p1 ∧
    DispatchAgrees.dispatchNoUD p2 :=
  DispatchAgrees.verify_agrees suite (Spec.Fips204.verify sp) hRef p1 p2 hp1 hp2

theorem dispatch_batch_agrees_spec_fips204
    {T1 Z H C ZHat CHat ARow St : Type}
    (sp : Spec.Fips204.Params)
    (prims : BatchEqSingle.BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (suite : DispatchAgrees.BackendSuite Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes Spec.Fips204.Bytes)
    (hSingleSpec : ∀ pk msg ctx sig,
      prims.verifyEncodedSingle { pkBytes := pk, msg := msg, sigBytes := sig } ctx =
      Spec.Fips204.verify sp pk msg ctx sig)
    (hRef : suite.Refines (Spec.Fips204.verify sp))
    (p1 p2 : DispatchAgrees.CpuProfile) (hp1 : p1.Valid) (hp2 : p2.Valid)
    (W : Nat) (hW : 0 < W)
    (items : List BatchEqSingle.BatchItem) (ctx : Spec.Fips204.Bytes)
    (i : Nat) (hi : i < items.length) :
    (prims.verifyEncodedBatch W hW items ctx)[i]'(by
      rw [BatchEqSingle.BatchPrimitives.verifyEncodedBatch_length]; exact hi) =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchVerify suite p1 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchVerify suite p2 (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes =
    Spec.Fips204.verify sp (items[i]'hi).pkBytes (items[i]'hi).msg ctx (items[i]'hi).sigBytes ∧
    DispatchAgrees.dispatchNoUD p1 ∧
    DispatchAgrees.dispatchNoUD p2 := by
  have hbatch := BatchEqSingle.BatchPrimitives.batch_eq_single prims W hW items ctx i hi
  have hag := verify_agrees_spec_fips204 sp suite hRef p1 p2 hp1 hp2
  rcases hag with ⟨h12, h1f, hud1, hud2⟩
  refine ⟨?_, ?_, ?_, hud1, hud2⟩
  · rw [hbatch, hSingleSpec]
  · rw [h1f]
  · rw [← h12, h1f]

end MlDsaGateA.SpecLink
