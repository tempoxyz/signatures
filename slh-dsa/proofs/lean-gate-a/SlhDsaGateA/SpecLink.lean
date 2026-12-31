import Spec.Fips205
import SlhDsaGateA.Params
import SlhDsaGateA.BatchViews
import SlhDsaGateA.BatchEqSingle
import SlhDsaGateA.VerifyAgrees

/-!
# SLH-DSA Gate A — Shared `proofs/Spec` Link

Connects all 12 `SlhDsaGateA` parameter sets, the batch input parameters,
and dispatched single/batch verifiers directly to the shared zero-dependency
`Spec.Fips205` package.
-/

namespace SlhDsaGateA

def ParamId.specParams : ParamId → Spec.Fips205.Params
  | .sha2_128s  => Spec.Fips205.sha2_128s
  | .sha2_128f  => Spec.Fips205.sha2_128f
  | .sha2_192s  => Spec.Fips205.sha2_192s
  | .sha2_192f  => Spec.Fips205.sha2_192f
  | .sha2_256s  => Spec.Fips205.sha2_256s
  | .sha2_256f  => Spec.Fips205.sha2_256f
  | .shake_128s => Spec.Fips205.shake_128s
  | .shake_128f => Spec.Fips205.shake_128f
  | .shake_192s => Spec.Fips205.shake_192s
  | .shake_192f => Spec.Fips205.shake_192f
  | .shake_256s => Spec.Fips205.shake_256s
  | .shake_256f => Spec.Fips205.shake_256f

/-- Exact field-for-field agreement between `SlhDsaGateA.Params` and `Spec.Fips205.Params`. -/
structure ParamsMatchesSpec (p : Params) (sp : Spec.Fips205.Params) : Prop where
  family_eq : p.family.toSpec = sp.family
  n_eq : p.n = sp.n
  h_eq : p.h = sp.h
  d_eq : p.d = sp.d
  hp_eq : p.hp = sp.hp
  a_eq : p.a = sp.a
  k_eq : p.k = sp.k
  lgw_eq : p.lgW = sp.lgw
  m_eq : p.m = sp.m
  w_eq : p.w = sp.w
  len1_eq : p.len1 = sp.len1
  len2_eq : p.len2 = sp.len2
  wotsLen_eq : p.wotsLen = sp.len
  mdBytes_eq : p.mdBytes = sp.mdBytes
  treeBytes_eq : p.treeBytes = sp.treeBytes
  leafBytes_eq : p.leafBytes = sp.leafBytes
  xmssSigBytes_eq : p.xmssSigBytes = sp.xmssSigBytes
  forsSigBytes_eq : p.forsSigBytes = sp.forsSigBytes
  pkBytes_eq : p.pkBytes = sp.pkBytes
  skBytes_eq : p.skBytes = sp.skBytes
  sigBytes_eq : p.sigBytes = sp.sigBytes

theorem params_match_spec_fips205 (id : ParamId) :
    ParamsMatchesSpec id.params id.specParams := by
  cases id <;> exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide⟩

theorem batch_params_eq_spec (id : ParamId) :
    id.params.toSpec = id.specParams := by cases id <;> rfl

theorem verify_agrees_spec_fips205
    (id : ParamId) (impls : BackendSuite id.params) (hsound : impls.Sound)
    (hScalarSpec : ∀ item, verifyWithBackend id impls .scalar item =
      Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes)
    (cpu : CpuProfile) (hcpu : cpu.Valid) (item : RawVerifyItem) :
    execVerifyDispatched id impls cpu item =
      .ok (Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes) := by
  rw [verify_agrees id impls hsound cpu hcpu item, hScalarSpec]

theorem verify_batch_agrees_spec_fips205
    (id : ParamId) (impls : BackendSuite id.params) (hsound : impls.Sound)
    (hScalarSpec : ∀ item, verifyWithBackend id impls .scalar item =
      Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes)
    (cpu : CpuProfile) (hcpu : cpu.Valid) (items : List RawVerifyItem) :
    execVerifyBatchDispatched id impls cpu items =
      .ok (items.map fun it => Spec.Fips205.verify id.specParams it.pkBytes it.msg it.ctx it.sigBytes) := by
  rw [verify_batch_agrees id impls hsound cpu hcpu items]
  congr 1
  apply List.map_congr_left
  intro it _
  exact hScalarSpec it

end SlhDsaGateA
