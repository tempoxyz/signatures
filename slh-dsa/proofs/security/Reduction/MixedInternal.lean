import Reduction.Mixed

/-!
# Exposing internal signing on the same key breaks the external interface

`Reduction/Mixed.lean` bounds forgeries against one key that signs pure and pre-hash requests.  A
library that also exposes FIPS 205's internal signing function (Alg. 19, `slh_sign_internal`) on
the same key offers a third request kind: sign an arbitrary `M'`.  This file shows that no bound
of that form can hold for such an interface:

* `WithInternal D` — the requests of `Mixed.Request D` plus `.internal x` (sign `x` as `M'`);
* `internalAttack m` — one internal signing query on `x = 0x00 ‖ 0x00 ‖ m` (the pure `M'` of `m`
  with the empty context), then output the answer as a pure-mode signature of `(m, [])`;
* `internalAttack_advantage` — its SUF-CMA advantage **equals** the probability that an honest
  internal signature of `x` verifies, i.e. the scheme's correctness on `x`.  The forged request
  `(m, [])` was never sent to the signing oracle, so the forgery is fresh in both the EUF and SUF
  sense.

So a library must not expose `slh_sign_internal` on keys used through the external interface (the
compat crate's `SigningKey::slh_sign_internal`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace Mixed

/-- The requests of the mixed interface plus internal signing of an arbitrary `M'`. -/
inductive WithInternal (D : Type) where
  | req (r : Request D)
  | internal (x : List Byte)
  deriving DecidableEq

variable {D : Type} (desc : D → External.PrehashDescriptor)

/-- `M'` of a request; an internal request is signed as given. -/
def encodeI : WithInternal D → Except External.Error (List Byte)
  | .req r => encode desc r
  | .internal x => .ok x

section Scheme

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [DecidableEq prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims optRand pkSeedDist) in
/-- One key signing pure, pre-hash and internal requests. -/
noncomputable def withInternalAlg :
    SignatureAlg ProbComp (WithInternal D) (PublicKeyCore prims.core) (SecretKeyCore prims.core)
      (Except External.Error (GeneralScheme.SignatureCore vp prims.core)) :=
  Guarded.scheme (internalAlg vp prims optRand pkSeedDist) (encodeI desc)

/-- The pure `M'` of `(m, [])`. -/
def pureEmpty (m : List Byte) : List Byte := [0, 0] ++ m

theorem encodePure_empty (m : List Byte) :
    External.encodePureMessage [] m = .ok (pureEmpty m) := by
  rw [External.encodePureMessage_eq_ok [] m (by simp)]
  rfl

variable (vp prims optRand pkSeedDist) in
/-- **The attack**: ask the internal signing oracle for a signature of the pure `M'` of `(m, [])`
and present it as a pure-mode signature of `(m, [])`. -/
noncomputable def internalAttack (m : List Byte) :
    SignatureAlg.StrongUnforgeableAdversary (withInternalAlg desc vp prims optRand pkSeedDist) where
  main _ := do
    let s ← (query (spec := unifSpec + (WithInternal D →ₒ
      Except External.Error (GeneralScheme.SignatureCore vp prims.core)))
      (.inr (.internal (pureEmpty m))) : OracleComp _ _)
    return (WithInternal.req (Request.pure m []), s)

open scoped Classical in
/-- **The attack succeeds whenever honest internal signing is correct**: its SUF-CMA advantage
is exactly the probability that an honest internal signature of `0x00 ‖ 0x00 ‖ m` verifies. -/
theorem internalAttack_advantage (m : List Byte) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (internalAttack desc vp prims optRand pkSeedDist m) =
      Pr{let b ← (do
          let (pk, sk) ← (internalAlg vp prims optRand pkSeedDist).keygen
          let σ ← (internalAlg vp prims optRand pkSeedDist).sign pk sk (pureEmpty m)
          (internalAlg vp prims optRand pkSeedDist).verify pk (pureEmpty m) σ :
          ProbComp Bool)}[b = true] := by
  have hexp : SignatureAlg.strongUnforgeableExperiment
      (internalAttack desc vp prims optRand pkSeedDist m) = (do
        let (pk, sk) ← (internalAlg vp prims optRand pkSeedDist).keygen
        let σ ← (internalAlg vp prims optRand pkSeedDist).sign pk sk (pureEmpty m)
        (internalAlg vp prims optRand pkSeedDist).verify pk (pureEmpty m) σ) := by
    have he : emptyContextMessage m = pureEmpty m := by
      have h := encodePure_empty m
      rw [External.encodePureMessage_nil] at h
      exact Except.ok.inj h
    have hand : (fun b : Bool => true && b) = id := funext fun b => Bool.true_and b
    simp [he, hand, SignatureAlg.strongUnforgeableExperiment, internalAttack, withInternalAlg,
      SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle, Guarded.scheme, encodeI,
      encode, SignatureAlg.signingLogContains, QueryImpl.passthrough_add]
  rw [SignatureAlg.strongUnforgeableAdvantage, hexp]
  simp only [ProbCompRuntime.probComp_evalDist, prEvent_eq_evalDist_of_discrete,
    Set.ofPred_eq_eq_singleton]

end Scheme

end Mixed

end Reduction

#print axioms Reduction.Mixed.internalAttack_advantage
