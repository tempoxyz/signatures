import Reduction.SufChosenRand
import Reduction.External

/-!
# Caller-chosen `opt_rand` at the external pure interface

The compat API `SigningKey::try_sign_with_context(msg, ctx, opt_rand)` is FIPS 205 Alg. 22 with
`addrnd` supplied by the caller.  This file transfers `slhdsa_suf_cma_chosenRand` to it.

**Game** (`extRealExpC`).  Keys as in `internalAlg`.  The forger `B : EForgerC vp prims` asks for
signatures on triples `((M, ctx), addrnd)`; the oracle returns
`External.signPureWithRandomizer M ctx sk addrnd` (the error `contextTooLong` if `|ctx| > 255`,
otherwise `.ok` of the internal signature of `M' = 0 ‖ |ctx| ‖ ctx ‖ M` at `addrnd`) and records
`((M, ctx), result)`, without `addrnd`.  The forger wins with `((M*, ctx*), s*)` if `s* = .ok σ*`,
`External.verifyPure M* σ* ctx* pk` holds, and the pair was never returned (`extSufC`).

**Reduction** (`toInternalC`): forward sampling; answer `((M, ctx), addrnd)` with the error if
`|ctx| > 255` (no query) and otherwise by one query `(M', addrnd)`; translate the output with
`Guarded.readForgery pureEncode`.  Freshness transfers by injectivity of the pure encoding
(`pureEncode_injective`).  `ext_chosen_advantage_le`: `Adv_ext(B) ≤ Adv(toInternalC B)`;
`slhdsa_pure_suf_cma_chosenRand`: the eight-term bound at the adversaries of `toInternalC B`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

/-- An external signing query with caller-chosen randomness: `((M, ctx), addrnd)`. -/
abbrev EQuery (prims : Primitives vp.params) : Type := (List Byte × List Byte) × prims.Y

/-- The return type of the external signing function. -/
abbrev ESig (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  Except External.Error (GeneralScheme.SignatureCore vp prims.core)

/-- The oracle interface of an external chosen-`addrnd` forger. -/
abbrev eSpec (vp : ValidatedParams) (prims : Primitives vp.params) :=
  unifSpec + (EQuery prims →ₒ ESig vp prims)

/-- A strong forger against the external pure interface that picks `addrnd` on every query. -/
structure EForgerC (vp : ValidatedParams) (prims : Primitives vp.params) where
  /-- The forger's program. -/
  main : PublicKeyCore prims.core →
    OracleComp (eSpec vp prims) ((List Byte × List Byte) × ESig vp prims)

/-- The returned `((M, ctx), result)` pairs. -/
abbrev ELog (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  List ((List Byte × List Byte) × ESig vp prims)

/-- The external signing oracle at a secret key, recording the returned pairs. -/
def eOracle (sk : SecretKeyCore prims.core) :
    QueryImpl (EQuery prims →ₒ ESig vp prims) (StateT (ELog vp prims) ProbComp) where
  toFun q := do
    let s := External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2
    modify (· ++ [(q.1, s)])
    return s

/-- External verification of a signature value (an error value is never accepted). -/
def extVerify (pk : PublicKeyCore prims.core) (e : List Byte × List Byte) :
    ESig vp prims → Bool
  | .ok σ => External.verifyPure vp prims e.1 σ e.2 pk
  | .error _ => false

open scoped Classical in
/-- The winning check: the value verifies and the pair was never returned. -/
noncomputable def extSufC (pk : PublicKeyCore prims.core)
    (f : (List Byte × List Byte) × ESig vp prims) (log : ELog vp prims) : Bool :=
  decide (f ∉ log) && extVerify pk f.1 f.2

variable (pkSeedDist) in
/-- **The SUF-CMA experiment of the external pure interface with caller-chosen `opt_rand`.** -/
noncomputable def extRealExpC (B : EForgerC vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  let kp := GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed
  let z ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (ELog vp prims) ProbComp) + eOracle kp.2) (B.main kp.1)).run []
  return extSufC kp.1 z.1 z.2

variable (pkSeedDist) in
/-- Advantage of an external chosen-`addrnd` strong forger. -/
noncomputable def extSufAdvC (B : EForgerC vp prims) : ℝ≥0∞ :=
  prTrue (extRealExpC pkSeedDist B)

/-! ## The reduction -/

/-- How `toInternalC` answers the forger's queries. -/
def signingImplC : QueryImpl (eSpec vp prims) (OracleComp (cSpec vp prims)) where
  toFun
  | .inl t => (query (spec := cSpec vp prims) (.inl t) : OracleComp _ (unifSpec.Range t))
  | .inr q => match pureEncode q.1 with
    | .error x => pure (.error x)
    | .ok m => Except.ok <$>
        (query (spec := cSpec vp prims) (.inr (m, q.2)) :
          OracleComp _ (GeneralScheme.SignatureCore vp prims.core))

/-- **The reduction from the external to the internal chosen-`addrnd` game.** -/
def toInternalC (B : EForgerC vp prims) : CForger vp prims where
  main pk := Guarded.readForgery pureEncode ([], dummySig default) <$>
    simulateQ signingImplC (B.main pk)

/-- The reduction's returned pairs, read off the forger's log. -/
def decodeELog (log : ELog vp prims) : RetLog vp prims :=
  log.filterMap fun entry =>
    match pureEncode entry.1, entry.2 with
    | .ok m, .ok σ => some (m, σ)
    | _, _ => none

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y] in
theorem run_signingImplC (sk : SecretKeyCore prims.core) {α : Type}
    (oa : OracleComp (eSpec vp prims) α) (s : ELog vp prims) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (RetLog vp prims) ProbComp) +
        retOracle (fun q => (pure (GeneralScheme.signInternal vp prims q.1 sk q.2) :
          ProbComp (GeneralScheme.SignatureCore vp prims.core))))
        (simulateQ signingImplC oa) : StateT (RetLog vp prims) ProbComp α).run (decodeELog s) =
      (fun z => (z.1, decodeELog z.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) + eOracle sk) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      simp [signingImplC]
      refine bind_congr fun a => ?_
      exact ih a s
    | inr q =>
      cases he : pureEncode q.1 with
      | error x =>
        have hs : External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2 = .error x := by
          simp only [External.signPureWithRandomizer]
          simp only [pureEncode] at he
          rw [he]; rfl
        have hd : decodeELog (s ++ [(q.1, Except.error x)]) = decodeELog s := by
          simp [decodeELog, he]
        simp [signingImplC, he, eOracle, hs]
        rw [← hd]
        exact ih _ _
      | ok m =>
        have hs : External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2 =
            .ok (GeneralScheme.signInternal vp prims m sk q.2) := by
          simp only [External.signPureWithRandomizer]
          simp only [pureEncode] at he
          rw [he]; rfl
        have hd : decodeELog (s ++ [(q.1, Except.ok (GeneralScheme.signInternal vp prims m sk q.2))]) =
            decodeELog s ++ [(m, GeneralScheme.signInternal vp prims m sk q.2)] := by
          simp [decodeELog, he]
        simp [signingImplC, he, eOracle, hs, retOracle]
        rw [← hd]
        exact ih _ _

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] in
/-- A winning external output gives a winning internal output. -/
theorem sufC_of_extSufC (pk : PublicKeyCore prims.core)
    (f : (List Byte × List Byte) × ESig vp prims) (log : ELog vp prims)
    (h : extSufC pk f log = true) :
    sufC pk (Guarded.readForgery pureEncode ([], dummySig default) f) (decodeELog log) = true := by
  classical
  obtain ⟨e, s⟩ := f
  unfold extSufC at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hfresh, hv⟩ := h
  cases s with
  | error x => simp [extVerify] at hv
  | ok σ =>
    cases he : pureEncode e with
    | error x =>
      simp only [extVerify, External.verifyPure] at hv
      simp only [pureEncode] at he
      rw [he] at hv
      exact absurd hv (by simp)
    | ok m =>
      have hv' : GeneralScheme.verifyInternal vp prims m σ pk = true := by
        simp only [extVerify, External.verifyPure] at hv
        simp only [pureEncode] at he
        rw [he] at hv
        exact hv
      have hr : Guarded.readForgery pureEncode ([], dummySig default) (e, Except.ok σ) = (m, σ) := by
        simp [Guarded.readForgery, he]
      rw [hr]
      unfold sufC
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun hm => hfresh ?_, hv'⟩
      obtain ⟨⟨e', s'⟩, hw, hdec⟩ := List.mem_filterMap.mp hm
      cases he' : pureEncode e' with
      | error x => simp [he'] at hdec
      | ok m'' =>
        cases s' with
        | error x => simp [he'] at hdec
        | ok σ' =>
          simp only [he', Option.some.injEq, Prod.mk.injEq] at hdec
          obtain ⟨rfl, rfl⟩ := hdec
          have := pureEncode_injective e e' _ he he'
          subst this
          exact hw

/-- **The external advantage is at most the internal one** (chosen `addrnd`). -/
theorem ext_chosen_advantage_le (B : EForgerC vp prims) :
    extSufAdvC pkSeedDist B ≤ sufAdvC pkSeedDist (toInternalC B) := by
  unfold extSufAdvC sufAdvC extRealExpC realExpC
  refine prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono _ _ _ fun skSeed _ =>
    prTrue_bind_mono _ _ _ fun skPrf _ => ?_
  have hrun := run_signingImplC
    (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2
    (B.main (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1) []
  have hR : runRet (toInternalC B) (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1
      (fun q => pure (GeneralScheme.signInternal vp prims q.1
        (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2 q.2)) =
      (fun z => (Guarded.readForgery pureEncode ([], dummySig default) z.1, decodeELog z.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) +
          eOracle (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2)
          (B.main (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)).run [] := by
    unfold runRet toInternalC
    simp only [simulateQ_map, StateT.run_map]
    rw [show decodeELog ([] : ELog vp prims) = [] from rfl] at hrun
    rw [hrun]
    simp [Functor.map_map]
  dsimp only
  rw [hR, map_eq_bind_pure_comp, bind_assoc]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  simp only [Function.comp, pure_bind]
  cases ha : extSufC (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1 z.1 z.2
  · simp [prTrue]
  · rw [sufC_of_extSufC _ _ _ ha]

/-- **SUF-CMA of the external pure interface with caller-chosen `opt_rand`**: the eight-term
bound of `slhdsa_suf_cma_chosenRand` at the adversaries built from `toInternalC B`. -/
theorem slhdsa_pure_suf_cma_chosenRand (hS : Structural vp prims) (B : EForgerC vp prims) :
    extSufAdvC pkSeedDist B ≤
      bound pkSeedDist (bPrfC pkSeedDist (toInternalC B)) (bPrfMsgC pkSeedDist (toInternalC B))
        (bItsrC pkSeedDist (toInternalC B)) (bOpenPreC pkSeedDist (toInternalC B))
        (bTcrC pkSeedDist (toInternalC B))
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC B)))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC B)))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC B))) :=
  (ext_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRand hS _)

end ChosenRand

end Reduction
