import Reduction.MessageBinding
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-!
# Exclusive ownership (BUFF, S-CEO) with `H_msg` as a random oracle

Conservative exclusive ownership (Cremers et al., "BUFFing signature schemes beyond
unforgeability", S&P 2021): an adversary that sees an honest public key `pk` and may ask for
signatures must not output a different key `pk' ≠ pk` under which an honest signature verifies.

In the standard model this is not a collision property. The root of `pk'` is an input to
`H_msg`, so a winning `pk'` is a fixed point of `root ↦ Verify(σ, H_msg(R, seed', root, M))`.
Here `H_msg` is a lazily sampled random oracle; `Thash` stays the fixed function of `prims`.

* The signing oracle runs the scheme's own `signInternalM` on `(msg, addrnd)` chosen by the
  adversary (deterministic and hedged signing are both special cases); its one `H_msg` query is
  answered by the random oracle.
* The adversary wins if it outputs `(pk', msg, σ)` with `pk' ≠ pk`, `σ` the honest signature on
  `msg` at `σ`'s own randomizer, and `σ` valid under `pk'`. Every answer of the signing oracle is
  an honest signature in this sense, so this covers the S-CEO condition `(msg, σ) ∈ log`.
* `verifyUnpredictability prims` is the largest probability, over a fixed key, message and
  signature, that a uniformly random digest makes verification accept. It is a property of
  `Thash` alone.

`exclusiveOwnership_bound`: an adversary making at most `q` oracle queries in total (random oracle
and signing) wins with probability at most `(q + 2) · verifyUnpredictability prims`, for every
secret key. The adversary is a deterministic oracle computation; a randomized one is a mixture of
deterministic ones, and the bound holds for each, so it holds for the mixture. The bound is
statistical in the random oracle, which is why it quantifies over every query-bounded adversary.

`signD_eq`, `verD_eq`: the game's signing and verification after the digest are the scheme's
`signInternalWithRandomizer` and `verifyInternal`, for every primitive bundle.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security
open scoped ENNReal

namespace Reduction.Ceo

variable {vp : ValidatedParams} (prims : Primitives vp.params)

/-! ## The random oracle for `H_msg` -/

/-- An `H_msg` input `(R, PK.seed, PK.root, M)`. -/
abbrev HIn := prims.Y × prims.PkSeed × prims.Y × List Byte

/-- The `H_msg` random-oracle specification. -/
abbrev hSpec : OracleSpec (HIn prims) := OracleSpec.ofFn (fun _ : HIn prims => Bytes vp.params.m)

/-- Answer `Thash` by `prims` and `H_msg` by the random oracle. -/
def roImpl : QueryImpl (publicHashSpec prims.core) (OracleComp (hSpec prims)) where
  toFun
  | .thash pk key xs => pure (prims.Thash pk key xs)
  | .hmsg r pk root msg => liftM ((hSpec prims).query (r, pk, root, msg))

/-- Answer both by `prims`, in the random-oracle monad. -/
def pureImpl : QueryImpl (publicHashSpec prims.core) (OracleComp (hSpec prims)) where
  toFun
  | .thash pk key xs => pure (prims.Thash pk key xs)
  | .hmsg r pk root msg => pure (prims.Hmsg r pk root msg)

theorem simulateQ_pureImpl {α : Type} (oa : OracleComp (publicHashSpec prims.core) α) :
    simulateQ (pureImpl prims) oa = pure (simulateQ (PublicHash.impl prims) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    have ht : pureImpl prims t = pure (PublicHash.impl prims t) := by cases t <;> rfl
    rw [ht, pure_bind, ih]
    rfl

@[reducible] def hqRo : HasQuery (publicHashSpec prims.core) (OracleComp (hSpec prims)) :=
  ⟨roImpl prims⟩

@[reducible] def hqPure : HasQuery (publicHashSpec prims.core) (OracleComp (hSpec prims)) :=
  ⟨pureImpl prims⟩

def homRo :
    @HasQuery.QueryHom _ (publicHashSpec prims.core) (OracleComp (publicHashSpec prims.core)) _ _
      (OracleComp (hSpec prims)) _ (hqRo prims) :=
  letI := hqRo prims
  { toMonadHom := simulateQ' (roImpl prims)
    map_query' := fun t => simulateQ_HasQuery_query (roImpl prims) t }

def homPure :
    @HasQuery.QueryHom _ (publicHashSpec prims.core) (OracleComp (publicHashSpec prims.core)) _ _
      (OracleComp (hSpec prims)) _ (hqPure prims) :=
  letI := hqPure prims
  { toMonadHom := simulateQ' (pureImpl prims)
    map_query' := fun t => simulateQ_HasQuery_query (pureImpl prims) t }

/-! ## The `Thash`-only components ignore how `H_msg` is answered -/

theorem forsSign_ro (md : List Byte) (sk : prims.SkSeed) (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (roImpl prims) (forsSignM prims.core md sk pk adrs :
        OracleComp (publicHashSpec prims.core) (ForsSigCore vp.params prims.core)) =
      simulateQ (pureImpl prims) (forsSignM prims.core md sk pk adrs :
        OracleComp (publicHashSpec prims.core) (ForsSigCore vp.params prims.core)) :=
  (@forsSignM_natural _ prims.core _ _ _ _ _ _ _ (hqRo prims) (homRo prims) md sk pk adrs).trans
    (Eq.trans rfl
      (@forsSignM_natural _ prims.core _ _ _ _ _ _ _ (hqPure prims) (homPure prims)
        md sk pk adrs).symm)

theorem forsPk_ro (s : ForsSigCore vp.params prims.core) (md : List Byte) (pk : prims.PkSeed)
    (adrs : Adrs) :
    simulateQ (roImpl prims) (forsPkFromSigM prims.core s md pk adrs :
        OracleComp (publicHashSpec prims.core) prims.Y) =
      simulateQ (pureImpl prims) (forsPkFromSigM prims.core s md pk adrs :
        OracleComp (publicHashSpec prims.core) prims.Y) :=
  (@forsPkFromSigM_natural _ prims.core _ _ _ _ _ _ _ (hqRo prims) (homRo prims)
    s md pk adrs).trans (Eq.trans rfl
      (@forsPkFromSigM_natural _ prims.core _ _ _ _ _ _ _ (hqPure prims) (homPure prims)
        s md pk adrs).symm)

theorem htSign_ro (msg : prims.Y) (sk : prims.SkSeed) (pk : prims.PkSeed)
    (parts : DigestParts vp.params) :
    simulateQ (roImpl prims) (GeneralHypertree.signM vp prims.core msg sk pk parts :
        OracleComp (publicHashSpec prims.core) (HtSigCore vp.params prims.core)) =
      simulateQ (pureImpl prims) (GeneralHypertree.signM vp prims.core msg sk pk parts :
        OracleComp (publicHashSpec prims.core) (HtSigCore vp.params prims.core)) :=
  (@GeneralHypertree.signM_natural vp prims.core _ _ _ _ _ _ _ (hqRo prims) (homRo prims)
    msg sk pk parts).trans (Eq.trans rfl
      (@GeneralHypertree.signM_natural vp prims.core _ _ _ _ _ _ _ (hqPure prims)
        (homPure prims) msg sk pk parts).symm)

/-! ## Signing and verification after the digest -/

/-- Signing once the digest `d` is known (FIPS 205 Algorithm 19 after `H_msg`). -/
def signRest (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed) (R : prims.Y)
    (d : Bytes vp.params.m) :
    OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core) := do
  let parts := splitDigest vp.params d
  let forsSig ← forsSignM prims.core parts.md.toList skSeed pkSeed parts.forsAdrs
  let forsPk ← forsPkFromSigM prims.core forsSig parts.md.toList pkSeed parts.forsAdrs
  let htSig ← GeneralHypertree.signM vp prims.core forsPk skSeed pkSeed parts
  return ⟨R, forsSig, htSig⟩

/-- The signature signing produces from digest `d`. -/
def signD (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed) (R : prims.Y)
    (d : Bytes vp.params.m) : GeneralScheme.SignatureCore vp prims.core :=
  simulateQ (PublicHash.impl prims) (signRest prims skSeed pkSeed R d)

/-- The scheme's signer is `signD` at the digest `H_msg` returns. -/
theorem signD_eq (msg : List Byte) (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed)
    (pkRoot R : prims.Y) :
    GeneralScheme.signInternalWithRandomizer vp prims msg skSeed pkSeed pkRoot R =
      signD prims skSeed pkSeed R (prims.Hmsg R pkSeed pkRoot msg) := by
  unfold GeneralScheme.signInternalWithRandomizer GeneralScheme.signInternalWithRandomizerM
    Scheme.Program.sign
  rw [simulateQ_bind, PublicHash.simulateQ_hmsg]
  rfl

theorem ro_signRest (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed)
    (R : prims.Y) (d : Bytes vp.params.m) :
    simulateQ (roImpl prims) (signRest prims skSeed pkSeed R d) =
      pure (signD prims skSeed pkSeed R d) := by
  rw [signD, ← simulateQ_pureImpl]
  unfold signRest
  simp only [simulateQ_bind, forsSign_ro, forsPk_ro, htSign_ro, simulateQ_pure]

/-- With `H_msg` a random oracle, signing makes one query, at `(R, PK.seed, PK.root, M)`. -/
theorem ro_signWR (msg : List Byte) (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed)
    (pkRoot R : prims.Y) :
    simulateQ (roImpl prims) (GeneralScheme.signInternalWithRandomizerM vp prims.core msg skSeed
        pkSeed pkRoot R : OracleComp (publicHashSpec prims.core) _) =
      liftM ((hSpec prims).query (R, pkSeed, pkRoot, msg)) >>= fun d =>
        pure (signD prims skSeed pkSeed R d) := by
  unfold GeneralScheme.signInternalWithRandomizerM Scheme.Program.sign
  change simulateQ (roImpl prims) (PublicHash.hmsg prims.core R pkSeed pkRoot msg >>=
    signRest prims skSeed pkSeed R) = _
  rw [simulateQ_bind]
  simp only [ro_signRest, PublicHash.hmsg, simulateQ_query]
  rfl

section Dec

variable [DecidableEq prims.Y]

theorem htVerify_ro (msg : prims.Y) (sig : HtSigCore vp.params prims.core) (pk : prims.PkSeed)
    (parts : DigestParts vp.params) (root : prims.Y) :
    simulateQ (roImpl prims) (GeneralHypertree.verifyM vp prims.core msg sig pk parts root :
        OracleComp (publicHashSpec prims.core) Bool) =
      simulateQ (pureImpl prims) (GeneralHypertree.verifyM vp prims.core msg sig pk parts root :
        OracleComp (publicHashSpec prims.core) Bool) :=
  (@GeneralHypertree.verifyM_natural vp prims.core _ _ _ _ _ _ _ (hqRo prims) _ (homRo prims)
    msg sig pk parts root).trans (Eq.trans rfl
      (@GeneralHypertree.verifyM_natural vp prims.core _ _ _ _ _ _ _ (hqPure prims) _
        (homPure prims) msg sig pk parts root).symm)

/-- Verification once the digest `d` is known (FIPS 205 Algorithm 20 after `H_msg`). -/
def verRest (sig : GeneralScheme.SignatureCore vp prims.core) (pk : PublicKeyCore prims.core)
    (d : Bytes vp.params.m) : OracleComp (publicHashSpec prims.core) Bool := do
  let parts := splitDigest vp.params d
  let forsPk ← forsPkFromSigM prims.core sig.fors parts.md.toList pk.pkSeed parts.forsAdrs
  GeneralHypertree.verifyM vp prims.core forsPk sig.hypertree pk.pkSeed parts pk.pkRoot

/-- Whether verification accepts `sig` under `pk` from digest `d`. -/
def verD (sig : GeneralScheme.SignatureCore vp prims.core) (pk : PublicKeyCore prims.core)
    (d : Bytes vp.params.m) : Bool :=
  simulateQ (PublicHash.impl prims) (verRest prims sig pk d)

/-- The scheme's verifier is `verD` at the digest `H_msg` returns. -/
theorem verD_eq (msg : List Byte) (sig : GeneralScheme.SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) :
    GeneralScheme.verifyInternal vp prims msg sig pk =
      verD prims sig pk (prims.Hmsg sig.randomness pk.pkSeed pk.pkRoot msg) := by
  unfold GeneralScheme.verifyInternal GeneralScheme.verifyInternalM Scheme.Program.verify
  rw [simulateQ_bind, PublicHash.simulateQ_hmsg]
  rfl

theorem ro_verRest (sig : GeneralScheme.SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) (d : Bytes vp.params.m) :
    simulateQ (roImpl prims) (verRest prims sig pk d) = pure (verD prims sig pk d) := by
  rw [verD, ← simulateQ_pureImpl]
  unfold verRest
  simp only [simulateQ_bind, forsPk_ro, htVerify_ro]

/-- With `H_msg` a random oracle, verification makes one query, at the signature's randomizer
and the given key. -/
theorem ro_verify (msg : List Byte) (sig : GeneralScheme.SignatureCore vp prims.core)
    (pk : PublicKeyCore prims.core) :
    simulateQ (roImpl prims) (GeneralScheme.verifyInternalM vp prims.core msg sig pk :
        OracleComp (publicHashSpec prims.core) Bool) =
      liftM ((hSpec prims).query (sig.randomness, pk.pkSeed, pk.pkRoot, msg)) >>= fun d =>
        pure (verD prims sig pk d) := by
  unfold GeneralScheme.verifyInternalM Scheme.Program.verify
  change simulateQ (roImpl prims) (PublicHash.hmsg prims.core sig.randomness pk.pkSeed
    pk.pkRoot msg >>= verRest prims sig pk) = _
  rw [simulateQ_bind]
  simp only [ro_verRest, PublicHash.hmsg, simulateQ_query]
  rfl

end Dec

/-! ## The exclusive-ownership game -/

section Game

variable [DecidableEq prims.Y]

/-- The signing oracle: a message and the `addrnd` input, chosen by the adversary. -/
abbrev sSpec : OracleSpec (List Byte × prims.Y) :=
  OracleSpec.ofFn (fun _ : List Byte × prims.Y => GeneralScheme.SignatureCore vp prims.core)

/-- The adversary's oracles: `H_msg` and signing. -/
abbrev advSpec := hSpec prims + sSpec prims

/-- What the adversary outputs: a key, a message and a signature. -/
abbrev AdvOut := PublicKeyCore prims.core × List Byte × GeneralScheme.SignatureCore vp prims.core

/-- The public key of `sk`. -/
def pkOf (sk : SecretKeyCore prims.core) : PublicKeyCore prims.core := ⟨sk.pkSeed, sk.pkRoot⟩

/-- Answer the adversary: `H_msg` queries by the random oracle, signing queries by the scheme's
signer under `sk`, whose `H_msg` query also goes to the random oracle. -/
def advImpl (sk : SecretKeyCore prims.core) : QueryImpl (advSpec prims) (OracleComp (hSpec prims)) where
  toFun
  | .inl x => liftM ((hSpec prims).query x)
  | .inr (msg, a) => simulateQ (roImpl prims)
      (GeneralScheme.signInternalM vp prims.core msg sk a :
        OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))

/-- The experiment: run the adversary, recompute the honest signature on its message at its
signature's randomizer, and verify its signature under its key. -/
def ceoExp (sk : SecretKeyCore prims.core) (A : OracleComp (advSpec prims) (AdvOut prims)) :
    OracleComp (hSpec prims)
      (AdvOut prims × GeneralScheme.SignatureCore vp prims.core × Bool) := do
  let o ← simulateQ (advImpl prims sk) A
  let σh ← simulateQ (roImpl prims) (GeneralScheme.signInternalWithRandomizerM vp prims.core
    o.2.1 sk.skSeed sk.pkSeed sk.pkRoot o.2.2.randomness :
      OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))
  let ok ← simulateQ (roImpl prims) (GeneralScheme.verifyInternalM vp prims.core o.2.1 o.2.2 o.1 :
    OracleComp (publicHashSpec prims.core) Bool)
  pure (o, σh, ok)

/-- The adversary wins: another key, an honest signature, and that signature valid under the
other key. -/
def ceoWin (sk : SecretKeyCore prims.core)
    (r : AdvOut prims × GeneralScheme.SignatureCore vp prims.core × Bool) : Prop :=
  r.1.1 ≠ pkOf prims sk ∧ r.2.1 = r.1.2.2 ∧ r.2.2 = true

/-- The largest probability, over a key, a message and a signature, that verification accepts
from a uniformly random digest. -/
noncomputable def verifyUnpredictability [SampleableType (Bytes vp.params.m)] : ℝ≥0∞ :=
  ⨆ (pk : PublicKeyCore prims.core) (σ : GeneralScheme.SignatureCore vp prims.core),
    Pr{let d ← $ᵗ (Bytes vp.params.m)}[verD prims σ pk d = true]

theorem ceoExp_eq (sk : SecretKeyCore prims.core) (A : OracleComp (advSpec prims) (AdvOut prims)) :
    ceoExp prims sk A = simulateQ (advImpl prims sk) A >>= fun o =>
      liftM ((hSpec prims).query (o.2.2.randomness, sk.pkSeed, sk.pkRoot, o.2.1)) >>= fun d0 =>
        liftM ((hSpec prims).query (o.2.2.randomness, o.1.pkSeed, o.1.pkRoot, o.2.1)) >>= fun d =>
          pure (o, signD prims sk.skSeed sk.pkSeed o.2.2.randomness d0, verD prims o.2.2 o.1 d) := by
  unfold ceoExp
  simp only [ro_signWR, ro_verify, bind_assoc, pure_bind]

omit [DecidableEq prims.Y] in
theorem advImpl_bound (sk : SecretKeyCore prims.core) (t : (advSpec prims).Domain) :
    IsTotalQueryBound (advImpl prims sk t) 1 := by
  rcases t with x | ⟨msg, a⟩
  · show IsTotalQueryBound (liftM ((hSpec prims).query x) : OracleComp (hSpec prims) _) 1
    rw [← bind_pure (liftM ((hSpec prims).query x) : OracleComp (hSpec prims) _),
      isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.one_pos, fun _ => trivial⟩
  · show IsTotalQueryBound (simulateQ (roImpl prims)
      (GeneralScheme.signInternalM vp prims.core msg sk a :
        OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))) 1
    rw [GeneralScheme.signInternalM_eq_signInternalWithRandomizerM, ro_signWR,
      isTotalQueryBound_query_bind_iff]
    exact ⟨Nat.one_pos, fun _ => trivial⟩

theorem ceoExp_bound (sk : SecretKeyCore prims.core)
    (A : OracleComp (advSpec prims) (AdvOut prims)) (q : ℕ) (hA : IsTotalQueryBound A q) :
    IsTotalQueryBound (ceoExp prims sk A) (q + 2) := by
  rw [ceoExp_eq]
  refine isTotalQueryBound_bind (IsTotalQueryBound.simulateQ_of_step hA (advImpl_bound prims sk))
    fun o => ?_
  rw [isTotalQueryBound_query_bind_iff]
  refine ⟨by omega, fun _ => ?_⟩
  rw [isTotalQueryBound_query_bind_iff]
  exact ⟨by omega, fun _ => trivial⟩

/-- The bad cell: a key other than `pk` at which verification accepts the honest signature on
the cell's message at the cell's randomizer. -/
def ceoBad (sk : SecretKeyCore prims.core) (t : HIn prims)
    (g : (x : HIn prims) → Bytes vp.params.m) : Prop :=
  (t.2.1, t.2.2.1) ≠ (sk.pkSeed, sk.pkRoot) ∧
    verD prims (signD prims sk.skSeed sk.pkSeed t.1 (g (t.1, sk.pkSeed, sk.pkRoot, t.2.2.2)))
      ⟨t.2.1, t.2.2.1⟩ (g t) = true

/-- **Exclusive ownership (S-CEO) with `H_msg` a random oracle.** For every secret key and
every adversary making at most `q` queries in total to `H_msg` and to the signing oracle, the
probability of outputting another key under which an honest signature verifies is at most
`(q + 2) · verifyUnpredictability prims`. -/
theorem exclusiveOwnership_bound [DecidableEq prims.PkSeed] [SampleableType (Bytes vp.params.m)]
    (sk : SecretKeyCore prims.core) (A : OracleComp (advSpec prims) (AdvOut prims)) (q : ℕ)
    (hA : IsTotalQueryBound A q) :
    Pr{let r ← (simulateQ randomOracle (ceoExp prims sk A)).run' ∅}[ceoWin prims sk r] ≤
      (q + 2 : ℕ) * verifyUnpredictability prims := by
  refine prEvent_randomOracle_le_of_bad_queries (ceoExp prims sk A) (q + 2)
    (ceoExp_bound prims sk A q hA) (ceoWin prims sk) (ceoBad prims sk) _ ?_ ?_
  · intro t g
    by_cases hpk : (t.2.1, t.2.2.1) = (sk.pkSeed, sk.pkRoot)
    · have : ∀ u, ¬ ceoBad prims sk t (Function.update g t u) := fun u h => h.1 hpk
      simp only [this]
      simp
    · have hne : (t.1, sk.pkSeed, sk.pkRoot, t.2.2.2) ≠ t := by
        intro h
        apply hpk
        rw [← h]
      simp only [ceoBad, Function.update_self, Function.update_of_ne hne]
      refine le_trans (prEvent_mono_of_support _ _ _ fun u _ h => h.2) ?_
      exact le_iSup₂_of_le (f := fun (pk : PublicKeyCore prims.core)
        (σ : GeneralScheme.SignatureCore vp prims.core) =>
          Pr{let d ← $ᵗ (Bytes vp.params.m)}[verD prims σ pk d = true])
        ⟨t.2.1, t.2.2.1⟩ (signD prims sk.skSeed sk.pkSeed t.1 (g (t.1, sk.pkSeed, sk.pkRoot, t.2.2.2)))
        le_rfl
  · intro g hev
    rw [ceoExp_eq] at hev ⊢
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_pure,
      QueryImpl.ofFn_apply] at hev
    obtain ⟨hpk, hσ, hok⟩ := hev
    rw [tableQueryLog_bind]
    set o := evalWithAnswerFn (QueryImpl.ofFn g) (simulateQ (advImpl prims sk) A)
    refine ⟨⟨(o.2.2.randomness, o.1.pkSeed, o.1.pkRoot, o.2.1),
      g (o.2.2.randomness, o.1.pkSeed, o.1.pkRoot, o.2.1)⟩, ?_, ?_⟩
    · refine List.mem_append_right _ ?_
      rw [tableQueryLog_query_bind, tableQueryLog_query_bind, tableQueryLog_pure]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · refine ⟨fun h => hpk ?_, ?_⟩
      · obtain ⟨⟨s, r⟩, m, σ⟩ := o
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp only at hσ hok ⊢
        rw [hσ]
        exact hok

end Game

/-! ## Every signing-oracle answer is an honest signature -/

theorem signD_randomness (skSeed : prims.SkSeed) (pkSeed : prims.PkSeed) (R : prims.Y)
    (d : Bytes vp.params.m) : (signD prims skSeed pkSeed R d).randomness = R := by
  unfold signD signRest
  simp only [simulateQ_bind, simulateQ_pure]
  rfl

/-- Under every answer table, the experiment's honest-signature check accepts every answer of
the signing oracle: the S-CEO condition `(msg, σ) ∈ log` implies `ceoWin`'s second clause. -/
theorem signingAnswer_honest (sk : SecretKeyCore prims.core)
    (g : (x : HIn prims) → Bytes vp.params.m) (msg : List Byte) (a : prims.Y) :
    let σ := evalWithAnswerFn (QueryImpl.ofFn g) (advImpl prims sk (.inr (msg, a)))
    evalWithAnswerFn (QueryImpl.ofFn g) (simulateQ (roImpl prims)
      (GeneralScheme.signInternalWithRandomizerM vp prims.core msg sk.skSeed sk.pkSeed sk.pkRoot
        σ.randomness : OracleComp (publicHashSpec prims.core) _)) = σ := by
  intro σ
  have hσ : σ = signD prims sk.skSeed sk.pkSeed (prims.core.PRFmsg sk.skPrf a msg)
      (g (prims.core.PRFmsg sk.skPrf a msg, sk.pkSeed, sk.pkRoot, msg)) := by
    show evalWithAnswerFn (QueryImpl.ofFn g) (simulateQ (roImpl prims)
      (GeneralScheme.signInternalM vp prims.core msg sk a :
        OracleComp (publicHashSpec prims.core) _)) = _
    rw [GeneralScheme.signInternalM_eq_signInternalWithRandomizerM, ro_signWR]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_pure,
      QueryImpl.ofFn_apply]
  rw [ro_signWR]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, evalWithAnswerFn_pure,
    QueryImpl.ofFn_apply]
  rw [hσ, signD_randomness]


end Reduction.Ceo

#print axioms Reduction.Ceo.exclusiveOwnership_bound
#print axioms Reduction.Ceo.signingAnswer_honest
#print axioms Reduction.Ceo.verD_eq
#print axioms Reduction.Ceo.signD_eq
