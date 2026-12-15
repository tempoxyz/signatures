import Reduction.MultiUserBytes

/-!
# The tight multi-user bound for the external pure interface

`suf_mu_tight` (`Reduction/MultiUserTight.lean`) bounds strong forgers against `n` users of the
internal scheme (`muAlg (realAlg …) n`, messages `M'`). The interface a user calls is the external
pure one (`externalAlg = Guarded.scheme internalAlg pureEncode`, messages `(message, context)`).
For one key, `Reduction/ExternalSuf.lean` moves SUF-CMA through `Guarded.scheme`. For `n` keys the
two constructions do not commute on the nose (`muAlg (scheme alg enc) n` has signatures
`Option (Except ε S)`, `scheme (muAlg alg n) enc'` has `Except ε (Option S)`), so this file writes
the `n`-user transfer directly:

* `Guarded.reduceMU`: from a strong forger against `muAlg (scheme alg enc) n` to one against
  `muAlg alg n`. A signing query `(i, e)` with `enc e = .ok m` becomes one query `(i, m)`; with
  `enc e = .error x` it is answered locally, with `some (.error x)` if user `i` exists (read off
  the public-key list) and `none` otherwise, exactly as the real oracle answers;
* `Guarded.strongUnforgeableAdvantage_le_mu`: if `enc` is injective on its domain, the `n`-user
  SUF-CMA advantage against `scheme alg enc` is at most that of `reduceMU` against `alg`;
* `Guarded.reduceMU_queryBound`: `reduceMU` makes at most as many signing queries as the forger.

At SLH-DSA:

* `slhdsa_pure_suf_mu_tight`: every strong forger against `n` users of `externalAlg` is bounded by
  `suf_mu_tight` at the internal forger `toInternalMU S`;
* `slhdsa_pure_bytes_suf_mu_tight`, `slhdsa_pure_bytes_suf_mu_tight_128s`: the same for `n` users
  of the byte-level external scheme `pureBytesAlg` (FIPS 205 Alg. 22/24 on byte strings), through
  `Coded.View.mu` applied to `pureBytesView`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace Guarded

open MultiUser

variable {E M PK SK S ε : Type}

/-- `n` key pairs of `scheme alg enc` are `n` key pairs of `alg`. -/
theorem genKeys_scheme (alg : SignatureAlg ProbComp M PK SK S) (enc : E → Except ε M) :
    ∀ n : ℕ, genKeys (scheme alg enc) n = genKeys alg n
  | 0 => rfl
  | k + 1 => by simp only [genKeys, genKeys_scheme alg enc k]; rfl

/-- How the `n`-user reduction answers the forger: sampling queries are forwarded; a signing
query `(i, e)` with `enc e = .ok m` is one query `(i, m)` to the reduction's own oracle, its answer
mapped by `Except.ok`; with `enc e = .error x` it is answered locally, `some (.error x)` if user `i`
exists (`i < pks.length`) and `none` otherwise. -/
def signingImplMU (enc : E → Except ε M) (pks : List PK) :
    QueryImpl (unifSpec + (ℕ × E →ₒ Option (Except ε S)))
      (OracleComp (unifSpec + (ℕ × M →ₒ Option S)))
  | .inl t => (query (spec := unifSpec + (ℕ × M →ₒ Option S)) (.inl t) :
      OracleComp _ (unifSpec.Range t))
  | .inr ie => match enc ie.2 with
    | .error x => pure (if ie.1 < pks.length then some (.error x) else none)
    | .ok m => Option.map Except.ok <$>
        (query (spec := unifSpec + (ℕ × M →ₒ Option S)) (.inr (ie.1, m)) :
          OracleComp _ (Option S))

/-- Translate the forger's output: `((i, m), some σ)` if the output is `((i, e), some (.ok σ))`
with `enc e = .ok m`; otherwise `((i, m0), none)`, which is never accepted (the forger has then
lost too). -/
def readForgeryMU (enc : E → Except ε M) (m0 : M) (out : (ℕ × E) × Option (Except ε S)) :
    (ℕ × M) × Option S :=
  match enc out.1.2, out.2 with
  | .ok m, some (.ok σ) => ((out.1.1, m), some σ)
  | _, _ => ((out.1.1, m0), none)

/-- **The `n`-user reduction through a partial message encoding.** Runs the forger once on the
same public-key list, answering its queries by `signingImplMU`, and translates its output by
`readForgeryMU`. No sampling of its own. -/
def reduceMU (alg : SignatureAlg ProbComp M PK SK S) (enc : E → Except ε M) (m0 : M) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg (scheme alg enc) n)) :
    SignatureAlg.StrongUnforgeableAdversary (muAlg alg n) where
  main pks := readForgeryMU enc m0 <$> simulateQ (signingImplMU enc pks) (adv.main pks)

/-- One log entry of the forger, as an entry of the reduction's log: entries with an encoding
error are dropped (they caused no query); the others are encoded. -/
def decodeEntryMU (enc : E → Except ε M)
    (entry : (_ : ℕ × E) × Option (Except ε S)) : Option ((_ : ℕ × M) × Option S) :=
  match enc entry.1.2, (entry.2 : Option (Except ε S)) with
  | .ok m, none => some ⟨(entry.1.1, m), none⟩
  | .ok m, some (.ok σ) => some ⟨(entry.1.1, m), some σ⟩
  | _, _ => none

/-- The reduction's signing log, computed from the forger's. -/
def decodeLogMU (enc : E → Except ε M) (log : QueryLog (ℕ × E →ₒ Option (Except ε S))) :
    QueryLog (ℕ × M →ₒ Option S) :=
  log.filterMap (decodeEntryMU enc)

theorem muAlg_sign_none (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (pks : List PK)
    (keys : List (PK × SK)) (i : ℕ) (m : M) (h : keys[i]? = none) :
    (muAlg alg n).sign pks keys (i, m) = pure none := by
  simp only [muAlg, h]

theorem muAlg_sign_some (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (pks : List PK)
    (keys : List (PK × SK)) (i : ℕ) (m : M) (pk : PK) (sk : SK) (h : keys[i]? = some (pk, sk)) :
    (muAlg alg n).sign pks keys (i, m) = some <$> alg.sign pk sk m := by
  simp only [muAlg, h]

theorem scheme_sign_error (alg : SignatureAlg ProbComp M PK SK S) (enc : E → Except ε M)
    (pk : PK) (sk : SK) (e : E) (x : ε) (h : enc e = .error x) :
    (scheme alg enc).sign pk sk e = pure (.error x) := by
  simp only [scheme, h]

theorem scheme_sign_ok (alg : SignatureAlg ProbComp M PK SK S) (enc : E → Except ε M)
    (pk : PK) (sk : SK) (e : E) (m : M) (h : enc e = .ok m) :
    (scheme alg enc).sign pk sk e = Except.ok <$> alg.sign pk sk m := by
  simp only [scheme, h]

/-- **Simulation.** Under a public-key list as long as the key list, running the reduction's
simulation against the `n`-user signing oracle of `alg` is running the forger against the `n`-user
signing oracle of `scheme alg enc`, with the log translated. -/
theorem runWithSigningOracle_signingImplMU (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (n : ℕ) (pks : List PK) (keys : List (PK × SK))
    (hlen : pks.length = keys.length) {α : Type}
    (oa : OracleComp (unifSpec + (ℕ × E →ₒ Option (Except ε S))) α) :
    (muAlg alg n).runWithSigningOracle pks keys (simulateQ (signingImplMU enc pks) oa) =
      (fun z => (z.1, decodeLogMU enc z.2)) <$>
        (muAlg (scheme alg enc) n).runWithSigningOracle pks keys oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [SignatureAlg.runWithSigningOracle, decodeLogMU]
  | query_bind t k ih =>
    simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
      QueryImpl.passthrough_add, decodeLogMU] at ih
    cases t with
    | inl t =>
      simp [SignatureAlg.runWithSigningOracle, signingImplMU, SignatureAlg.signingOracle,
        QueryImpl.passthrough_add, ih, decodeLogMU]
    | inr ie =>
      obtain ⟨i, e⟩ := ie
      cases hk : keys[i]? with
      | none =>
        have hi : ¬ i < pks.length := by
          rw [hlen]; exact fun h => by simp [List.getElem?_eq_getElem h] at hk
        cases he : enc e with
        | error x =>
          simp [SignatureAlg.runWithSigningOracle, signingImplMU, SignatureAlg.signingOracle,
            QueryImpl.passthrough_add, ih, decodeLogMU, decodeEntryMU, he, hi,
            muAlg_sign_none _ n pks keys i _ hk]
        | ok m =>
          simp [SignatureAlg.runWithSigningOracle, signingImplMU, SignatureAlg.signingOracle,
            QueryImpl.passthrough_add, ih, decodeLogMU, decodeEntryMU, he,
            muAlg_sign_none _ n pks keys i _ hk]
      | some ks =>
        obtain ⟨pk, sk⟩ := ks
        have hi : i < pks.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
        cases he : enc e with
        | error x =>
          simp [SignatureAlg.runWithSigningOracle, signingImplMU, SignatureAlg.signingOracle,
            QueryImpl.passthrough_add, ih, decodeLogMU, decodeEntryMU, he, hi,
            muAlg_sign_some _ n pks keys i _ _ _ hk, scheme_sign_error _ _ _ _ _ _ he]
        | ok m =>
          simp [SignatureAlg.runWithSigningOracle, signingImplMU, SignatureAlg.signingOracle,
            QueryImpl.passthrough_add, ih, decodeLogMU, decodeEntryMU, he,
            muAlg_sign_some _ n pks keys i _ _ _ hk, scheme_sign_ok _ _ _ _ _ _ he]

/-- Pair freshness transfers: if `enc` is injective on its domain and `((i, e), some (.ok σ))` was
never returned to the forger, then `((i, m), some σ)` (with `enc e = .ok m`) was never returned to
the reduction. -/
theorem pairFresh_of_pairFreshMU (enc : E → Except ε M)
    (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (log : QueryLog (ℕ × E →ₒ Option (Except ε S))) (i : ℕ) (e : E) (m : M) (σ : S)
    (he : enc e = .ok m)
    (hfresh :
      (⟨(i, e), some (Except.ok σ)⟩ : (_ : ℕ × E) × Option (Except ε S)) ∉ log) :
    (⟨(i, m), some σ⟩ : (_ : ℕ × M) × Option S) ∉ decodeLogMU enc log := by
  intro hm
  obtain ⟨⟨⟨i', e'⟩, s⟩, hw, hdec⟩ := List.mem_filterMap.mp hm
  apply hfresh
  cases he' : enc e' with
  | error x => simp [decodeEntryMU, he'] at hdec
  | ok m'' =>
    rcases s with _ | (x | σ')
    · simp [decodeEntryMU, he'] at hdec
    · simp [decodeEntryMU, he'] at hdec
    · simp only [decodeEntryMU, he', Option.some.injEq, Sigma.mk.injEq, Prod.mk.injEq] at hdec
      obtain ⟨⟨rfl, rfl⟩, hσ⟩ := hdec
      have hσ' : σ' = σ := by simpa using hσ
      have := hinj e e' _ he he'
      subst this
      subst hσ'
      exact hw

open scoped Classical in
/-- The strong-unforgeability experiment of the forger and of the reduction, over one run of
the forger: the two experiments, with the reduction's verification and freshness test. -/
theorem strongUnforgeableExperiment_reduceMU (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (m0 : M) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg (scheme alg enc) n)) :
    SignatureAlg.strongUnforgeableExperiment (reduceMU alg enc m0 n adv) = do
      let keys ← genKeys alg n
      let (out, log) ← (muAlg (scheme alg enc) n).runWithSigningOracle (keys.map Prod.fst) keys
        (adv.main (keys.map Prod.fst))
      let verified ← (muAlg alg n).verify (keys.map Prod.fst) (readForgeryMU enc m0 out).1
        (readForgeryMU enc m0 out).2
      return !SignatureAlg.signingLogContains (decodeLogMU enc log)
        (readForgeryMU enc m0 out).1 (readForgeryMU enc m0 out).2 && verified := by
  simp only [SignatureAlg.strongUnforgeableExperiment, reduceMU, runWithSigningOracle_map]
  conv_lhs => rw [show (muAlg alg n).keygen = (genKeys alg n >>= fun keys =>
    pure (keys.map Prod.fst, keys)) from rfl]
  simp only [bind_assoc, pure_bind, bind_map_left]
  refine bind_congr fun keys => ?_
  rw [runWithSigningOracle_signingImplMU alg enc n _ keys (List.length_map _)]
  simp only [bind_map_left, Prod.map_apply, id_eq]
  congr!

open scoped Classical in
/-- The strong-unforgeability experiment of a forger against `n` users of `scheme alg enc`, with
key generation written over `genKeys alg n`. -/
theorem strongUnforgeableExperiment_scheme_mu (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg (scheme alg enc) n)) :
    SignatureAlg.strongUnforgeableExperiment adv = do
      let keys ← genKeys alg n
      let (out, log) ← (muAlg (scheme alg enc) n).runWithSigningOracle (keys.map Prod.fst) keys
        (adv.main (keys.map Prod.fst))
      let verified ← (muAlg (scheme alg enc) n).verify (keys.map Prod.fst) out.1 out.2
      return !SignatureAlg.signingLogContains log out.1 out.2 && verified := by
  simp only [SignatureAlg.strongUnforgeableExperiment]
  conv_lhs => rw [show (muAlg (scheme alg enc) n).keygen = (genKeys (scheme alg enc) n >>=
    fun keys => pure (keys.map Prod.fst, keys)) from rfl, genKeys_scheme]
  simp only [bind_assoc, pure_bind]
  congr!

set_option linter.style.longLine false in
open scoped Classical in
/-- **Advantage transfer for `n`-user strong unforgeability.** If `enc` is injective on its
domain, the `n`-user SUF-CMA advantage of any strong forger against `scheme alg enc` is at most
that of `reduceMU alg enc m0 n adv` against `alg`. -/
theorem strongUnforgeableAdvantage_le_mu (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (m0 : M) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg (scheme alg enc) n)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduceMU alg enc m0 n adv) := by
  have key : Pr{let b ← SignatureAlg.strongUnforgeableExperiment adv}[b = true] ≤
      Pr{let b ← SignatureAlg.strongUnforgeableExperiment (reduceMU alg enc m0 n adv)}[b = true] := by
    rw [strongUnforgeableExperiment_reduceMU, strongUnforgeableExperiment_scheme_mu]
    apply prEvent_bind_mono_of_forall_le
    intro keys
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨⟨⟨i, e⟩, s⟩, log⟩
    rcases s with _ | (x | σ)
    · simp [muAlg]
    · simp only [muAlg, scheme]
      rcases (keys.map Prod.fst)[i]? with _ | pk
      · simp
      · cases enc e <;> simp
    · cases he : enc e with
      | error x =>
        simp only [muAlg, scheme, he]
        rcases (keys.map Prod.fst)[i]? with _ | pk <;> simp
      | ok m =>
        simp only [muAlg, scheme, readForgeryMU, he]
        rcases (keys.map Prod.fst)[i]? with _ | pk
        · simp
        dsimp only
        apply prEvent_bind_mono_of_forall_le
        intro verified
        by_cases hf :
          (⟨(i, e), some (Except.ok σ)⟩ : (_ : ℕ × E) × Option (Except ε S)) ∈ log
        · simp [SignatureAlg.signingLogContains, hf]
        · have ht := pairFresh_of_pairFreshMU enc hinj log i e m σ he hf
          simp [SignatureAlg.signingLogContains, ht, hf]
  simpa only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

/-- **Query budget of `reduceMU`**: at most as many signing queries as the forger (a signing
query with a failing encoding costs none). -/
theorem reduceMU_queryBound (alg : SignatureAlg ProbComp M PK SK S) (enc : E → Except ε M)
    (m0 : M) (n : ℕ) (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg (scheme alg enc) n))
    (qs : ℕ) (pks : List PK)
    (h : IsQueryBoundP (adv.main pks) (fun i => i.isRight = true) qs) :
    IsQueryBoundP ((reduceMU alg enc m0 n adv).main pks) (fun i => i.isRight = true) qs := by
  simp only [reduceMU, isQueryBoundP_map_iff]
  apply h.simulateQ_of_step
  · rintro (t | ie) ht
    · simp at ht
    · simp only [signingImplMU]
      cases enc ie.2 <;> simp
  · rintro (t | ie) ht
    · simp [signingImplMU]
    · simp at ht

end Guarded

namespace MultiUser

/-! ## The external pure scheme, typed -/

section External

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims optRand pkSeedDist) in
/-- A strong forger against `n` users of the external pure scheme: it wins if its output
`((i, (message, context)), some s)` is accepted under user `i`'s key (so `s = .ok σ` and the
context has at most 255 bytes) and user `i` never returned `s` on that `(message, context)`. -/
abbrev ExtMUForger (n : ℕ) : Type :=
  SignatureAlg.StrongUnforgeableAdversary (muAlg (externalAlg vp prims optRand pkSeedDist) n)

/-- **The `n`-user reduction from the external to the internal game**: a signing query
`(i, (M, ctx))` with `|ctx| ≤ 255` becomes one query `(i, 0 ‖ |ctx| ‖ ctx ‖ M)`; with
`|ctx| > 255` it is answered locally with the error (or `none` for a missing user). -/
noncomputable def toInternalMU {n : ℕ} (S : ExtMUForger vp prims optRand pkSeedDist n) :
    MUForger vp prims optRand pkSeedDist n :=
  Guarded.reduceMU (internalAlg vp prims optRand pkSeedDist) pureEncode [] n S

/-- **External `n`-user SUF-CMA advantage ≤ internal `n`-user SUF-CMA advantage.** -/
theorem external_strong_advantage_le_mu {n : ℕ} (S : ExtMUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp (toInternalMU S) :=
  Guarded.strongUnforgeableAdvantage_le_mu _ _ pureEncode_injective _ n S

/-- **Resources of `toInternalMU`**: at most as many signing queries as `S`. -/
theorem toInternalMU_queryBound {n : ℕ} (S : ExtMUForger vp prims optRand pkSeedDist n)
    (qs : ℕ) (h : ∀ pks, IsQueryBoundP (S.main pks) (fun i => i.isRight = true) qs) :
    ∀ pks, IsQueryBoundP ((toInternalMU S).main pks) (fun i => i.isRight = true) qs :=
  fun pks => Guarded.reduceMU_queryBound _ _ _ n S qs pks (h pks)

/-- **The tight multi-user SUF-CMA bound for the external pure interface (typed).** -/
theorem slhdsa_pure_suf_mu_tight (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : ExtMUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (toInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (toInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (toInternalMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (toInternalMU S)) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n (toInternalMU S)) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (toInternalMU S)))))) :=
  (external_strong_advantage_le_mu S).trans (suf_mu_tight hS n _)

end External

/-! ## The external pure scheme on byte strings -/

section PureBytes

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {codec : CoreWireCodec vp.params prims.core}
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims codec optRand pkSeedDist) in
/-- A strong forger against `n` users of the byte-level external pure scheme. -/
abbrev PureBytesMUForger (n : ℕ) : Type :=
  SignatureAlg.StrongUnforgeableAdversary
    (muAlg (pureBytesAlg vp prims codec optRand pkSeedDist) n)

/-- The typed external `n`-user forger built from a byte-level one: one typed signing query per
byte-level signing query, the answer encoded; the output signature parsed. -/
noncomputable def pureBytesToTypedMU {n : ℕ}
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n) :
    ExtMUForger vp prims optRand pkSeedDist n :=
  Coded.reduceS ((pureBytesView vp prims codec optRand pkSeedDist).mu n) none S

/-- The internal `n`-user forger built from a byte-level external one. -/
noncomputable def pureBytesToInternalMU {n : ℕ}
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n) :
    MUForger vp prims optRand pkSeedDist n :=
  toInternalMU (pureBytesToTypedMU S)

/-- **Resources of `pureBytesToInternalMU`**: at most as many signing queries as `S`. -/
theorem pureBytesToInternalMU_queryBound {n : ℕ}
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n)
    (qs : ℕ) (h : ∀ pks, IsQueryBoundP (S.main pks) (fun i => i.isRight = true) qs) :
    ∀ pks, IsQueryBoundP ((pureBytesToInternalMU S).main pks) (fun i => i.isRight = true) qs :=
  toInternalMU_queryBound _ qs fun pks => Coded.reduceS_queryBound _ _ S qs pks (h _)

/-- **The tight multi-user SUF-CMA bound for the external pure interface on byte strings
(FIPS 205 Alg. 22/24).** -/
theorem slhdsa_pure_bytes_suf_mu_tight (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n (pureBytesToInternalMU S)) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage
                (rPreMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage
                (rTcrMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (slhdsa_pure_suf_mu_tight hS n _)

end PureBytes

/-! ## SLH-DSA-SHA2-128s -/

/-- **The tight multi-user bound for the external pure interface of SLH-DSA-SHA2-128s on byte
strings**, with uniform seeds (`seedColl_128s_le` bounds the seed term by `2^-65` for up to
`2^32` users). -/
theorem slhdsa_pure_bytes_suf_mu_tight_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage
          (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          SM_DT_TCR_Advantage
            (bTcrMU (pkSeedDist := $ᵗ Link.prims.PkSeed) n (pureBytesToInternalMU S)) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S)))))) :=
  slhdsa_pure_bytes_suf_mu_tight structural_128s n S

end MultiUser

end Reduction
