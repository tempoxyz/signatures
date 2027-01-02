import Reduction.MultiUserPrf
import Reduction.SufHopPrf

/-!
# The multi-user `PRF` hop

`Reduction.SufHopPrf` replaces the secret values `PRF(PK.seed, SK.seed, ADRS)` of one key by a
uniform table, at the cost of one PRF advantage.  This file does the same for all `n` users of
`MultiUser.muAlg realAlg n` at once, at the cost of one **multi-user** PRF advantage, instead of
`n` single-user ones.

* `listPrf F n` — `n` independently keyed instances of `F` on inputs `(i, d)` with `i : Fin n`;
  its advantage is the multi-user PRF advantage.  The keys are a list drawn in order; inputs are
  indexed by `Fin n`, so every input has a key (an index without one would be answered by a
  fixed value in the real world and randomly in the ideal world);
* `bMU n A` — the distinguisher: it draws every user's `PK.seed` and `SK.prf`, computes every
  user's `PK.root` with user `i`'s secrets taken from the oracle at `(i, (PK.seed, ADRS))`, runs
  the multi-user forger `A` answering user `j`'s signing requests the same way, and outputs the
  multi-user SUF-CMA bit;
* `stepPRF_mu` — `Adv_MU(muAlg realAlg n, A) ≤ Adv_MU(muAlg tableAlg n, A) + Adv^{n-PRF}(bMU n A)`.
-/

open OracleComp OracleSpec ENNReal SLHDSA SLHDSA.Security

namespace Reduction

namespace MultiUser

/-! ## Independent draws -/

section Lists

variable {A B C : Type}

/-- `n` independent draws of `p`, in order. -/
def genList (p : ProbComp A) : ℕ → ProbComp (List A)
  | 0 => pure []
  | k + 1 => do
    let x ← p
    let xs ← genList p k
    pure (x :: xs)

theorem genList_succ (p : ProbComp A) (k : ℕ) :
    genList p (k + 1) = p >>= fun x => genList p k >>= fun xs => pure (x :: xs) := rfl

theorem mem_support_genList (p : ProbComp A) :
    ∀ (k : ℕ) (xs : List A), xs ∈ support (genList p k) →
      xs.length = k ∧ ∀ x ∈ xs, x ∈ support p
  | 0, xs, h => by simp_all [genList]
  | k + 1, xs, h => by
    simp only [genList, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_support_genList p k ys hys
    refine ⟨by simp [h1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact h2 y hy

/-- `genKeys` is `genList` of key generation. -/
theorem genKeys_eq_genList {M PK SK S : Type} (alg : SignatureAlg ProbComp M PK SK S) :
    ∀ n, genKeys alg n = genList alg.keygen n
  | 0 => rfl
  | n + 1 => by simp only [genKeys, genList, genKeys_eq_genList alg n]

theorem genList_map (f : A → B) (p : ProbComp A) :
    ∀ k, genList (f <$> p) k = List.map f <$> genList p k
  | 0 => by simp [genList]
  | k + 1 => by simp [genList, genList_map f p k]

/-- Draws with the same law give lists with the same law. -/
theorem evalDist_genList_congr {α : Type} [MeasurableSpace α] {p q : ProbComp A}
    (h : ∀ [MeasurableSpace A], 𝒟[p] = 𝒟[q]) :
    ∀ (k : ℕ) (g : List A → ProbComp α), 𝒟[genList p k >>= g] = 𝒟[genList q k >>= g]
  | 0, g => rfl
  | k + 1, g => by
    simp only [genList, bind_assoc, pure_bind]
    rw [evalDist_bind_congr_left_of_forall h]
    exact evalDist_bind_congr_of_support _ _ _ fun x _ =>
      evalDist_genList_congr h k (fun xs => g (x :: xs))

/-- **Zipping two independent lists of draws** is drawing pairs. -/
theorem evalDist_genList_zipWith {α : Type} [MeasurableSpace α] (p : ProbComp A)
    (q : ProbComp B) (f : A → B → C) :
    ∀ (k : ℕ) (g : List C → ProbComp α),
      𝒟[genList p k >>= fun as => genList q k >>= fun bs => g (List.zipWith f as bs)] =
        𝒟[genList (do let a ← p; let b ← q; pure (f a b)) k >>= g]
  | 0, g => by simp [genList]
  | k + 1, g => by
    simp only [genList, bind_assoc, pure_bind, List.zipWith_cons_cons]
    refine evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap]
    refine evalDist_bind_congr_of_support _ _ _ fun b _ => ?_
    exact evalDist_genList_zipWith p q f k (fun cs => g (f a b :: cs))

end Lists

/-! ## The multi-user experiment as a function of the key list -/

section Body

variable {M PK SK SK' S : Type}

open scoped Classical in
/-- Everything the multi-user SUF-CMA experiment does after drawing the key list `keys`. -/
noncomputable def bodyOn (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (main : List PK → OracleComp (unifSpec + ((ℕ × M) →ₒ Option S)) ((ℕ × M) × Option S)) :
    ProbComp Bool := do
  let ((im, σ), log) ← (muAlg alg n).runWithSigningOracle (keys.map Prod.fst) keys
    (main (keys.map Prod.fst))
  let verified ← (muAlg alg n).verify (keys.map Prod.fst) im σ
  return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) log im σ && verified

open scoped Classical in
theorem strongUnforgeableExperiment_muAlg (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    SignatureAlg.strongUnforgeableExperiment adv =
      genKeys alg n >>= fun keys => bodyOn alg n keys adv.main := by
  simp only [SignatureAlg.strongUnforgeableExperiment, muAlg, bind_assoc, pure_bind, bodyOn]

/-- **Changing the secret-key representation.**  If `alg'` signs under `φ sk` as `alg` signs under
`sk` (for the key pairs satisfying `P`), and both verify alike, the experiment body is the same. -/
theorem bodyOn_map (alg : SignatureAlg ProbComp M PK SK S) (alg' : SignatureAlg ProbComp M PK SK' S)
    (φ : SK → SK') (P : PK × SK → Prop)
    (hsign : ∀ pk sk, P (pk, sk) → ∀ m, alg'.sign pk (φ sk) m = alg.sign pk sk m)
    (hverify : alg'.verify = alg.verify) (n : ℕ) (keys : List (PK × SK)) (hkeys : ∀ x ∈ keys, P x)
    (main : List PK → OracleComp (unifSpec + ((ℕ × M) →ₒ Option S)) ((ℕ × M) × Option S)) :
    bodyOn alg' n (keys.map (Prod.map id φ)) main = bodyOn alg n keys main := by
  have hpk : (keys.map (Prod.map id φ)).map Prod.fst = keys.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  have hfun : (muAlg alg' n).sign (keys.map Prod.fst) (keys.map (Prod.map id φ)) =
      (muAlg alg n).sign (keys.map Prod.fst) keys := by
    funext im
    simp only [muAlg, List.getElem?_map]
    cases h : keys[im.1]? with
    | none => rfl
    | some x =>
      obtain ⟨pk, sk⟩ := x
      simp only [Option.map_some, Prod.map_apply, id_eq]
      rw [hsign pk sk (hkeys _ (List.mem_of_getElem? h))]
  have hver : (muAlg alg' n).verify = (muAlg alg n).verify := by
    simp only [muAlg, hverify]
  unfold bodyOn
  rw [hpk, hver]
  simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle]
  rw [hfun]

end Body

/-! ## The multi-user PRF -/

/-- `n` independently keyed instances of `F` as one PRF on inputs `(i, d)`, `i : Fin n`. -/
def listPrf {K D R : Type} [Inhabited R] (F : PRFScheme K D R) (n : ℕ) :
    PRFScheme (List K) (Fin n × D) R where
  keygen := genList F.keygen n
  eval ks x := match ks[x.1.val]? with
    | some k => F.eval k x.2
    | none => default

/-! ## A uniform table with one row per user, as a list of rows -/

section Rows

variable {I R : Type} [Fintype I] [SampleableType R] [Tables.UniformSampler I R] [Inhabited R]

/-- The table on `Fin n × I` whose row `i` is `l[i]`. -/
def ofRows {n : ℕ} (l : List (I → R)) : Fin n × I → R :=
  fun x => (l[x.1.val]?.getD default) x.2

/-- A uniform table on `Fin n × I` is `n` independent uniform rows. -/
theorem uniformTable_finProd_bind {α : Type} :
    ∀ (n : ℕ) (f : (Fin n × I → R) → ProbComp α),
      Tables.uniformTable (Fin n × I) R >>= f =
        genList (Tables.uniformTable I R) n >>= fun l => f (ofRows l)
  | 0, f => by
    unfold Tables.uniformTable
    simp only [Tables.UniformSampler.sample, tableRows, genList, pure_bind]
    congr 1
    funext x
    exact x.1.elim0
  | n + 1, f => by
    rw [uniformTable_fin_succ]
    simp only [genList, bind_assoc, pure_bind]
    refine bind_congr fun g₀ => ?_
    rw [uniformTable_finProd_bind n]
    refine bind_congr fun l => ?_
    congr 1
    funext x
    obtain ⟨j, y⟩ := x
    cases j using Fin.cases <;> simp [consRows, ofRows]

end Rows

/-! ## SLH-DSA: schemes over a secret provider -/

section Slh

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims) in
/-- `PK.root` of the key whose secret values are `h (PK.seed, ADRS)`. -/
def rootOf (h : prims.PkSeed × Adrs → prims.Y) (pkSeed : prims.PkSeed) : prims.Y :=
  simulateQ (PublicHash.impl prims)
    (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
      (fun a => pure (h (pkSeed, a))) pkSeed : OracleComp (publicHashSpec prims.core) prims.Y)

variable (vp prims) in
/-- FIPS 205 Algorithm 19 with secret values `h (PK.seed, ADRS)` and the randomizer `R`. -/
def signOf (h : prims.PkSeed × Adrs → prims.Y) (msg : List Byte) (pk : PublicKeyCore prims.core)
    (R : prims.Y) : GeneralScheme.SignatureCore vp prims.core :=
  simulateQ (PublicHash.impl prims)
    (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
      (fun a => pure (h (pk.pkSeed, a))) msg pk.pkSeed pk.pkRoot R :
      OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))

variable (vp prims) in
/-- The secret provider of `SK.seed`. -/
def hPrf (k : prims.SkSeed) (d : prims.PkSeed × Adrs) : prims.Y := prims.PRF d.1 k d.2

variable (vp prims) in
/-- The secret provider of a table. -/
def hTbl (tbl : SecretTable vp prims) (d : prims.PkSeed × Adrs) : prims.Y :=
  secretOf vp prims tbl d.2

variable (vp prims optRand pkSeedDist) in
/-- The scheme whose secret key is a secret provider and `SK.prf`.  Only its signing and
verification algorithms are used (as the common target of `realAlg` and `tableAlg`). -/
noncomputable def funAlg :
    SignatureAlg ProbComp (List Byte) (PublicKeyCore prims.core)
      ((prims.PkSeed × Adrs → prims.Y) × prims.SkPrf) (GeneralScheme.SignatureCore vp prims.core) where
  keygen := do
    let pkSeed ← pkSeedDist
    let k ← $ᵗ prims.SkSeed
    let skPrf ← $ᵗ prims.SkPrf
    pure (⟨pkSeed, rootOf vp prims (hPrf vp prims k) pkSeed⟩, (hPrf vp prims k, skPrf))
  sign pk sk msg := do
    let addrnd ← optRand pk
    pure (signOf vp prims sk.1 msg pk (prims.PRFmsg sk.2 addrnd msg))
  verify pk msg sig := pure (GeneralScheme.verifyInternal vp prims msg sig pk)

variable (vp prims) in
/-- A user of `funAlg`: provider `h`, seed `PK.seed` and `SK.prf`. -/
def userOf (h : prims.PkSeed × Adrs → prims.Y) (sf : prims.PkSeed × prims.SkPrf) :
    PublicKeyCore prims.core × ((prims.PkSeed × Adrs → prims.Y) × prims.SkPrf) :=
  (⟨sf.1, rootOf vp prims h sf.1⟩, (h, sf.2))

/-! ## The distinguisher -/

variable (prims) in
/-- The oracle interface of the multi-user PRF game. -/
abbrev MUSpec (n : ℕ) := PRFScheme.PRFOracleSpec (Fin n × (prims.PkSeed × Adrs)) prims.Y

variable (prims) in
/-- Public-hash queries inside the distinguisher are evaluated by `prims`. -/
@[reducible] def muQ (n : ℕ) : HasQuery (publicHashSpec prims.core) (OracleComp (MUSpec prims n)) :=
  ⟨fun q => pure (PublicHash.impl prims q)⟩

variable (prims) in
/-- Public-hash queries in `ProbComp` are evaluated by `prims`. -/
@[reducible] def muProbQ : HasQuery (publicHashSpec prims.core) ProbComp :=
  ⟨fun q => pure (PublicHash.impl prims q)⟩

attribute [local instance] muQ muProbQ

/-- User `i`'s secret at `d`, from the oracle. -/
def qry (n i : ℕ) (d : prims.PkSeed × Adrs) : OracleComp (MUSpec prims n) prims.Y :=
  if h : i < n then PRFScheme.functionQuery (⟨i, h⟩, d) else pure default

/-- User `i`'s provider when the oracle is the function `H`. -/
def prov {n : ℕ} (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) (i : ℕ)
    (d : prims.PkSeed × Adrs) : prims.Y :=
  if h : i < n then H (⟨i, h⟩, d) else default

/-- The roots of the users `i, i+1, …` with seeds and `SK.prf`s `ps`. -/
def rootsM (n : ℕ) : ℕ → List (prims.PkSeed × prims.SkPrf) →
    OracleComp (MUSpec prims n) (List prims.Y)
  | _, [] => pure []
  | i, sf :: ps => do
    let r ← (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
      (fun a => qry n i (sf.1, a)) sf.1 : OracleComp (MUSpec prims n) prims.Y)
    let rs ← rootsM n (i + 1) ps
    pure (r :: rs)

/-- The public keys. -/
def pksOf (ps : List (prims.PkSeed × prims.SkPrf)) (roots : List prims.Y) :
    List (PublicKeyCore prims.core) :=
  List.zipWith (fun sf r => (⟨sf.1, r⟩ : PublicKeyCore prims.core)) ps roots

variable (optRand) in
/-- The distinguisher's answer to the signing request `(j, m)`. -/
noncomputable def signO (n : ℕ) (ps : List (prims.PkSeed × prims.SkPrf)) (roots : List prims.Y)
    (im : ℕ × List Byte) :
    OracleComp (MUSpec prims n) (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match ps[im.1]?, roots[im.1]? with
  | some sf, some r => some <$> (do
      let addrnd ← (monadLift (optRand ⟨sf.1, r⟩) : OracleComp (MUSpec prims n) prims.Y)
      (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
        (fun a => qry n im.1 (sf.1, a)) im.2 sf.1 r (prims.PRFmsg sf.2 addrnd im.2) :
        OracleComp (MUSpec prims n) (GeneralScheme.SignatureCore vp prims.core)))
  | _, _ => pure none

/-- The multi-user signing-request log. -/
abbrev MULog (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  QueryLog ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))

/-- A multi-user forger against `n` users of SLH-DSA. -/
abbrev MUForger (vp : ValidatedParams) (prims : Primitives vp.params) [SampleableType prims.SkSeed]
    [SampleableType prims.SkPrf] [DecidableEq prims.Y]
    (optRand : PublicKeyCore prims.core → ProbComp prims.Y) (pkSeedDist : ProbComp prims.PkSeed)
    (n : ℕ) : Type :=
  SignatureAlg.StrongUnforgeableAdversary (muAlg (realAlg vp prims optRand pkSeedDist) n)

variable (optRand) in
open scoped Classical in
/-- Everything `bMU n A` does after drawing the seeds and `SK.prf`s `ps`. -/
noncomputable def restMU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n)
    (ps : List (prims.PkSeed × prims.SkPrf)) : OracleComp (MUSpec prims n) Bool := do
  let roots ← rootsM (vp := vp) n 0 ps
  let z ← (simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (MUSpec prims n))).liftTarget
      (StateT (MULog vp prims) (OracleComp (MUSpec prims n))) +
        appendLog ⟨signO optRand n ps roots⟩) (A.main (pksOf ps roots))).run []
  let verified ← (monadLift ((muAlg (funAlg vp prims optRand pkSeedDist) n).verify
    (pksOf ps roots) z.1.1 z.1.2) : OracleComp (MUSpec prims n) Bool)
  return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) z.2 z.1.1 z.1.2 && verified

variable (pkSeedDist) in
/-- One user's oracle-free key material: `PK.seed` and `SK.prf`. -/
noncomputable def seedPrf : ProbComp (prims.PkSeed × prims.SkPrf) := do
  let s ← pkSeedDist
  let f ← $ᵗ prims.SkPrf
  pure (s, f)

/-- **The multi-user PRF distinguisher.** -/
noncomputable def bMU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    OracleComp (MUSpec prims n) Bool :=
  (liftM (genList (seedPrf (prims := prims) pkSeedDist) n) : OracleComp (MUSpec prims n) _) >>=
    restMU optRand n A

/-! ## Answering the oracle by a function -/

section Sim

variable {n : ℕ}

theorem mu_free_apply {α : Type} (oa : OracleComp (publicHashSpec prims.core) α) :
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core)
      (m := ProbComp)).toMonadHom oa = pure (simulateQ (PublicHash.impl prims) oa) := by
  have hImpl : HasQuery.toQueryImpl (spec := publicHashSpec prims.core) (m := ProbComp) =
      (PublicHash.impl prims).liftTarget ProbComp := by
    ext q : 1
    rfl
  rw [HasQuery.QueryHom.ofSimulateQ_apply, hImpl, simulateQ_liftTarget]
  rfl

/-- `fnImpl H` as a public-hash-preserving monad morphism. -/
noncomputable def fnHomMU (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) :
    HasQuery.QueryHom (publicHashSpec prims.core) (OracleComp (MUSpec prims n)) ProbComp :=
  { toMonadHom := simulateQ' (Tables.fnImpl H)
    map_query' := fun q => by
      change simulateQ (Tables.fnImpl H) (pure (PublicHash.impl prims q)) =
        pure (PublicHash.impl prims q)
      exact simulateQ_pure _ _ }

theorem simulateQ_qry (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) (i : ℕ)
    (d : prims.PkSeed × Adrs) :
    simulateQ (Tables.fnImpl H) (qry n i d) = pure (prov H i d) := by
  unfold qry prov
  split <;> simp

theorem keygen_simMU (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) (i : ℕ) (s : prims.PkSeed) :
    simulateQ (Tables.fnImpl H)
      (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
        (fun a => qry n i (s, a)) s : OracleComp (MUSpec prims n) prims.Y) =
      pure (rootOf vp prims (prov H i) s) := by
  have h1 := GeneralScheme.keygenInternalWithSecretM_natural (vp := vp) prims.core (fnHomMU H)
    (fun a => qry n i (s, a)) (fun a => pure (prov H i (s, a)))
    (fun a _ => simulateQ_qry H i (s, a)) s
  have h2 := GeneralScheme.keygenInternalWithSecretM_natural (vp := vp) prims.core
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core) (m := ProbComp))
    (fun a => pure (prov H i (s, a))) (fun a => pure (prov H i (s, a)))
    (fun a _ => by simp) s
  rw [mu_free_apply] at h2
  exact h1.trans h2.symm

theorem sign_simMU (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) (i : ℕ) (s : prims.PkSeed)
    (msg : List Byte) (r R : prims.Y) :
    simulateQ (Tables.fnImpl H)
      (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
        (fun a => qry n i (s, a)) msg s r R :
        OracleComp (MUSpec prims n) (GeneralScheme.SignatureCore vp prims.core)) =
      pure (signOf vp prims (prov H i) msg ⟨s, r⟩ R) := by
  have h1 := GeneralScheme.signInternalWithSecretRandomizerM_natural (vp := vp) prims.core
    (fnHomMU H) (fun a => qry n i (s, a)) (fun a => pure (prov H i (s, a)))
    (fun a _ => simulateQ_qry H i (s, a)) msg s r R
  have h2 := GeneralScheme.signInternalWithSecretRandomizerM_natural (vp := vp) prims.core
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core) (m := ProbComp))
    (fun a => pure (prov H i (s, a))) (fun a => pure (prov H i (s, a)))
    (fun a _ => by simp) msg s r R
  rw [mu_free_apply] at h2
  exact h1.trans h2.symm

/-- The roots when the oracle is `H`. -/
def rootsP (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) :
    ℕ → List (prims.PkSeed × prims.SkPrf) → List prims.Y
  | _, [] => []
  | i, sf :: ps => rootOf vp prims (prov H i) sf.1 :: rootsP H (i + 1) ps

theorem simulateQ_rootsM (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) :
    ∀ (i : ℕ) (ps : List (prims.PkSeed × prims.SkPrf)),
      simulateQ (Tables.fnImpl H) (rootsM (vp := vp) n i ps) = pure (rootsP (vp := vp) H i ps)
  | _, [] => by simp [rootsM, rootsP]
  | i, sf :: ps => by
    simp [rootsM, rootsP, keygen_simMU, simulateQ_rootsM H (i + 1) ps]

/-- The key list of `funAlg` when the oracle is `H`. -/
def keysOf (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) (ps : List (prims.PkSeed × prims.SkPrf))
    (roots : List prims.Y) :
    List (PublicKeyCore prims.core × ((prims.PkSeed × Adrs → prims.Y) × prims.SkPrf)) :=
  (List.zipWith (fun sf r => ((⟨sf.1, r⟩ : PublicKeyCore prims.core), sf.2)) ps roots).mapIdx
    fun j x => (x.1, (prov H j, x.2))

theorem map_fst_keysOf (H : Fin n × (prims.PkSeed × Adrs) → prims.Y)
    (ps : List (prims.PkSeed × prims.SkPrf)) (roots : List prims.Y) :
    (keysOf H ps roots).map Prod.fst = pksOf ps roots := by
  refine List.ext_getElem? fun j => ?_
  simp only [keysOf, pksOf, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_zipWith]
  cases ps[j]? <;> cases roots[j]? <;> rfl

theorem simulateQ_signO (H : Fin n × (prims.PkSeed × Adrs) → prims.Y)
    (ps : List (prims.PkSeed × prims.SkPrf)) (roots : List prims.Y) (im : ℕ × List Byte) :
    simulateQ (Tables.fnImpl H) (signO (vp := vp) optRand n ps roots im) =
      (muAlg (funAlg vp prims optRand pkSeedDist) n).sign (pksOf ps roots)
        (keysOf H ps roots) im := by
  unfold signO
  simp only [muAlg, keysOf, List.getElem?_mapIdx, List.getElem?_zipWith]
  cases ps[im.1]? <;> cases roots[im.1]? <;>
    simp [funAlg, Tables.simulateQ_fnImpl_liftM, sign_simMU]

/-- Answering the function oracle by `h` inside a `StateT`-logged run. -/
theorem simulateQ_fnImpl_run_appendLog {D V M S α : Type} (h : D → V)
    (sign : M → OracleComp (unifSpec + (D →ₒ V)) S) (sign' : M → ProbComp S)
    (hs : ∀ m, simulateQ (Tables.fnImpl h) (sign m) = sign' m)
    (oa : OracleComp (unifSpec + (M →ₒ S)) α) :
    simulateQ (Tables.fnImpl h)
      ((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (D →ₒ V)))).liftTarget
          (StateT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + (D →ₒ V)))) + appendLog ⟨sign⟩)
        oa).run []) =
      (simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget
          (StateT (QueryLog (M →ₒ S)) ProbComp) + appendLog ⟨sign'⟩) oa).run [] := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  have hH : (Tables.fnImpl h).mapStateTBase
      (QueryImpl.liftTarget (StateT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + (D →ₒ V))))
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (D →ₒ V)))) + appendLog ⟨sign⟩) =
      (QueryImpl.liftTarget (StateT (QueryLog (M →ₒ S)) ProbComp)
          (HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) + appendLog ⟨sign'⟩) := by
    ext t : 1
    cases t with
    | inl n =>
      refine StateT.ext fun s => ?_
      simp [QueryImpl.mapStateTBase]
      exact Tables.simulateQ_fnImpl_liftM h (liftM (unifSpec.query n))
    | inr m =>
      refine StateT.ext fun s => ?_
      simp [QueryImpl.mapStateTBase, appendLog, hs]
  rw [hH]

/-- The run of a scheme's logging signing oracle is the `StateT` run of `appendLog`. -/
theorem runWithSigningOracle_eq_appendLog' {M PK SK S : Type}
    (alg : SignatureAlg ProbComp M PK SK S) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp (unifSpec + (M →ₒ S)) α) :
    alg.runWithSigningOracle pk sk oa =
      (simulateQ
        ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget
            (StateT (QueryLog (M →ₒ S)) ProbComp) + appendLog ⟨alg.sign pk sk⟩) oa).run [] := by
  have h := run_withLogging_eq_run_appendLog (spec₀ := unifSpec) ⟨alg.sign pk sk⟩ oa []
  refine Eq.trans ?_ h
  simp [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle]
  rfl

/-- **Simulation.**  Answering the oracle of `restMU` by `H` is the experiment body of `funAlg`
on the key list with user `i`'s secrets `prov H i`. -/
theorem simulateQ_restMU (H : Fin n × (prims.PkSeed × Adrs) → prims.Y)
    (A : MUForger vp prims optRand pkSeedDist n) (ps : List (prims.PkSeed × prims.SkPrf)) :
    simulateQ (Tables.fnImpl H) (restMU optRand n A ps) =
      bodyOn (funAlg vp prims optRand pkSeedDist) n (keysOf H ps (rootsP (vp := vp) H 0 ps))
        A.main := by
  unfold restMU bodyOn
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_rootsM, pure_bind]
  rw [map_fst_keysOf, simulateQ_fnImpl_run_appendLog H _ _ (simulateQ_signO H ps _),
    ← runWithSigningOracle_eq_appendLog']
  refine bind_congr fun z => ?_
  rw [Tables.simulateQ_fnImpl_liftM]

end Sim

/-! ## The key list in each world -/

section Keys

variable {n : ℕ}

theorem getElem?_rootsP (H : Fin n × (prims.PkSeed × Adrs) → prims.Y) :
    ∀ (i : ℕ) (ps : List (prims.PkSeed × prims.SkPrf)) (j : ℕ),
      (rootsP (vp := vp) H i ps)[j]? = ps[j]?.map fun sf => rootOf vp prims (prov H (i + j)) sf.1
  | _, [], j => by simp [rootsP]
  | i, sf :: ps, 0 => by simp [rootsP]
  | i, sf :: ps, j + 1 => by
    rw [show i + (j + 1) = i + 1 + j by omega]
    simp only [rootsP, List.getElem?_cons_succ, getElem?_rootsP H (i + 1) ps j]

/-- If user `i`'s provider is `hs[i]`, the key list is `hs` zipped with the seeds. -/
theorem keysOf_eq_zipWith (H : Fin n × (prims.PkSeed × Adrs) → prims.Y)
    (hs : List (prims.PkSeed × Adrs → prims.Y)) (hlen : hs.length = n)
    (hprov : ∀ i (hi : i < n), prov H i = hs[i]'(hlen ▸ hi))
    (ps : List (prims.PkSeed × prims.SkPrf)) (hps : ps.length = n) :
    keysOf H ps (rootsP (vp := vp) H 0 ps) = List.zipWith (userOf vp prims) hs ps := by
  refine List.ext_getElem? fun j => ?_
  simp only [keysOf, List.getElem?_mapIdx, List.getElem?_zipWith, getElem?_rootsP, zero_add]
  by_cases hj : j < n
  · rw [List.getElem?_eq_getElem (hps ▸ hj), List.getElem?_eq_getElem (hlen ▸ hj)]
    simp [userOf, hprov j hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

theorem prov_listPrf (ks : List prims.SkSeed) (hks : ks.length = n) (i : ℕ) (hi : i < n) :
    prov ((listPrf (skPrf vp prims) n).eval ks) i = hPrf vp prims (ks[i]'(hks ▸ hi)) := by
  funext d
  simp [prov, hi, listPrf, skPrf, hPrf, List.getElem?_eq_getElem (hks ▸ hi)]

theorem mu_keygenInternal_eq (k : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    GeneralScheme.keygenInternal vp prims k skPrf pkSeed =
      (⟨pkSeed, rootOf vp prims (hPrf vp prims k) pkSeed⟩,
       ⟨k, skPrf, pkSeed, rootOf vp prims (hPrf vp prims k) pkSeed⟩) := by
  unfold rootOf hPrf GeneralScheme.keygenInternalWithSecretM
  rw [GeneralHypertree.rootWithSecretM_eq_rootM]
  unfold GeneralScheme.keygenInternal GeneralScheme.keygenInternalM Scheme.Program.keygen
  simp only [simulateQ_bind, simulateQ_pure]
  rfl

end Keys

/-! ## Real world -/

section Real

variable {n : ℕ}

variable (vp prims) in
/-- The provider and `SK.prf` of a real secret key. -/
def φReal (sk : SecretKeyCore prims.core) : (prims.PkSeed × Adrs → prims.Y) × prims.SkPrf :=
  (hPrf vp prims sk.skSeed, sk.skPrf)

theorem funAlg_sign_real (pk : PublicKeyCore prims.core) (sk : SecretKeyCore prims.core)
    (hpk : pk = ⟨sk.pkSeed, sk.pkRoot⟩) (m : List Byte) :
    (funAlg vp prims optRand pkSeedDist).sign pk (φReal vp prims sk) m =
      (realAlg vp prims optRand pkSeedDist).sign pk sk m := by
  subst hpk
  simp only [funAlg, realAlg, internalAlg, φReal]
  refine bind_congr fun addrnd => ?_
  unfold signOf hPrf
  rw [GeneralScheme.signInternalWithSecretRandomizerM_eq_signInternalWithRandomizerM]
  rfl

theorem consistent_of_mem_support_realKeygen
    {x : PublicKeyCore prims.core × SecretKeyCore prims.core}
    (hx : x ∈ support (realAlg vp prims optRand pkSeedDist).keygen) :
    x.1 = ⟨x.2.pkSeed, x.2.pkRoot⟩ := by
  simp only [realAlg, internalAlg, mem_support_bind_iff, mem_support_pure_iff] at hx
  obtain ⟨s, -, k, -, f, -, rfl⟩ := hx
  rw [mu_keygenInternal_eq]

/-- **Real world** of the multi-user PRF game at `bMU n A`: the multi-user experiment against
`realAlg`. -/
theorem prfReal_bMU (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[(listPrf (skPrf vp prims) n).prfRealExperiment (bMU n A)] =
      𝒟[SignatureAlg.strongUnforgeableExperiment A] := by
  have step1 : (listPrf (skPrf vp prims) n).prfRealExperiment (bMU n A) =
      genList ($ᵗ prims.SkSeed) n >>= fun ks =>
        genList (seedPrf (prims := prims) pkSeedDist) n >>= fun ps =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n
            (keysOf ((listPrf (skPrf vp prims) n).eval ks) ps
              (rootsP (vp := vp) ((listPrf (skPrf vp prims) n).eval ks) 0 ps)) A.main := by
    unfold PRFScheme.prfRealExperiment
    refine bind_congr fun ks => ?_
    change simulateQ (Tables.fnImpl ((listPrf (skPrf vp prims) n).eval ks)) _ = _
    unfold bMU
    rw [simulateQ_bind, Tables.simulateQ_fnImpl_liftM]
    exact bind_congr fun ps => simulateQ_restMU _ A ps
  rw [step1, strongUnforgeableExperiment_muAlg]
  calc _ = 𝒟[genList ($ᵗ prims.SkSeed) n >>= fun ks =>
        genList (seedPrf (prims := prims) pkSeedDist) n >>= fun ps =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n
            (List.zipWith (fun k sf => userOf vp prims (hPrf vp prims k) sf) ks ps) A.main] := by
        refine evalDist_bind_congr_of_support _ _ _ fun ks hks => ?_
        refine evalDist_bind_congr_of_support _ _ _ fun ps hps => ?_
        have hk := (mem_support_genList _ n ks hks).1
        rw [keysOf_eq_zipWith _ (ks.map (hPrf vp prims)) (by simp [hk])
          (fun i hi => by simp [prov_listPrf ks hk i hi])
          ps (mem_support_genList _ n ps hps).1, List.zipWith_map_left]
    _ = 𝒟[genList (do
          let k ← $ᵗ prims.SkSeed
          let sf ← seedPrf (prims := prims) pkSeedDist
          pure (userOf vp prims (hPrf vp prims k) sf)) n >>= fun keys =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main] :=
        evalDist_genList_zipWith ($ᵗ prims.SkSeed) (seedPrf (prims := prims) pkSeedDist)
          (fun k sf => userOf vp prims (hPrf vp prims k) sf) n
          (fun keys => bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main)
    _ = 𝒟[genList (Prod.map id (φReal vp prims) <$>
          (realAlg vp prims optRand pkSeedDist).keygen) n >>= fun keys =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main] := by
        refine evalDist_genList_congr (fun {_} => ?_) n _
        simp only [seedPrf, realAlg, internalAlg, bind_assoc, pure_bind, map_bind, map_pure,
          mu_keygenInternal_eq]
        exact OracleComp.evalDist_bind_bind_swap _ _ _
    _ = 𝒟[genKeys (realAlg vp prims optRand pkSeedDist) n >>= fun keys =>
          bodyOn (realAlg vp prims optRand pkSeedDist) n keys A.main] := by
        rw [genList_map, ← genKeys_eq_genList, map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind]
        refine evalDist_bind_congr_of_support _ _ _ fun keys hkeys => ?_
        rw [genKeys_eq_genList] at hkeys
        rw [bodyOn_map _ _ (φReal vp prims) (fun x => x.1 = ⟨x.2.pkSeed, x.2.pkRoot⟩)
          (fun pk sk h m => funAlg_sign_real pk sk h m) rfl n keys
          (fun x hx => consistent_of_mem_support_realKeygen
            ((mem_support_genList _ n keys hkeys).2 x hx))]

end Real

/-! ## Ideal world -/

section Ideal

variable {n : ℕ}

/-- Every secret child of a ledger address is FIPS-canonical. -/
theorem mu_canonical_of_secretChild (hb : CanonicalAddressBounds vp.params) {a b : Adrs}
    (hmem : b ∈ constructionAddresses vp) (h : .inl a ∈ childAdrs vp b) :
    a.isCanonical = true := by
  rcases List.mem_append.1 (mem_secretChildren_of_inl_mem_childAdrs hmem h) with h1 | h2
  · obtain ⟨⟨pos, i⟩, -, rfl⟩ := List.mem_map.1 h1
    exact (addressFacts_wotsSkAdrs hb pos i).canonical
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h2
    have hc := (addressFacts_forsLeafAddresses vp hb b' hb').canonical
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Adrs.fits_of_isCanonical b' hc
    simp [Adrs.isCanonical, forsSkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
      Adrs.setTreeIndex, Adrs.getKeyPairAddress, f1, f2, f4, f6]
    exact ⟨by decide, by decide⟩

/-- The oracle inputs of user `i`: its own `PK.seed` and a canonical address. -/
def muDom (n : ℕ) (ps : List (prims.PkSeed × prims.SkPrf)) :
    Set (Fin n × (prims.PkSeed × Adrs)) :=
  {x | (∃ sf, ps[x.1.val]? = some sf ∧ x.2.1 = sf.1) ∧ x.2.2.isCanonical = true}

theorem injOn_muDom (ps : List (prims.PkSeed × prims.SkPrf)) :
    Set.InjOn (fun x : Fin n × (prims.PkSeed × Adrs) => (x.1, secIdx x.2.2)) (muDom n ps) := by
  rintro ⟨i, s, a⟩ ⟨⟨sf, hsf, hs⟩, ha⟩ ⟨i', s', a'⟩ ⟨⟨sf', hsf', hs'⟩, ha'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have : sf = sf' := Option.some.inj (hsf.symm.trans hsf')
  subst this
  have := secIdx_injOn_canonical ha ha' h2
  simp_all

theorem queriesIn_qry (hb : CanonicalAddressBounds vp.params)
    (ps : List (prims.PkSeed × prims.SkPrf)) (i : ℕ) (sf : prims.PkSeed × prims.SkPrf)
    (hsf : ps[i]? = some sf) (a b : Adrs) (hmem : b ∈ constructionAddresses vp)
    (hab : .inl a ∈ childAdrs vp b) :
    Tables.QueriesIn (muDom n ps) (qry n i (sf.1, a)) := by
  unfold qry
  split
  · exact Tables.queriesIn_functionQuery ⟨⟨sf, hsf, rfl⟩, mu_canonical_of_secretChild hb hmem hab⟩
  · exact Tables.queriesIn_pure _ _

theorem queriesIn_rootsM (hb : CanonicalAddressBounds vp.params)
    (ps : List (prims.PkSeed × prims.SkPrf)) :
    ∀ (i : ℕ) (qs : List (prims.PkSeed × prims.SkPrf)), ps.drop i = qs →
      Tables.QueriesIn (muDom n ps) (rootsM (vp := vp) n i qs)
  | _, [], _ => Tables.queriesIn_pure _ _
  | i, sf :: qs, h => by
    have hsf : ps[i]? = some sf := by
      have := congrArg (·[0]?) h
      simpa using this
    have hdrop : ps.drop (i + 1) = qs := by
      rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    unfold rootsM
    refine Tables.queriesIn_bind ?_ fun r => Tables.queriesIn_bind
      (queriesIn_rootsM hb ps (i + 1) qs hdrop) fun rs => Tables.queriesIn_pure _ _
    exact keygenInternalWithSecretM_pred_of_ledger
      (m := OracleComp (MUSpec prims n))
      (fun {α} oa => Tables.QueriesIn (muDom n ps) oa) (fun x => Tables.queriesIn_pure _ x)
      (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core
      (queriesIn_qry hb ps i sf hsf) sf.1 (fun a _ xs => Tables.queriesIn_pure _ _)

theorem queriesIn_signO (hb : CanonicalAddressBounds vp.params)
    (ps : List (prims.PkSeed × prims.SkPrf)) (roots : List prims.Y) (im : ℕ × List Byte) :
    Tables.QueriesIn (muDom n ps) (signO (vp := vp) optRand n ps roots im) := by
  unfold signO
  cases hsf : ps[im.1]? with
  | none => exact Tables.queriesIn_pure _ _
  | some sf =>
    cases roots[im.1]? with
    | none => exact Tables.queriesIn_pure _ _
    | some r =>
      simp only
      rw [map_eq_bind_pure_comp]
      refine Tables.queriesIn_bind (Tables.queriesIn_bind (Tables.queriesIn_liftM _ _)
        fun addrnd => ?_) fun _ => Tables.queriesIn_pure _ _
      exact signInternalWithSecretRandomizerM_pred_of_ledger
        (m := OracleComp (MUSpec prims n))
        (fun {α} oa => Tables.QueriesIn (muDom n ps) oa) (fun x => Tables.queriesIn_pure _ x)
        (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core
        (queriesIn_qry hb ps im.1 sf hsf) im.2 sf.1 r _
        (fun a _ xs => Tables.queriesIn_pure _ _) (Tables.queriesIn_pure _ _)

theorem queriesIn_restMU (hb : CanonicalAddressBounds vp.params)
    (A : MUForger vp prims optRand pkSeedDist n) (ps : List (prims.PkSeed × prims.SkPrf)) :
    Tables.QueriesIn (muDom n ps) (restMU optRand n A ps) := by
  unfold restMU
  refine Tables.queriesIn_bind (queriesIn_rootsM hb ps 0 ps rfl) fun roots => ?_
  refine Tables.queriesIn_bind ?_ fun z => Tables.queriesIn_bind (Tables.queriesIn_liftM _ _)
    fun v => Tables.queriesIn_pure _ _
  refine AllQueriesSatisfy.simulateQ_run (P := fun _ => True)
    (allQueriesSatisfy_of_forall (fun _ => trivial) _) (fun t _ s => ?_) []
  cases t with
  | inl k =>
    simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
    exact Tables.queriesIn_bind (Tables.queriesIn_liftM _ (liftM (unifSpec.query k)))
      fun x => Tables.queriesIn_pure _ _
  | inr im =>
    simp only [QueryImpl.add_apply_inr, run_appendLog_apply]
    exact Tables.queriesIn_bind (queriesIn_signO hb ps roots im) fun _ => Tables.queriesIn_pure _ _

theorem prov_ofRows (tbls : List (SecretTable vp prims)) (htb : tbls.length = n) (i : ℕ)
    (hi : i < n) :
    prov (fun x : Fin n × (prims.PkSeed × Adrs) => ofRows (n := n) tbls (x.1, secIdx x.2.2)) i =
      hTbl vp prims (tbls[i]'(htb ▸ hi)) := by
  funext d
  simp [prov, hi, ofRows, hTbl, secretOf, List.getElem?_eq_getElem (htb ▸ hi)]

variable (vp prims) in
/-- The provider and `SK.prf` of a table key. -/
def φTbl (sk : SecretTable vp prims × prims.SkPrf) :
    (prims.PkSeed × Adrs → prims.Y) × prims.SkPrf :=
  (hTbl vp prims sk.1, sk.2)

/-- **Ideal world** of the multi-user PRF game at `bMU n A`: the multi-user experiment against
`tableAlg`. -/
theorem prfIdeal_bMU (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[PRFScheme.prfIdealExperiment (bMU n A)] =
      𝒟[SignatureAlg.strongUnforgeableExperiment
        (sigAlg := muAlg (tableAlg vp prims optRand pkSeedDist) n) ⟨A.main⟩] := by
  have key := Tables.evalDist_prfIdealExperiment_liftM_bind (I := Fin n × SecIdx) (R := prims.Y)
    (genList (seedPrf (prims := prims) pkSeedDist) n) (restMU optRand n A)
    (fun _ x => (x.1, secIdx x.2.2)) (muDom n) (fun ps _ => injOn_muDom ps)
    (fun ps _ => queriesIn_restMU hS.bounds A ps)
  refine key.trans ?_
  rw [strongUnforgeableExperiment_muAlg]
  simp only [simulateQ_restMU]
  calc _ = 𝒟[genList (seedPrf (prims := prims) pkSeedDist) n >>= fun ps =>
        genList (sampleTable vp prims) n >>= fun tbls =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n
            (List.zipWith (fun tbl sf => userOf vp prims (hTbl vp prims tbl) sf) tbls ps)
            A.main] := by
        refine evalDist_bind_congr_of_support _ _ _ fun ps hps => ?_
        rw [uniformTable_finProd_bind]
        refine evalDist_bind_congr_of_support _ _ _ fun tbls htbls => ?_
        have ht := (mem_support_genList _ n tbls htbls).1
        rw [keysOf_eq_zipWith _ (tbls.map (hTbl vp prims)) (by simp [ht])
          (fun i hi => by simp [prov_ofRows tbls ht i hi])
          ps (mem_support_genList _ n ps hps).1, List.zipWith_map_left]
    _ = 𝒟[genList (sampleTable vp prims) n >>= fun tbls =>
        genList (seedPrf (prims := prims) pkSeedDist) n >>= fun ps =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n
            (List.zipWith (fun tbl sf => userOf vp prims (hTbl vp prims tbl) sf) tbls ps)
            A.main] := OracleComp.evalDist_bind_bind_swap _ _ _
    _ = 𝒟[genList (do
          let tbl ← sampleTable vp prims
          let sf ← seedPrf (prims := prims) pkSeedDist
          pure (userOf vp prims (hTbl vp prims tbl) sf)) n >>= fun keys =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main] :=
        evalDist_genList_zipWith (sampleTable vp prims) (seedPrf (prims := prims) pkSeedDist)
          (fun tbl sf => userOf vp prims (hTbl vp prims tbl) sf) n
          (fun keys => bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main)
    _ = 𝒟[genList (Prod.map id (φTbl vp prims) <$>
          (tableAlg vp prims optRand pkSeedDist).keygen) n >>= fun keys =>
          bodyOn (funAlg vp prims optRand pkSeedDist) n keys A.main] := by
        refine evalDist_genList_congr (fun {_} => ?_) n _
        simp only [seedPrf, tableAlg, bind_assoc, pure_bind, map_bind, map_pure]
        exact OracleComp.evalDist_bind_bind_swap _ _ _
    _ = _ := by
        rw [genList_map, ← genKeys_eq_genList, map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_apply, pure_bind]
        refine evalDist_bind_congr_of_support _ _ _ fun keys _ => ?_
        rw [bodyOn_map (tableAlg vp prims optRand pkSeedDist) (funAlg vp prims optRand pkSeedDist)
          (φTbl vp prims) (fun _ => True) (fun pk sk _ m => rfl) rfl n keys
          (fun _ _ => trivial)]

end Ideal

/-! ## The hop -/

/-- **Multi-user `PRF` hop.**  For every multi-user forger `A` against `n` users of SLH-DSA, its
advantage is at most its advantage against `n` users of `tableAlg` (every user's secret values
from an independent uniform table) plus **one** multi-user PRF advantage, of `bMU n A`. -/
theorem stepPRF_mu (hS : Structural vp prims) (n : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (sigAlg := muAlg (tableAlg vp prims optRand pkSeedDist) n) ⟨A.main⟩ +
        (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) := by
  simp only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  rw [← prfReal_bMU, ← prfIdeal_bMU hS, PRFScheme.prfAdvantage]
  exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _

end Slh

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.stepPRF_mu
