import Reduction.SufChosenRandFinal

/-!
# Caller-chosen `opt_rand`: resources of the reduction adversaries

`Reduction/SufChosenRandBytes.lean` and `Reduction/SufChosenRandEmbed.lean` bound the signing
queries of the wrappers (`toInternalC`, `bytesToTypedC`, `pureBytesToTypedC`, `embedC`).  This
file bounds the oracle queries of the reduction adversaries of the chosen-`addrnd` theorems
(`Reduction/SufChosenRand*.lean`, `Reduction/SufChosenRandFinal.lean`), for a forger with at
most `qs` signing queries, with the closed forms `counts vp qs` of `Reduction/Headline.lean`
(`FinalResourcesC`, `final_resources_chosenRand`):

* `prf` — `bPrfCC B` makes at most `2^h'·len + qs·signReads vp` function queries (the bound of
  `bPrfC_queryBound_exact` for standard forgers);
* `msg` — `bPrfMsgC B` makes at most `qs` `PRF_msg` queries;
* `itsr` — `bItsrC B` registers at most `qs` ITSR targets;
* `open_pick`, `open_find` — `bOpenPreC B` makes no collection query when it commits, and at
  most `qs·k` opening queries;
* `open_commit`, `tcr_choose`, `tcr_targets`, `class_targets`, `wots_signed` — the
  forger-independent first phases: `bOpenPreC B` commits to the FORS-leaf tweaks;
  `bTcrC B` registers exactly the `tcrTargets vp` honest hash calls (no collection query);
  `bTcrArCT n B` attains its tight cap `arityTargets vp n`; `bWotsC B` signs every WOTS+
  instance at most once;
* `dspr_targets`, `tcrF_targets`, `ud`, `pre`, `tcrW` — the wrappers `toDspr`, `toTcr`, `rUd`,
  `rPre`, `rTcr` (statements for every inner adversary, as in `FinalResources`).

The counting lemmas for one key generation and one signature with secrets read from the `PRF`
oracle are private in `Reduction/PRFHop.lean`; they are restated here (as in
`Reduction/SufHopPrf.lean`).

Not covered (as for the eager phase-1 adversaries of standard forgers): own sampling and hash
evaluations; the adversaries sample the whole secret table.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open TweakableHash

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## Query count of key generation and signing with secrets from the `PRF` oracle
(restated from `Reduction/PRFHop.lean`, where these lemmas are private) -/

attribute [local instance] prfQC probQC

/-- A query-free continuation does not change the bound. -/
private theorem queryBound_bind_pure' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (p : ι → Prop) [DecidablePred p] (oa : OracleComp spec α) (f : α → OracleComp spec β) (n : ℕ)
    (h : IsQueryBoundP oa p n) (hf : ∀ x, ∃ b, f x = pure b) :
    IsQueryBoundP (oa >>= f) p n := by
  have key := isQueryBoundP_bind (ob := f) (m := 0) h fun x _ => by
    obtain ⟨b, hb⟩ := hf x
    rw [hb]; exact isQueryBoundP_pure _ _ _
  simpa only [Nat.add_zero] using key

section Count

variable {ι : Type} {spec : OracleSpec ι} (core : CorePrimitives vp.params)
  {hash : Adrs → core.Y → OracleComp spec core.Y}
  {compress : Adrs → List core.Y → OracleComp spec core.Y}
  {nodeHash : Adrs → core.Y → core.Y → OracleComp spec core.Y}
  {secret : Adrs → OracleComp spec core.Y}

private theorem tqb0_pure {α : Type} (x : α) : IsTotalQueryBound (pure x : OracleComp spec α) 0 :=
  trivial

private theorem tqb0_bind {α β : Type} (oa : OracleComp spec α) (ob : α → OracleComp spec β)
    (h1 : IsTotalQueryBound oa 0) (h2 : ∀ x, IsTotalQueryBound (ob x) 0) :
    IsTotalQueryBound (oa >>= ob) 0 :=
  isTotalQueryBound_bind h1 h2

private theorem tqb_ofFnM {α : Type} {k : ℕ} (g : Fin k → OracleComp spec α) (c : ℕ)
    (h : ∀ i, IsTotalQueryBound (g i) c) : IsTotalQueryBound (Vector.ofFnM g) (k * c) := by
  induction k with
  | zero =>
      rw [Vector.ofFnM_zero]
      trivial
  | succ k ih =>
      rw [Vector.ofFnM_succ]
      refine (isTotalQueryBound_bind (ih (fun i => g i.castSucc) (fun i => h i.castSucc))
        fun xs => isTotalQueryBound_bind (n₂ := 0) (h (Fin.last k)) fun a => tqb0_pure _).mono ?_
      rw [Nat.succ_mul]
      omega

variable (hhash : ∀ a y, IsTotalQueryBound (hash a y) 0)
  (hcompress : ∀ a ys, IsTotalQueryBound (compress a ys) 0)
  (hnode : ∀ a l r, IsTotalQueryBound (nodeHash a l r) 0)
  (hsecret : ∀ a, IsTotalQueryBound (secret a) 1)

include hhash in
private theorem chain_tqb (adrs : Adrs) (x : core.Y) (i s : ℕ) :
    IsTotalQueryBound (chainWith hash adrs x i s) 0 :=
  chainWith_pred (m := OracleComp spec) (fun oa => IsTotalQueryBound oa 0) tqb0_pure tqb0_bind
    x i s fun _ _ y => hhash _ y

include hhash hsecret in
private theorem wotsTops_tqb (adrs : Adrs) :
    IsTotalQueryBound (wotsPkGenTopsWithSecret core hash secret adrs) vp.params.len := by
  have h := tqb_ofFnM (fun i : Fin vp.params.len => do
      let x ← secret (wotsSkAdrs adrs i.val)
      chainWith hash (wotsChainAdrs adrs i.val) x 0 (vp.params.w - 1)) 1
    (fun i => isTotalQueryBound_bind (hsecret _) fun x => chain_tqb core hhash _ x _ _)
  rw [Nat.mul_one] at h
  exact h

include hhash hsecret in
private theorem wotsSign_tqb (msg : core.Y) (adrs : Adrs) :
    IsTotalQueryBound (wotsSignWithSecret core hash secret msg adrs) vp.params.len := by
  have h := tqb_ofFnM (fun i : Fin vp.params.len => do
      let x ← secret (wotsSkAdrs adrs i.val)
      chainWith hash (wotsChainAdrs adrs i.val) x 0 (chainStepsCore core msg i.val)) 1
    (fun i => isTotalQueryBound_bind (hsecret _) fun x => chain_tqb core hhash _ x _ _)
  rw [Nat.mul_one] at h
  exact h

include hhash hcompress hsecret in
private theorem wotsPkGen_tqb (adrs : Adrs) :
    IsTotalQueryBound (wotsPkGenWithSecret core hash compress secret adrs) vp.params.len :=
  isTotalQueryBound_bind (n₂ := 0) (wotsTops_tqb core hhash hsecret adrs) fun _ => hcompress _ _

include hhash hcompress hnode hsecret in
private theorem xmssNode_tqb (adrs : Adrs) (z t : ℕ) :
    IsTotalQueryBound (xmssNodeWithSecret core hash compress nodeHash secret adrs z t)
      (2 ^ z * vp.params.len) := by
  have h := PerfectMerkleTree.isTotalQueryBound_merkleRootM
    (xmssLeafWithSecret core hash compress secret adrs) (xmssNodeHashWith nodeHash adrs)
    vp.params.len 0 z t (fun i => wotsPkGen_tqb core hhash hcompress hsecret _)
    (fun h i l r => hnode _ l r)
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact h

include hhash hcompress hnode hsecret in
private theorem xmssSign_tqb (msg : core.Y) (adrs : Adrs) (idx : ℕ) :
    IsTotalQueryBound (xmssSignWithSecret core hash compress nodeHash secret msg adrs idx)
      (2 ^ vp.params.hp * vp.params.len) := by
  have h := PerfectMerkleTree.isTotalQueryBound_intrinsicAuthPathM
    (xmssLeafWithSecret core hash compress secret adrs) (xmssNodeHashWith nodeHash adrs)
    vp.params.len 0 idx vp.params.hp (fun i => wotsPkGen_tqb core hhash hcompress hsecret _)
    (fun h i l r => hnode _ l r)
  refine (isTotalQueryBound_bind h fun path => isTotalQueryBound_bind
    (wotsSign_tqb core hhash hsecret msg _) fun sig => tqb0_pure _).mono ?_
  have hpos : 0 < 2 ^ vp.params.hp := pow_pos (by decide) _
  have : 2 ^ vp.params.hp * vp.params.len =
      (2 ^ vp.params.hp - 1) * vp.params.len + vp.params.len := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
  omega

include hhash hcompress hnode in
private theorem xmssPk_tqb (idx : ℕ) (sig : XmssSig vp.params core) (msg : core.Y) (adrs : Adrs) :
    IsTotalQueryBound (xmssPkFromSigWith core hash compress nodeHash idx sig msg adrs) 0 :=
  xmssPkFromSigWith_pred (m := OracleComp spec) (fun oa => IsTotalQueryBound oa 0)
    tqb0_pure tqb0_bind core (fun a _ y => hhash a y) (fun a _ ys => hcompress a ys)
    (fun a _ l r => hnode a l r) idx sig msg adrs

include hhash hcompress hnode hsecret in
private theorem signFromPos_tqb (recoverFinal : Bool) (pos : LayerPosition vp) :
    ∀ (layers : ℕ) (h : pos.layer.val + layers = vp.params.d) (msg : core.Y),
      IsTotalQueryBound (GeneralHypertree.signFromPositionWithSecret core hash compress nodeHash
        secret recoverFinal pos layers h msg) (layers * (2 ^ vp.params.hp * vp.params.len))
  | 0, _, _ => by
      rw [GeneralHypertree.signFromPositionWithSecret]
      trivial
  | 1, _, msg => by
      rw [GeneralHypertree.signFromPositionWithSecret]
      refine (isTotalQueryBound_bind (n₂ := 0)
        (xmssSign_tqb core hhash hcompress hnode hsecret msg _ _) fun sig => ?_).mono (by omega)
      cases recoverFinal
      · exact tqb0_pure _
      · exact tqb0_bind _ _ (xmssPk_tqb core hhash hcompress hnode _ sig msg _) fun _ =>
          tqb0_pure _
  | layers + 2, _, msg => by
      rw [GeneralHypertree.signFromPositionWithSecret]
      refine (isTotalQueryBound_bind (xmssSign_tqb core hhash hcompress hnode hsecret msg _ _)
        fun sig => isTotalQueryBound_bind (xmssPk_tqb core hhash hcompress hnode _ sig msg _)
          fun root => isTotalQueryBound_bind
            (signFromPos_tqb false _ (layers + 1) _ root) fun _ => tqb0_pure _).mono ?_
      exact Nat.le_of_eq (by ring)

include hhash hnode hsecret in
private theorem forsSign_tqb (md : List Byte) (adrs : Adrs) :
    IsTotalQueryBound (forsSignWithSecret core hash nodeHash secret md adrs)
      (vp.params.k * 2 ^ vp.params.a) := by
  refine tqb_ofFnM _ _ fun i => ?_
  have h := PerfectMerkleTree.isTotalQueryBound_intrinsicAuthPathM
    (forsLeafWithSecret core hash secret adrs) (forsNodeHashWith nodeHash adrs)
    1 0 (i.val * 2 ^ vp.params.a + forsIdx vp.params md i.val) vp.params.a
    (fun j => isTotalQueryBound_bind (hsecret _) fun x => hhash _ x)
    (fun h i l r => hnode _ l r)
  refine (isTotalQueryBound_bind (hsecret _) fun sk => isTotalQueryBound_bind h
    fun path => tqb0_pure _).mono ?_
  have hpos : 0 < 2 ^ vp.params.a := pow_pos (by decide) _
  omega

include hhash hcompress hnode in
private theorem forsPk_tqb (sig : ForsSigCore vp.params core) (md : List Byte) (adrs : Adrs) :
    IsTotalQueryBound (forsPkFromSigWith core hash nodeHash compress sig md adrs) 0 :=
  forsPkFromSigWith_pred (m := OracleComp spec) (fun oa => IsTotalQueryBound oa 0)
    tqb0_pure tqb0_bind core (fun a _ y => hhash a y) (fun a _ ys => hcompress a ys)
    (fun a _ l r => hnode a l r) sig md adrs

end Count

private theorem functionQuery_tqb (d : prims.PkSeed × Adrs) :
    IsTotalQueryBound (PRFScheme.functionQuery d :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) 1 := by
  simp [PRFScheme.functionQuery, IsTotalQueryBound]

private theorem keygen_tqb (pkSeed : prims.PkSeed) :
    IsTotalQueryBound (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
        (fun a => PRFScheme.functionQuery (pkSeed, a)) pkSeed :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y)
      (2 ^ vp.params.hp * vp.params.len) :=
  xmssNode_tqb prims.core (fun _ _ => tqb0_pure _) (fun _ _ => tqb0_pure _)
    (fun _ _ _ => tqb0_pure _) (fun a => functionQuery_tqb (pkSeed, a)) _ _ _

private theorem sign_tqb (pkSeed : prims.PkSeed) (msg : List Byte) (pkRoot R : prims.Y) :
    IsTotalQueryBound (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
        (fun a => PRFScheme.functionQuery (pkSeed, a)) msg pkSeed pkRoot R :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)
          (GeneralScheme.SignatureCore vp prims.core))
      (signReads vp) := by
  have hf : ∀ (a : Adrs) (y : prims.core.Y), IsTotalQueryBound (PublicHash.f prims.core pkSeed a y :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) 0 :=
    fun _ _ => tqb0_pure _
  have htl : ∀ (a : Adrs) (ys : List prims.core.Y),
      IsTotalQueryBound (PublicHash.tl prims.core pkSeed a ys :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) 0 :=
    fun _ _ => tqb0_pure _
  have hh : ∀ (a : Adrs) (l r : prims.core.Y),
      IsTotalQueryBound (PublicHash.h prims.core pkSeed a l r :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) 0 :=
    fun _ _ _ => tqb0_pure _
  have hs := fun a : Adrs => functionQuery_tqb (prims := prims) (pkSeed, a)
  unfold GeneralScheme.signInternalWithSecretRandomizerM
  refine (isTotalQueryBound_bind (n₁ := 0) (tqb0_pure _) fun digest =>
    isTotalQueryBound_bind (forsSign_tqb prims.core hf hh hs _ _) fun forsSig =>
      isTotalQueryBound_bind (forsPk_tqb prims.core hf htl hh forsSig _ _) fun forsPk =>
        isTotalQueryBound_bind (signFromPos_tqb prims.core hf htl hh hs _ _ _ _ _) fun htSig =>
          tqb0_pure _).mono ?_
  unfold signReads
  omega

/-! ## The `PRF` distinguisher -/

/-- The forger run inside `bRestC`: at most `signReads vp` function queries per signing query,
none per sampling query. -/
theorem bRestC_run_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pkSeed : prims.PkSeed) (root : prims.Y) (skPrf : prims.SkPrf) :
    IsQueryBoundP (runForgerRet B ⟨pkSeed, root⟩ (prfSignC ⟨pkSeed, root⟩ skPrf))
      (fun i => i.isRight = true) (qs * signReads vp) := by
  unfold runForgerRet
  refine IsQueryBoundP.simulateQ_run_of_step_le (hB _) (fun t ht s => ?_) (fun t ht s => ?_) []
  · cases t with
    | inl n => simp at ht
    | inr q =>
      have h := (sign_tqb (prims := prims) pkSeed q.1 root
        (prims.PRFmsg skPrf q.2 q.1)).isQueryBoundP (p := fun i => Sum.isRight i = true)
      have key := isQueryBoundP_bind (m := 0) h fun sig _ =>
        isQueryBoundP_pure (fun (i : ℕ ⊕ (prims.PkSeed × Adrs)) => i.isRight = true)
          (sig, s ++ [(q.1, sig)]) 0
      simpa [retOracle, prfSignC] using key
  · cases t with
    | inl n =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
      refine queryBound_bind_pure' _ _ _ _ ?_ (fun x => ⟨_, rfl⟩)
      exact isQueryBoundP_liftM_isRight (liftM (unifSpec.query n) : ProbComp _)
    | inr q => simp at ht

/-- **Function queries of `bPrfC B`**: at most `2^h'·len + qs·signReads vp` (key generation,
then one signature per signing query). -/
theorem bPrfC_queryBound_exactC (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bPrfC pkSeedDist B) (fun i => i.isRight = true)
      (2 ^ vp.params.hp * vp.params.len + qs * signReads vp) := by
  have key := isQueryBoundP_bind
    (isQueryBoundP_liftM_isRight (hs := (prims.PkSeed × Adrs) →ₒ prims.Y) pkSeedDist)
    fun pkSeed _ => isQueryBoundP_bind
      (isQueryBoundP_liftM_isRight (hs := (prims.PkSeed × Adrs) →ₒ prims.Y)
        ($ᵗ prims.SkPrf : ProbComp prims.SkPrf)) fun skPrf _ =>
      isQueryBoundP_bind ((keygen_tqb (vp := vp) (prims := prims) pkSeed).isQueryBoundP
        (p := fun i => Sum.isRight i = true)) fun root _ =>
        isQueryBoundP_bind (m := 0) (bRestC_run_queryBound B qs hB pkSeed root skPrf) fun z _ =>
          isQueryBoundP_pure (fun (i : ℕ ⊕ (prims.PkSeed × Adrs)) => i.isRight = true)
            (sufC ⟨pkSeed, root⟩ z.1 z.2) 0
  simp only [Nat.zero_add, Nat.add_zero] at key
  exact key

/-- **Function queries of `bPrfCC B`** (the distinguisher of the final bounds, in `skPrfC`). -/
theorem bPrfCC_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bPrfCC pkSeedDist B) (fun i => i.isRight = true)
      (2 ^ vp.params.hp * vp.params.len + qs * signReads vp) :=
  Restrict.queryBound_restrict _ (bPrfC_queryBound_exactC B qs hB)

/-! ## The `PRF_msg` distinguisher -/

/-- **`PRF_msg` queries of `bPrfMsgC B`**: one per signing query, at `(addrnd, M)`. -/
theorem bPrfMsgC_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bPrfMsgC pkSeedDist B) (fun i => i.isRight = true) qs := by
  have hrun : ∀ (pkSeed : prims.PkSeed) (tbl : SecretTable vp prims),
      IsQueryBoundP (runForgerRet B (idealPk vp prims tbl pkSeed)
        (msgSignC (idealPk vp prims tbl pkSeed) tbl)) (fun i => i.isRight = true) qs := by
    intro pkSeed tbl
    unfold runForgerRet
    refine IsQueryBoundP.simulateQ_run_add_inr_of_step (fun t => by simp) (hB _) ?_ ?_ ?_ _
    · intro t s
      simp only [QueryImpl.liftTarget_apply, StateT.run_monadLift]
      refine queryBound_bind_pure' _ _ _ _ ?_ (fun x => ⟨_, rfl⟩)
      exact isQueryBoundP_liftM_isRight (liftM (unifSpec.query t) : ProbComp _)
    · intro q _ s
      have hq : IsQueryBoundP (PRFScheme.functionQuery (q.2, q.1) :
          OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) prims.Y)
          (fun i => i.isRight = true) 1 := by
        simp [PRFScheme.functionQuery]
      have key := isQueryBoundP_bind (m := 0) hq fun R _ =>
        isQueryBoundP_pure (fun (i : ℕ ⊕ (prims.Y × List Byte)) => i.isRight = true)
          (idealSign vp prims tbl q.1 (idealPk vp prims tbl pkSeed) R,
            s ++ [(q.1, idealSign vp prims tbl q.1 (idealPk vp prims tbl pkSeed) R)]) 0
      simpa [retOracle, msgSignC] using key
    · intro t ht
      simp at ht
  have key := isQueryBoundP_bind
    (isQueryBoundP_liftM_isRight (hs := (prims.Y × List Byte) →ₒ prims.Y) pkSeedDist)
    fun pkSeed _ => isQueryBoundP_bind
      (isQueryBoundP_liftM_isRight (hs := (prims.Y × List Byte) →ₒ prims.Y)
        (sampleTable vp prims)) fun tbl _ =>
      isQueryBoundP_bind (m := 0) (hrun pkSeed tbl) fun z _ =>
        isQueryBoundP_pure (fun (i : ℕ ⊕ (prims.Y × List Byte)) => i.isRight = true)
          (sufC (idealPk vp prims tbl pkSeed) z.1 z.2) 0
  simp only [Nat.zero_add, Nat.add_zero] at key
  exact key

/-! ## The ITSR adversary -/

/-- **ITSR targets of `bItsrC B`**: one per signing query. -/
theorem bItsrC_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bItsrC pkSeedDist B).main (fun i => i.isRight = true) qs := by
  have key : ∀ (pkSeed : prims.PkSeed) (tbl : SecretTable vp prims),
      IsQueryBoundP (runForgerLogC B (idealPk vp prims tbl pkSeed)
        (itsrRandomizer pkSeed (idealPk vp prims tbl pkSeed).pkRoot)
        (fun m R => pure (idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R)))
        (fun i => i.isRight = true) qs := by
    intro pkSeed tbl
    refine IsQueryBoundP.simulateQ_run_add_inr_of_step (fun t => by simp) (hB _)
      (fun t s => ?_) (fun q _ s => logSignOracle_bound (optRand := fun _ => pure q.2) pkSeed
        (idealPk vp prims tbl pkSeed).pkRoot (idealPk vp prims tbl pkSeed)
        (fun m R => idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R) q.1 s)
      (fun t ht => absurd rfl ht) []
    simp
    exact isQueryBoundP_liftM_isRight (hs := KeyedHash.ITSRTargetSpec (ItsrIn prims) prims.Y)
      (liftM (unifSpec.query t) : ProbComp _)
  exact bound_aux pkSeedDist (sampleTable vp prims)
    (fun pkSeed tbl => runForgerLogC B (idealPk vp prims tbl pkSeed)
      (itsrRandomizer pkSeed (idealPk vp prims tbl pkSeed).pkRoot)
      (fun m R => pure (idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R)))
    (fun pkSeed tbl c => (c.1.2.randomness,
      (pkSeed, (idealPk vp prims tbl pkSeed).pkRoot, c.1.1))) qs key

/-! ## The OpenPRE adversary -/

/-- `pick` of `bOpenPreC B` makes no collection query. -/
theorem bOpenPreC_pick_queryBound (B : CForger vp prims) :
    IsQueryBoundP (bOpenPreC pkSeedDist B).pick (fun i => i.isRight = true) 0 :=
  isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftM_isRight _)
    (fun _ _ => isQueryBoundP_pure _ _ _)

/-- **Opening queries of `bOpenPreC B`**: at most `qs·k` (one per FORS tree per signature). -/
theorem bOpenPreC_find_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (st : (bOpenPreC pkSeedDist B).State) (pkSeed : prims.PkSeed) (ys : List prims.Y) :
    IsQueryBoundP ((bOpenPreC pkSeedDist B).find st pkSeed ys) (fun i => i.isRight = true)
      (qs * vp.params.k) := by
  show IsQueryBoundP (runForgerLogC B (idealPk vp prims st pkSeed) lazyRandomizerLift
      (openSign (idealPk vp prims st pkSeed) st ys) >>= fun z =>
        pure (openPreAnswer (idealPk vp prims st pkSeed) ys z.2 z.1.1 z.1.2)) _ _
  have key : IsQueryBoundP (runForgerLogC B (idealPk vp prims st pkSeed) lazyRandomizerLift
      (openSign (idealPk vp prims st pkSeed) st ys)) (fun i => i.isRight = true)
      (qs * vp.params.k) := by
    unfold runForgerLogC
    refine IsQueryBoundP.simulateQ_run_of_step_le (hB _) (fun t ht s => ?_) (fun t ht s => ?_) []
    · cases t with
      | inl n => simp at ht
      | inr q =>
        exact Lazy.logSignOracle_bound_of (optRand := fun _ => pure q.2)
          (idealPk vp prims st pkSeed) lazyRandomizerLift
          (openSign (idealPk vp prims st pkSeed) st ys) vp.params.k
          (fun log m a => isQueryBoundP_liftM_isRight (lazyRandomizer log m a))
          (fun m R => (Lazy.openSign_bound _ st ys m R).isQueryBoundP) q.1 s
    · cases t with
      | inl n =>
        simp
        exact isQueryBoundP_liftM_isRight (liftM (unifSpec.query n) : ProbComp _)
      | inr m => simp at ht
  have h := isQueryBoundP_bind (m := 0) key
    (fun z _ => isQueryBoundP_pure (fun (i : ℕ ⊕ ℕ) => i.isRight = true)
      (openPreAnswer (idealPk vp prims st pkSeed) ys z.2 z.1.1 z.1.2) 0)
  simpa using h

/-! ## Forger-independent first phases -/

variable [Fintype prims.Y]

attribute [local irreducible] arityTargets tcrTargets

set_option linter.constructorNameAsVariable false in
/-- The tight cap of the class game is attained by `bTcrArCT n B` in every run. -/
theorem bTcrArCT_targets_eq_cap (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArCT pkSeedDist n B).choose).run ([], [])),
      z.2.1.length = arityTargets vp n := by
  intro z hz
  have hrun := TightCaps.run_recap_eq (thashArityProblem vp prims pkSeedDist n)
    (arityTargets vp n) (arityTargets_le_tcrTargets vp n) pk (bTcrArC pkSeedDist n B).choose
    ([], []) (fun z hz => (bTcrArC_targets_eq hS n B pk z hz).le)
  erw [hrun] at hz
  exact bTcrArC_targets_eq hS n B pk z hz

/-- `bWotsC B` (the `choose` phase of `bWots`) requests every WOTS+ instance at most once. -/
theorem bWotsC_choose_signed (B : CForger vp prims) (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (WotsGame.oracles 0 (wotsInsts vp) pk)
        (bWotsC (pkSeedDist := pkSeedDist) B).choose).run ([] : List (WotsGame.Entry prims))),
      (z.2.map (·.1)).Nodup ∧ ∀ a ∈ z.2.map (·.1), a ∈ wotsInsts vp :=
  Lazy.bWotsWith_choose_signed (sampleTable vp prims) (dummyForger (pkSeedDist := pkSeedDist)) pk

/-! ## The bundle -/

variable (pkSeedDist) in
/-- **Resources of every adversary of the chosen-`addrnd` final bound** (`boundFinalC`), for a
forger `B` with at most `qs` signing queries and the counts `c` (`counts vp qs`; at SHA2-128s
`counts128s qs`). -/
structure FinalResourcesC (B : CForger vp prims) (qs : ℕ) (c : Counts) : Prop where
  prf : IsQueryBoundP (bPrfCC pkSeedDist B) (fun i => i.isRight = true) c.secretReads
  msg : IsQueryBoundP (bPrfMsgC pkSeedDist B) (fun i => i.isRight = true) qs
  itsr : IsQueryBoundP (bItsrC pkSeedDist B).main (fun i => i.isRight = true) qs
  open_commit : (forsLeafKeys vp prims).Nodup ∧ (forsLeafKeys vp prims).length = c.forsLeaves
  open_pick : IsQueryBoundP (bOpenPreC pkSeedDist B).pick (fun i => i.isRight = true) 0
  open_find : ∀ st pkSeed ys, IsQueryBoundP ((bOpenPreC pkSeedDist B).find st pkSeed ys)
    (fun i => i.isRight = true) c.openings
  dspr_targets : ∀ (B' : ForsOpenPreAdv vp prims pkSeedDist) pk, ∀ z ∈ support ((simulateQ
      (SM_DT_DSPR_SourceFinalValidity.oracles (forsDsprProblem vp prims pkSeedDist) pk)
      (toDspr B').choose).run .initial), z.2.challenges.length ≤ c.forsLeaves
  tcrF_targets : ∀ (B' : ForsOpenPreAdv vp prims pkSeedDist) pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_SourceFinalValidity.oracles (forsTcrProblem vp prims pkSeedDist) pk)
      (toTcr B').choose).run .initial), z.2.challenges.length ≤ c.forsLeaves
  tcr_choose : ∀ pk, (simulateQ (SM_DT_TCR_oracles (tcrProblem vp prims pkSeedDist) pk)
      (bTcrC pkSeedDist B).choose).run ([], []) =
    (fun tbl => (tbl, (honestCalls tbl pk, []))) <$> sampleTable vp prims
  tcr_targets : ∀ (tbl : SecretTable vp prims) (pk : prims.PkSeed),
    ((honestCalls tbl pk).map (·.1)).Nodup ∧ (honestCalls tbl pk).length = c.thashTargets
  class_targets : ∀ n pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
      (bTcrArCT pkSeedDist n B).choose).run ([], [])), z.2.1.length = arityTargets vp n
  wots_signed : ∀ pk, ∀ z ∈ support ((simulateQ (WotsGame.oracles 0 (wotsInsts vp) pk)
      (bWotsC (pkSeedDist := pkSeedDist) B).choose).run ([] : List (WotsGame.Entry prims))),
    (z.2.map (·.1)).Nodup ∧ ∀ a ∈ z.2.map (·.1), a ∈ wotsInsts vp
  ud : ∀ (W : WotsGame.Adversary prims) world pk, ∀ z ∈ support ((simulateQ
      (SM_DT_UD_oracles world (wotsUdProblem vp prims pkSeedDist) pk)
      (rUd pkSeedDist W).pick).run ([], [])), z.2.1.length ≤ c.wotsChains
  pre : ∀ (W : WotsGame.Adversary prims) pk, ∀ z ∈ support ((simulateQ
      (SM_DT_PRE_oracles (wotsPreProblem vp prims pkSeedDist) pk)
      (rPre pkSeedDist W).choose).run ([], [])), z.2.1.length ≤ c.wotsChains
  tcrW : ∀ (W : WotsGame.Adversary prims) pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_oracles (wotsTcrProblem vp prims pkSeedDist) pk)
      (rTcr pkSeedDist W).choose).run ([], [])), z.2.1.length ≤ c.wotsSteps

/-- **The resource theorem, chosen `addrnd`.**  Every count of `FinalResourcesC` holds with the
closed forms `counts vp qs`, for every chosen-`addrnd` forger with at most `qs` signing
queries. -/
theorem final_resources_chosenRand (hS : Structural vp prims) (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    FinalResourcesC pkSeedDist B qs (counts vp qs) := by
  obtain ⟨e1, -, e3, e4, e5, -, e7, e8, -⟩ := counts_eq vp qs
  generalize counts vp qs = c at e1 e3 e4 e5 e7 e8 ⊢
  refine
    { prf := e1 ▸ bPrfCC_queryBound B qs hB
      msg := bPrfMsgC_queryBound B qs hB
      itsr := bItsrC_queryBound B qs hB
      open_commit := e4 ▸ forsLeafKeys_nodup_length hS
      open_pick := bOpenPreC_pick_queryBound B
      open_find := fun st pkSeed ys => e3 ▸ bOpenPreC_find_queryBound B qs hB st pkSeed ys
      dspr_targets := ?_
      tcrF_targets := ?_
      tcr_choose := fun pk => bTcrC_choose_run hS B pk
      tcr_targets := fun tbl pk => e5 ▸ Lazy.bTcrS_targets hS tbl pk
      class_targets := fun n pk z hz => bTcrArCT_targets_eq_cap hS n B pk z hz
      wots_signed := fun pk => bWotsC_choose_signed B pk
      ud := fun W world pk z hz =>
        e7 ▸ (Resources.rUd_challenges_le pkSeedDist hS world W pk z hz).2
      pre := fun W pk z hz =>
        e7 ▸ (Resources.rPre_challenges_le pkSeedDist hS W pk z hz).2.2
      tcrW := fun W pk z hz =>
        e8 ▸ (Resources.rTcr_targets_le pkSeedDist hS W pk z hz).2.2 }
  · intro B' pk z hz
    rw [e4]
    have h := toDspr_targets B' pk z hz
    exact h.elim fun _ h' => h'.2.2.1
  · intro B' pk z hz
    rw [e4]
    have h := toTcr_targets B' pk z hz
    exact h.elim fun _ h' => h'.2.2.1

/-- **Bound and resources together**, for a chosen-`addrnd` forger with at most `qs` signing
queries. -/
theorem slhdsa_suf_cma_chosenRand_final_resources (hS : Structural vp prims)
    (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    sufAdvC pkSeedDist B ≤ boundFinalC pkSeedDist B ∧
      FinalResourcesC pkSeedDist B qs (counts vp qs) :=
  ⟨slhdsa_suf_cma_chosenRand_final hS B, final_resources_chosenRand hS B qs hB⟩

/-- **SLH-DSA-SHA2-128s**: the counts at 128s (`counts128s qs`: `17920 + qs·182784` function
queries, `14·qs` openings, …). -/
theorem final_resources_chosenRand_128s (pkSeedDist : ProbComp Link.prims.PkSeed)
    (B : CForger Link.vp Link.prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    FinalResourcesC pkSeedDist B qs (counts128s qs) :=
  counts_128s qs ▸ final_resources_chosenRand structural_128s B qs hB

end ChosenRand

end Reduction
