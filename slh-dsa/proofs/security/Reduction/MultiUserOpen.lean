import Reduction.MultiUserColl
import Reduction.OpenPRE

/-!
# The multi-user FORS open-preimage branch

`bOpenPreMU n A` is one adversary against `n`-instance SM-DT-OpenPRE on `F` (`openPreN`,
`MultiUserProblems.lean`) for all `n` users. It is `bOpenPre` (`OpenPRE.lean`) run once per user
inside one game:

* `pick` (seeds hidden) draws every user's table and commits to the tweaks of every user's FORS
  leaves, tagged with the user's index: user `j`'s leaves are the targets `j·L, …, j·L + L − 1`,
  with `L = openPreTargets`.
* `find` (seeds and images revealed) runs the multi-user forger. A signing query of user `j` is
  answered as in `bOpenPre`, from user `j`'s leaf images and openings shifted by `j·L`. The
  answer is `bOpenPre`'s answer for the forged user, shifted by `j·L`.

`open_mu`: `Pr[g2MUW n A (atUser evOpen)] ≤ Adv^{n-OpenPRE}(bOpenPreMU n A)`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims pkSeedDist) in
/-- `n`-instance SM-DT-OpenPRE on `F`, cap `n · openPreTargets`. -/
abbrev openPreMU (n : ℕ) := openPreN (forsOpenPreProblem vp prims pkSeedDist) n

/-! ## The adversary -/

section Adv

variable (n : ℕ)

variable (vp prims) in
/-- The committed tweaks: every user's FORS leaves, tagged with the user, user-major. -/
def muKeys : List (Fin n × prims.AdrsKey) :=
  (List.finRange n).flatMap fun i => (forsLeafKeys vp prims).map fun t => (i, t)

/-- `openSign` with the opening indices shifted by `off`. -/
def openSignAt (off : ℕ) (pk : PublicKeyCore prims.core) (tbl : SecretTable vp prims)
    (ys : List prims.Y) (m : List Byte) (R : prims.Y) :
    OracleComp (openSpecY prims) (GeneralScheme.SignatureCore vp prims.core) := do
  let forsSig ← (Vector.ofFnM fun i : Fin vp.params.k => do
    let x ← ((openSpecY prims).query (Sum.inr (off + leafTarget vp prims
        (forsNodeAdrs (digestParts pk R m).forsAdrs 0 (leafIndex (digestParts pk R m) i)))) :
      OracleComp (openSpecY prims) prims.Y)
    pure (⟨x, ((forsSigFromImages (vp := vp) pk.pkSeed ys (digestParts pk R m).md.toList
      (digestParts pk R m).forsAdrs)[i.val]).auth⟩ : ForsTreeSigCore vp.params prims.core) :
    OracleComp (openSpecY prims) (ForsSigCore vp.params prims.core))
  return ⟨R, forsSig, opHt tbl pk.pkSeed
    (forsPkFromSig prims forsSig (digestParts pk R m).md.toList pk.pkSeed
      (digestParts pk R m).forsAdrs) (digestParts pk R m)⟩

/-- A `ProbComp` state transformer run inside the `find` phase. -/
noncomputable def liftS {σ α : Type} (x : StateT σ ProbComp α) :
    StateT σ (OracleComp (openSpecY prims)) α :=
  StateT.mk fun c => (liftM (x.run c) : OracleComp (openSpecY prims) (α × σ))

variable (optRand) in
/-- The answer of `bOpenPreMU` to the signing request `(j, M)`: `sigR` with user `j`'s signature
built by `openSignAt (j·L)` from user `j`'s images. -/
noncomputable def sigO (users : Users vp prims) (ys : List prims.Y) (im : ℕ × List Byte) :
    StateT (MsgCache prims n) (OracleComp (openSpecY prims))
      (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match users[im.1]? with
  | some u => some <$> (do
      let addrnd ← liftS (monadLift (optRand (pkOfT vp prims u)) :
        StateT (MsgCache prims n) ProbComp prims.Y)
      let R ← liftS (randR n im.1 (addrnd, im.2))
      (monadLift (openSignAt (im.1 * openPreTargets vp) (pkOfT vp prims u) u.2
        (ys.drop (im.1 * openPreTargets vp)) im.2 R) :
        StateT (MsgCache prims n) (OracleComp (openSpecY prims)) _))
  | none => pure none

variable (optRand) in
/-- The handler `bOpenPreMU` runs the multi-user forger against. -/
noncomputable def impB (users : Users vp prims) (ys : List prims.Y) :
    QueryImpl (unifSpec + ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core)))
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (openSpecY prims))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (openSpecY prims))).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (openSpecY prims))) +
    QueryImpl.mk (spec := (ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))
      (m := StateT (MULog vp prims × MsgCache prims n) (OracleComp (openSpecY prims))) fun im =>
        StateT.mk fun st : MULog vp prims × MsgCache prims n =>
          (sigO optRand n users ys im).run st.2 >>= fun r =>
          pure (r.1, (st.1 ++ [(⟨im, r.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], r.2))

/-- The answer extracted from a multi-user forgery: `bOpenPre`'s answer for the forged user,
shifted to that user's block of targets. -/
def openOutMU (users : Users vp prims) (ys : List prims.Y) (z : MUOut vp prims) :
    ℕ × prims.Y :=
  match users[z.1.1.1]?, z.1.2 with
  | some u, some s =>
      let a := openPreAnswer (pkOfT vp prims u) (ys.drop (z.1.1.1 * openPreTargets vp))
        (userLog z.1.1.1 z.2) z.1.1.2 s
      (z.1.1.1 * openPreTargets vp + a.1, a.2)
  | _, _ => (0, default)

/-- **The multi-user OpenPRE adversary.** -/
noncomputable def bOpenPreMU (A : MUForger vp prims optRand pkSeedDist n) :
    Adversary (openPreMU vp prims pkSeedDist n) where
  State := List (SecretTable vp prims)
  pick := do
    let tbls ← (liftM (genList (sampleTable vp prims) n) :
      OracleComp (unifSpec + SourceFinalValidity.collectionSpec
        (openPreMU vp prims pkSeedDist n).thColl) (List (SecretTable vp prims)))
    return (tbls, muKeys vp prims n)
  find := fun tbls ss ys => do
    let users := List.zipWith Prod.mk ss tbls
    let z ← (simulateQ (impB optRand n users ys) (A.main (users.map (pkOfT vp prims)))).run
      ([], ∅)
    pure (openOutMU users ys (z.1, z.2.1))

end Adv

/-! ## Simulation: `bOpenPreMU` inside the game is `G2` for `n` users -/

section Sim

variable (n : ℕ)

/-- The opening oracle reads only the preimages, so the tweaks may be relabelled. -/
theorem findOracles_relabel {τ : Type} (f : τ → prims.AdrsKey) (ch : List (τ × prims.Y)) :
    findOracles ch = findOracles (ch.map fun p => (f p.1, p.2)) := by
  unfold findOracles openOracle
  congr 1
  ext j : 1
  simp [List.getElem?_map, Option.map_map]
  rfl

/-- The opened indices of the `find` phase after the signing answer `σ` to `im`. -/
def entryOpened (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte)
    (σ : Option (GeneralScheme.SignatureCore vp prims.core)) : List ℕ :=
  match pks[im.1]?, σ with
  | some pk, some s => (openIdx pk im.2 s.randomness).map (im.1 * openPreTargets vp + ·)
  | _, _ => []

/-- The opening-oracle state as a function of the multi-user transcript. -/
def openedMU (pks : List (PublicKeyCore prims.core)) (log : MULog vp prims) : List ℕ :=
  log.flatMap fun e => entryOpened pks e.1 e.2

theorem openedMU_append (pks : List (PublicKeyCore prims.core)) (log : MULog vp prims)
    (im : ℕ × List Byte) (σ : Option (GeneralScheme.SignatureCore vp prims.core)) :
    openedMU pks (log ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
      Option (GeneralScheme.SignatureCore vp prims.core))]) =
      openedMU pks log ++ entryOpened pks im σ := by
  simp [openedMU]

/-- `SimHyp` with the opening indices shifted by `off`. -/
structure SimHypAt (off : ℕ) (pk : PublicKeyCore prims.core) (tbl T : SecretTable vp prims)
    (ys : List prims.Y) (targets : List (prims.AdrsKey × prims.Y)) : Prop where
  bounds : CanonicalAddressBounds vp.params
  wots : WotsAgree (m := Id) (fun a => secretOf vp prims tbl a) (fun a => secretOf vp prims T a)
  opens : ∀ leaf ∈ forsLeafAddresses vp,
    openAns targets (off + leafTarget vp prims leaf) = secretOf vp prims T (skOf leaf)
  imgs : ∀ leaf ∈ forsLeafAddresses vp,
    leafImage (vp := vp) ys leaf = prims.F pk.pkSeed leaf (secretOf vp prims T (skOf leaf))

theorem openSignAt_run {off : ℕ} {pk : PublicKeyCore prims.core} {tbl T : SecretTable vp prims}
    {ys : List prims.Y} {targets : List (prims.AdrsKey × prims.Y)}
    (H : SimHypAt off pk tbl T ys targets) (m : List Byte) (R : prims.Y) (opened : List ℕ) :
    (simulateQ (findOracles targets) (openSignAt off pk tbl ys m R)).run opened =
      pure (idealSign vp prims T m pk R, opened ++ (openIdx pk m R).map (off + ·)) := by
  unfold openSignAt
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [op_ofFnM_open targets]
  simp only [pure_bind]
  have hV : (Vector.ofFn fun i : Fin vp.params.k =>
      (⟨openAns targets (off + leafTarget vp prims
          (forsNodeAdrs (digestParts pk R m).forsAdrs 0 (leafIndex (digestParts pk R m) i))),
        ((forsSigFromImages (vp := vp) pk.pkSeed ys (digestParts pk R m).md.toList
          (digestParts pk R m).forsAdrs)[i.val]).auth⟩ : ForsTreeSigCore vp.params prims.core)) =
      opFors T pk.pkSeed (digestParts pk R m).md.toList (digestParts pk R m).forsAdrs := by
    ext i hi
    rw [Vector.getElem_ofFn]
    refine op_forsTreeSig_ext _ _ ?_ ?_
    · rw [opFors_sk _ _ _ _ _ hi]
      exact H.opens _ (op_leaf_mem _ _ (op_leafIndex_lt (digestParts pk R m) ⟨i, hi⟩))
    · exact op_auth T pk m R ys H.imgs ⟨i, hi⟩
  rw [hV, op_idealSign_eq]
  have hht : ∀ m0, opHt tbl pk.pkSeed m0 (digestParts pk R m) =
      opHt T pk.pkSeed m0 (digestParts pk R m) := fun m0 =>
    op_signWithSecret_congr (m := Id) H.bounds prims.core (fun a x => prims.F pk.pkSeed a x)
      (fun a xs => prims.Tl pk.pkSeed a xs) (fun a l r => prims.H pk.pkSeed a l r)
      (fun a => secretOf vp prims tbl a) (fun a => secretOf vp prims T a) H.wots m0 _
  rw [hht]
  simp [openIdx, List.map_map, Function.comp_def]

/-- What the simulation needs of the two user lists: the same seeds and public keys, and
`SimHypAt` for each user at its block. -/
def UsersHyp (users users' : Users vp prims) (ys : List prims.Y)
    (targets : List (prims.AdrsKey × prims.Y)) : Prop :=
  users'.length = users.length ∧ ∀ (j : ℕ) (hj : j < users.length) (hj' : j < users'.length),
    users'[j].1 = users[j].1 ∧ pkOfT vp prims users'[j] = pkOfT vp prims users[j] ∧
      SimHypAt (j * openPreTargets vp) (pkOfT vp prims users[j]) users[j].2 users'[j].2
        (ys.drop (j * openPreTargets vp)) targets

theorem liftS_run {σ α : Type} (targets : List (prims.AdrsKey × prims.Y))
    (x : StateT σ ProbComp α) (c : σ) (opened : List ℕ) :
    (simulateQ (findOracles targets) ((liftS (prims := prims) x).run c)).run opened =
      (fun a => (a, opened)) <$> x.run c :=
  op_find_liftM_run targets (x.run c) opened

theorem sigO_run {users users' : Users vp prims} {ys : List prims.Y}
    {targets : List (prims.AdrsKey × prims.Y)} (H : UsersHyp users users' ys targets)
    (im : ℕ × List Byte) (c : MsgCache prims n) (o : List ℕ) :
    (simulateQ (findOracles targets) ((sigO optRand n users ys im).run c)).run o =
      (fun r => (r, o ++ entryOpened (users.map (pkOfT vp prims)) im r.1)) <$>
        (sigR optRand n users' im).run c := by
  rcases lt_or_ge im.1 users.length with hj | hj
  · have hj' : im.1 < users'.length := H.1 ▸ hj
    obtain ⟨h1, h2, HS⟩ := H.2 im.1 hj hj'
    have hu : users[im.1]? = some users[im.1] := List.getElem?_eq_getElem hj
    have hu' : users'[im.1]? = some users'[im.1] := List.getElem?_eq_getElem hj'
    unfold sigO sigR
    rw [hu, hu']
    simp only [StateT.run_map, StateT.run_bind, simulateQ_map, simulateQ_bind, StateT.run_bind]
    rw [liftS_run, h2]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun a => ?_
    rw [liftS_run]
    simp only [bind_map_left]
    refine bind_congr fun b => ?_
    simp only [StateT.run_monadLift, StateT.run_pure, map_pure]
    rw [simulateQ_bind, StateT.run_bind]
    erw [openSignAt_run HS]
    have hpk : (users.map (pkOfT vp prims))[im.1]? = some (pkOfT vp prims users[im.1]) := by
      simp [hu]
    simp [entryOpened, hpk, op_idealSign_eq]
  · have hn : users[im.1]? = none := List.getElem?_eq_none hj
    have hn' : users'[im.1]? = none := List.getElem?_eq_none (H.1 ▸ hj)
    unfold sigO sigR
    rw [hn, hn']
    simp [entryOpened, hn]

theorem sim_step {users users' : Users vp prims} {ys : List prims.Y}
    {targets : List (prims.AdrsKey × prims.Y)} (H : UsersHyp users users' ys targets)
    (t : ℕ ⊕ (ℕ × List Byte)) (st : MULog vp prims × MsgCache prims n) :
    (simulateQ (findOracles targets) ((impB optRand n users ys t).run st)).run
        (openedMU (users.map (pkOfT vp prims)) st.1) =
      (fun z => (z, openedMU (users.map (pkOfT vp prims)) z.2.1)) <$>
        (g2Impl optRand n users' t).run st := by
  rcases t with k | im
  · have h := op_find_liftM_run (prims := prims) targets
      (liftM (unifSpec.query k) : ProbComp _) (openedMU (users.map (pkOfT vp prims)) st.1)
    unfold impB g2Impl
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
      QueryImpl.liftTarget_apply_run]
    rw [simulateQ_map, StateT.run_map]
    erw [h]
    simp [Functor.map_map]
  · unfold impB g2Impl
    erw [QueryImpl.add_apply_inr, QueryImpl.add_apply_inr]
    simp only [StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    rw [sigO_run n H]
    simp only [bind_map_left, map_bind, map_pure]
    refine bind_congr fun r => ?_
    rw [openedMU_append]

theorem sim_run {users users' : Users vp prims} {ys : List prims.Y}
    {targets : List (prims.AdrsKey × prims.Y)} (H : UsersHyp users users' ys targets) {α : Type}
    (oa : OracleComp (unifSpec +
      ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))) α)
    (st : MULog vp prims × MsgCache prims n) :
    (simulateQ (findOracles targets) ((simulateQ (impB optRand n users ys) oa).run st)).run
        (openedMU (users.map (pkOfT vp prims)) st.1) =
      (fun z => (z, openedMU (users.map (pkOfT vp prims)) z.2.1)) <$>
        (simulateQ (g2Impl optRand n users') oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [sim_step n H]
    simp only [bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2

end Sim

/-! ## Blocks of targets -/

section Index

theorem getElem?_flatMap_block {α β : Type} (f : α → List β) (L : ℕ)
    (hf : ∀ a, (f a).length = L) : ∀ (l : List α) (j k : ℕ), k < L →
      (l.flatMap f)[j * L + k]? = l[j]?.bind fun a => (f a)[k]?
  | [], j, k, _ => by simp
  | a :: l, 0, k, hk => by
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rw [hf]; exact hk)]
      simp
  | a :: l, j + 1, k, hk => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith), hf]
      rw [show (j + 1) * L + k - L = j * L + k by rw [Nat.succ_mul]; omega]
      rw [getElem?_flatMap_block f L hf l j k hk]
      simp

theorem length_flatMap_block {α β : Type} (f : α → List β) (L : ℕ)
    (hf : ∀ a, (f a).length = L) : ∀ l : List α, (l.flatMap f).length = l.length * L
  | [] => by simp
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, hf, length_flatMap_block f L hf l,
        List.length_cons, Nat.succ_mul]
      omega

theorem forsLeafKeys_length : (forsLeafKeys vp prims).length = openPreTargets vp := by
  simp [forsLeafKeys, openPreTargets]

theorem muKeys_length (n : ℕ) : (muKeys vp prims n).length = n * openPreTargets vp := by
  unfold muKeys
  rw [length_flatMap_block _ (openPreTargets vp) (fun i => by simp [forsLeafKeys_length]),
    List.length_finRange]

theorem muKeys_getElem? (n : ℕ) (j : Fin n) (k : ℕ) (hk : k < openPreTargets vp) :
    (muKeys vp prims n)[j.val * openPreTargets vp + k]? =
      some (j, (forsLeafKeys vp prims)[k]'(by rw [forsLeafKeys_length]; exact hk)) := by
  unfold muKeys
  rw [getElem?_flatMap_block _ (openPreTargets vp) (fun i => by simp [forsLeafKeys_length])
    _ _ _ hk]
  rw [List.getElem?_eq_getElem (by simp)]
  simp [hk, forsLeafKeys_length]

theorem muKeys_nodup (hS : Structural vp prims) (n : ℕ) : (muKeys vp prims n).Nodup := by
  unfold muKeys
  refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · exact (forsLeafKeys_nodup_length hS).1.map fun a b h => by simpa using h
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact hij (congrArg Prod.fst hb).symm

/-- Every leaf's target index is below `L`. -/
theorem leafTarget_lt (leaf : Adrs) (h : leaf ∈ forsLeafAddresses vp) :
    leafTarget vp prims leaf < openPreTargets vp := by
  unfold leafTarget
  rw [← forsLeafKeys_length (prims := prims)]
  exact List.idxOf_lt_length_of_mem (List.mem_map_of_mem h)

/-- Index arithmetic for blocks of length `L`. -/
theorem block_inj {L i j a b : ℕ} (ha : a < L) (hb : b < L) (h : i * L + a = j * L + b) :
    i = j ∧ a = b := by
  have hi : (i * L + a) / L = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hj : (j * L + b) / L = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hij : i = j := by rw [← hi, ← hj, h]
  subst hij
  exact ⟨rfl, by omega⟩

end Index

/-! ## The embedded tables -/

section Hyp

variable (vp) in
/-- Every user's table with its FORS secrets replaced by its block of challenge preimages. -/
def updAll : List (SecretTable vp prims) → List prims.Y → List (SecretTable vp prims)
  | [], _ => []
  | t :: ts, xs => Tables.updateList t (forsSkIdx vp) (xs.take (openPreTargets vp)) ::
      updAll ts (xs.drop (openPreTargets vp))

/-- User `j`'s block of the challenge preimages. -/
def blk (xs : List prims.Y) (j : ℕ) : List prims.Y :=
  (xs.drop (j * openPreTargets vp)).take (openPreTargets vp)

theorem updAll_length : ∀ (tbls : List (SecretTable vp prims)) (xs : List prims.Y),
    (updAll vp tbls xs).length = tbls.length
  | [], _ => rfl
  | _ :: ts, xs => by simp [updAll, updAll_length ts]

theorem updAll_getElem : ∀ (tbls : List (SecretTable vp prims)) (xs : List prims.Y) (j : ℕ)
    (hj : j < tbls.length) (hj' : j < (updAll vp tbls xs).length),
    (updAll vp tbls xs)[j] = Tables.updateList tbls[j] (forsSkIdx vp) (blk (vp := vp) xs j)
  | [], _, j, hj, _ => absurd hj (by simp)
  | t :: ts, xs, 0, _, _ => by simp [updAll, blk]
  | t :: ts, xs, j + 1, hj, hj' => by
      simp only [updAll, List.getElem_cons_succ]
      rw [updAll_getElem ts _ j (by simpa using hj)]
      congr 1
      simp only [blk, List.drop_drop]
      congr 2
      rw [Nat.succ_mul]
      omega

theorem blk_length (xs : List prims.Y) (n j : ℕ) (hxs : xs.length = n * openPreTargets vp)
    (hj : j < n) : (blk (vp := vp) xs j).length = openPreTargets vp := by
  unfold blk
  rw [List.length_take, List.length_drop, hxs]
  have : (j + 1) * openPreTargets vp ≤ n * openPreTargets vp := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at this
  omega

theorem blk_getElem (xs : List prims.Y) (j k : ℕ) (hk : k < (blk (vp := vp) xs j).length) :
    (blk (vp := vp) xs j)[k] = xs[j * openPreTargets vp + k]'(by
      unfold blk at hk; simp only [List.length_take, List.length_drop] at hk; omega) := by
  simp [blk]

end Hyp

section Hyp2

variable (n : ℕ)

variable (pkSeedDist) in
/-- The challenge images handed to `find`. -/
def ysOf (ss : List prims.PkSeed) (xs : List prims.Y) : List prims.Y :=
  List.zipWith (fun t x => (openPreMU vp prims pkSeedDist n).th.eval ss t x) (muKeys vp prims n) xs

variable (vp) in
/-- The challenges with the user tag dropped (the opening oracle reads only the preimages). -/
def tgtOf (xs : List prims.Y) : List (prims.AdrsKey × prims.Y) :=
  ((muKeys vp prims n).zip xs).map fun p => (p.1.2, p.2)

theorem openAns_block (xs : List prims.Y) (hxs : xs.length = n * openPreTargets vp) (j : ℕ)
    (hj : j < n) (k : ℕ) (hk : k < openPreTargets vp) :
    openAns (tgtOf vp n xs) (j * openPreTargets vp + k) =
      openAns ((forsLeafKeys vp prims).zip (blk (vp := vp) xs j)) k := by
  have hbl := blk_length (vp := vp) xs n j hxs hj
  have hlt : j * openPreTargets vp + k < xs.length := by
    rw [hxs]
    have : (j + 1) * openPreTargets vp ≤ n * openPreTargets vp := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  have hm := muKeys_getElem? (prims := prims) n ⟨j, hj⟩ k hk
  have hkb : k < (blk (vp := vp) xs j).length := by rw [hbl]; exact hk
  have hkf : k < (forsLeafKeys vp prims).length := by rw [forsLeafKeys_length]; exact hk
  unfold openAns tgtOf
  rw [List.getElem?_map, List.zip_eq_zipWith, List.zip_eq_zipWith, List.getElem?_zipWith,
    List.getElem?_zipWith, hm, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hkf,
    List.getElem?_eq_getElem hkb]
  simp [blk_getElem]

theorem ys_block (ss : List prims.PkSeed) (s : prims.PkSeed) (xs : List prims.Y)
    (hxs : xs.length = n * openPreTargets vp) (j : ℕ) (hj : j < n) (hs : ss[j]? = some s)
    (k : ℕ) (hk : k < openPreTargets vp) :
    ((ysOf pkSeedDist n ss xs).drop (j * openPreTargets vp)).getD k default =
      (imgsOf (vp := vp) s (blk (vp := vp) xs j)).getD k default := by
  have hbl := blk_length (vp := vp) xs n j hxs hj
  have hlt : j * openPreTargets vp + k < xs.length := by
    rw [hxs]
    have : (j + 1) * openPreTargets vp ≤ n * openPreTargets vp := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  have hm := muKeys_getElem? (prims := prims) n ⟨j, hj⟩ k hk
  have hkb : k < (blk (vp := vp) xs j).length := by rw [hbl]; exact hk
  have hkf : k < (forsLeafKeys vp prims).length := by rw [forsLeafKeys_length]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold ysOf imgsOf
  rw [List.getElem?_zipWith, List.getElem?_zipWith, hm, List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem hkf, List.getElem?_eq_getElem hkb]
  simp only [Option.getD_some]
  rw [blk_getElem]
  simp [openPreMU, openPreN, thN, forsOpenPreProblem, SM_DT_OpenPRE_SourceFinalValidity.Problem.standalone, fHash, hs]

theorem usersHyp (hS : Structural vp prims) (ss : List prims.PkSeed)
    (tbls : List (SecretTable vp prims)) (xs : List prims.Y) (hss : ss.length = n)
    (htb : tbls.length = n) (hxs : xs.length = n * openPreTargets vp) :
    UsersHyp (List.zipWith Prod.mk ss tbls) (List.zipWith Prod.mk ss (updAll vp tbls xs))
      (ysOf pkSeedDist n ss xs) (tgtOf vp n xs) := by
  refine ⟨by simp [updAll_length], fun j hj hj' => ?_⟩
  have hjn : j < n := by simp at hj; omega
  have hjs : j < ss.length := by omega
  have hjt : j < tbls.length := by omega
  have hju : j < (updAll vp tbls xs).length := by rw [updAll_length]; omega
  have hbl := blk_length (vp := vp) xs n j hxs hjn
  have hlen : (blk (vp := vp) xs j).length = (forsSkIdx vp).length := by
    rw [hbl, forsSkIdx_length, ← forsLeafKeys_length (prims := prims)]
    simp [forsLeafKeys]
  have H0 := op_simHyp hS tbls[j] (idealPk vp prims tbls[j] ss[j]) (blk (vp := vp) xs j) hlen
  have hT : (List.zipWith Prod.mk ss (updAll vp tbls xs))[j] =
      (ss[j], Tables.updateList tbls[j] (forsSkIdx vp) (blk (vp := vp) xs j)) := by
    simp [updAll_getElem tbls xs j hjt hju]
  have hU : (List.zipWith Prod.mk ss tbls)[j] = (ss[j], tbls[j]) := by simp
  rw [hT, hU]
  have hpk : pkOfT vp prims (ss[j], Tables.updateList tbls[j] (forsSkIdx vp) (blk (vp := vp) xs j)) =
      pkOfT vp prims (ss[j], tbls[j]) := by
    unfold pkOfT idealPk
    dsimp only
    rw [op_idealRoot_congr hS.bounds tbls[j] _ ss[j] H0.wots]
  refine ⟨rfl, hpk, H0.bounds, H0.wots, fun leaf hl => ?_, fun leaf hl => ?_⟩
  · rw [openAns_block n xs hxs j hjn _ (leafTarget_lt leaf hl)]
    exact H0.opens leaf hl
  · have h2 := H0.imgs leaf hl
    unfold leafImage at h2 ⊢
    rw [ys_block n ss ss[j] xs hxs j hjn (List.getElem?_eq_getElem hjs) _ (leafTarget_lt leaf hl)]
    exact h2

end Hyp2

/-! ## The experiment at `bOpenPreMU` -/

section Exp

variable (n : ℕ)

/-- The state after target sampling, as a function of the sampled inputs (`initSt` for any
tweak type). -/
def initStN {τ : Type} [DecidableEq τ] (k : ℕ) : List τ → List prims.Y →
    State τ prims.Y → State τ prims.Y
  | t :: ts, x :: xs, st => initStN k ts xs (st.recordTarget k Prod.fst (t, x))
  | [], _, st => st
  | _ :: _, [], st => st

theorem init_runN (ss : List prims.PkSeed) : ∀ (ts : List (Fin n × prims.AdrsKey))
    (st : State (Fin n × prims.AdrsKey) prims.Y),
    (initializeTargets (openPreMU vp prims pkSeedDist n) ss ts).run st =
      Tables.sampleList prims.Y ts.length >>= fun xs =>
        pure (List.zipWith (fun t x => (openPreMU vp prims pkSeedDist n).th.eval ss t x) ts xs,
          initStN (prims := prims) (n * openPreTargets vp) ts xs st)
  | [], st => by
      simp [initializeTargets, Tables.sampleList, initStN]
  | t :: ts, st => by
      simp only [initializeTargets, Tables.sampleList, List.length_cons, bind_assoc, pure_bind,
        StateT.run_bind]
      simp only [init_runN ss ts]
      simp [initStN, openPreMU, openPreN, forsOpenPreProblem,
        SM_DT_OpenPRE_SourceFinalValidity.Problem.standalone]

theorem initStN_spec {τ : Type} [DecidableEq τ] (k : ℕ) : ∀ (ts : List τ) (xs : List prims.Y)
    (st : State τ prims.Y), xs.length = ts.length →
    SourceFinalValidity.Invariant k Prod.fst st →
    (initStN k ts xs st).challenges = st.challenges ++ ts.zip xs ∧
      (initStN k ts xs st).collectionTweaks = st.collectionTweaks ∧
      SourceFinalValidity.Invariant k Prod.fst (initStN k ts xs st)
  | [], xs, st, _, hinv => by simp [initStN, hinv]
  | t :: ts, [], st, hlen, _ => by simp at hlen
  | t :: ts, x :: xs, st, hlen, hinv => by
      have ih := initStN_spec k ts xs (st.recordTarget k Prod.fst (t, x))
        (by simpa using hlen) (hinv.recordTarget k Prod.fst st (t, x))
      refine ⟨?_, ?_, ih.2.2⟩
      · rw [initStN, ih.1]
        simp [SourceFinalValidity.State.recordTarget]
      · rw [initStN, ih.2.1]
        rfl

theorem initStN_initial (hS : Structural vp prims) (xs : List prims.Y)
    (hlen : xs.length = (muKeys vp prims n).length) :
    initStN (n * openPreTargets vp) (muKeys vp prims n) xs .initial =
      ⟨(muKeys vp prims n).zip xs, [], true⟩ := by
  obtain ⟨h1, h2, h3⟩ := initStN_spec (n * openPreTargets vp) (muKeys vp prims n) xs .initial
    hlen (SourceFinalValidity.invariant_initial _ _)
  have hv : (initStN (n * openPreTargets vp) (muKeys vp prims n) xs .initial).valid = true := by
    rw [h3, SourceFinalValidity.validBool_eq_true_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      simp [SourceFinalValidity.State.initial, hlen, muKeys_length]
    · rw [h1]
      simp only [SourceFinalValidity.State.initial, List.nil_append]
      rw [List.map_fst_zip (by rw [hlen])]
      exact muKeys_nodup hS n
    · rw [h2]
      simp [SourceFinalValidity.State.initial]
  generalize initStN (n * openPreTargets vp) (muKeys vp prims n) xs .initial = st at h1 h2 hv
  cases st
  simp only [SourceFinalValidity.State.initial, List.nil_append] at h1 h2 hv
  simp [h1, h2, hv]

variable (pkSeedDist) in
/-- The final check of the experiment. -/
def expWinN (st : State (Fin n × prims.AdrsKey) prims.Y) (ss : List prims.PkSeed)
    (r : (ℕ × prims.Y) × List ℕ) : ProbComp Bool :=
  match st.challenges[r.1.1]? with
  | none => return false
  | some (t, x) =>
      return st.valid && decide (r.1.1 ∉ r.2) &&
        decide ((openPreMU vp prims pkSeedDist n).th.eval ss t r.1.2 =
          (openPreMU vp prims pkSeedDist n).th.eval ss t x)

theorem experimentN (A : MUForger vp prims optRand pkSeedDist n) :
    experiment (bOpenPreMU n A) = genList pkSeedDist n >>= fun ss =>
      genList (sampleTable vp prims) n >>= fun tbls =>
      Tables.sampleList prims.Y (muKeys vp prims n).length >>= fun xs =>
        (simulateQ (findOracles
            (initStN (n * openPreTargets vp) (muKeys vp prims n) xs .initial).challenges)
          ((bOpenPreMU n A).find tbls ss (List.zipWith
            (fun t x => (openPreMU vp prims pkSeedDist n).th.eval ss t x)
            (muKeys vp prims n) xs))).run [] >>=
        expWinN pkSeedDist n (initStN (n * openPreTargets vp) (muKeys vp prims n) xs .initial)
          ss := by
  unfold experiment
  show genList pkSeedDist n >>= _ = _
  refine bind_congr fun ss => ?_
  have hpick : (simulateQ (pickOracles (openPreMU vp prims pkSeedDist n) ss)
      (bOpenPreMU n A).pick).run .initial =
      genList (sampleTable vp prims) n >>= fun tbls =>
        pure ((tbls, muKeys vp prims n), .initial) := by
    simp [bOpenPreMU, pickOracles, QueryImpl.simulateQ_add_liftM_left]
  rw [hpick]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr (m := ProbComp) fun tbls => ?_
  refine (pure_bind _ _).trans ?_
  dsimp only
  rw [List.take_of_length_le (by
    rw [muKeys_length]; exact le_rfl)]
  rw [init_runN]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr (m := ProbComp) fun xs => ?_
  refine (pure_bind _ _).trans ?_
  refine bind_congr (m := ProbComp) fun r => ?_
  unfold expWinN
  dsimp only
  rcases (initStN (n * openPreTargets vp) (muKeys vp prims n) xs
    SourceFinalValidity.State.initial).challenges[r.1.1]? with _ | ⟨t, x⟩ <;> rfl

end Exp

/-! ## The deterministic core -/

section Win

variable (n : ℕ)

theorem openPreAnswer_congr (pk : PublicKeyCore prims.core) (ys1 ys2 : List prims.Y)
    (h : ∀ leaf ∈ forsLeafAddresses vp, leafImage (vp := vp) ys1 leaf = leafImage (vp := vp) ys2 leaf)
    (log : G2Log prims) (msg : List Byte) (sig : GeneralScheme.SignatureCore vp prims.core) :
    openPreAnswer pk ys1 log msg sig = openPreAnswer pk ys2 log msg sig := by
  unfold openPreAnswer
  dsimp only
  congr 1
  congr 1
  funext i
  rw [h _ (op_leaf_mem _ _ (op_leafIndex_lt _ i))]

theorem zip_block (xs : List prims.Y) (hxs : xs.length = n * openPreTargets vp) (j : ℕ)
    (hj : j < n) (k : ℕ) (hk : k < openPreTargets vp) :
    ((muKeys vp prims n).zip xs)[j * openPreTargets vp + k]? =
      (((forsLeafKeys vp prims).zip (blk (vp := vp) xs j))[k]?).map
        fun p => ((⟨j, hj⟩, p.1), p.2) := by
  have hbl := blk_length (vp := vp) xs n j hxs hj
  have hlt : j * openPreTargets vp + k < xs.length := by
    rw [hxs]
    have : (j + 1) * openPreTargets vp ≤ n * openPreTargets vp := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this
    omega
  have hm := muKeys_getElem? (prims := prims) n ⟨j, hj⟩ k hk
  have hkb : k < (blk (vp := vp) xs j).length := by rw [hbl]; exact hk
  have hkf : k < (forsLeafKeys vp prims).length := by rw [forsLeafKeys_length]; exact hk
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.getElem?_zipWith,
    List.getElem?_zipWith, hm, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hkf,
    List.getElem?_eq_getElem hkb]
  simp [blk_getElem]

theorem openIdx_lt (pk : PublicKeyCore prims.core) (m : List Byte) (R : prims.Y) (v : ℕ)
    (hv : v ∈ openIdx pk m R) : v < openPreTargets vp := by
  unfold openIdx at hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  exact leafTarget_lt _ (op_leaf_mem _ _ (op_leafIndex_lt _ i))

/-- **The deterministic core of the multi-user open-preimage branch.** -/
theorem open_wins (hS : Structural vp prims) (ss : List prims.PkSeed)
    (tbls : List (SecretTable vp prims)) (xs : List prims.Y) (hss : ss.length = n)
    (htb : tbls.length = n) (hxs : xs.length = n * openPreTargets vp) (z : MUOut vp prims)
    (h : atUser evOpen (List.zipWith Prod.mk ss (updAll vp tbls xs)) z = true) :
    ∃ t x, ((muKeys vp prims n).zip xs)[(openOutMU (List.zipWith Prod.mk ss tbls)
        (ysOf pkSeedDist n ss xs) z).1]? = some (t, x) ∧
      (openOutMU (List.zipWith Prod.mk ss tbls) (ysOf pkSeedDist n ss xs) z).1 ∉
        openedMU ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)) z.2 ∧
      (openPreMU vp prims pkSeedDist n).th.eval ss t
          (openOutMU (List.zipWith Prod.mk ss tbls) (ysOf pkSeedDist n ss xs) z).2 =
        (openPreMU vp prims pkSeedDist n).th.eval ss t x := by
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold atUser at h
  dsimp only at h
  have hU := usersHyp (pkSeedDist := pkSeedDist) n hS ss tbls xs hss htb hxs
  cases hu' : (List.zipWith Prod.mk ss (updAll vp tbls xs))[j]? with
  | none => rw [hu'] at h; simp at h
  | some u' =>
    cases σ with
    | none => rw [hu'] at h; simp at h
    | some sig =>
      rw [hu'] at h
      dsimp only at h
      have hj' : j < (List.zipWith Prod.mk ss (updAll vp tbls xs)).length :=
        (List.getElem?_eq_some_iff.1 hu').1
      have hj : j < (List.zipWith Prod.mk ss tbls).length := by
        simp [updAll_length] at hj' ⊢; omega
      have hjn : j < n := by simp at hj; omega
      have hjs : j < ss.length := by omega
      have hjt : j < tbls.length := by omega
      have hju : j < (updAll vp tbls xs).length := by rw [updAll_length]; omega
      obtain ⟨-, hpk, HS⟩ := hU.2 j hj hj'
      have hu'e : u' = (List.zipWith Prod.mk ss (updAll vp tbls xs))[j] :=
        (Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans hu')).symm
      subst hu'e
      have hT : (List.zipWith Prod.mk ss (updAll vp tbls xs))[j] =
          (ss[j], Tables.updateList tbls[j] (forsSkIdx vp) (blk (vp := vp) xs j)) := by
        simp [updAll_getElem tbls xs j hjt hju]
      have hUj : (List.zipWith Prod.mk ss tbls)[j] = (ss[j], tbls[j]) := by simp
      rw [hT] at h hpk
      rw [hUj] at hpk HS
      set T := Tables.updateList tbls[j] (forsSkIdx vp) (blk (vp := vp) xs j) with hTdef
      have hbl := blk_length (vp := vp) xs n j hxs hjn
      have hlen : (blk (vp := vp) xs j).length = (forsSkIdx vp).length := by
        rw [hbl, forsSkIdx_length, ← forsLeafKeys_length (prims := prims)]
        simp [forsLeafKeys]
      have hcls : g2ClassOf T (idealPk vp prims T ss[j]) (userLog j log) m sig = .openpre := by
        unfold evOpen at h
        exact of_decide_eq_true h
      have hw := op_win hS ss[j] T ((m, sig), userLog j log) hcls
      unfold opW at hw
      dsimp only at hw
      rw [Tables.map_updateList _ (forsSkIdx_nodup hS) hlen] at hw
      have hpkT : idealPk vp prims T ss[j] = pkOfT vp prims (ss[j], tbls[j]) := hpk
      rw [hpkT] at hw
      -- the answer of `bOpenPreMU`
      have hans : openPreAnswer (pkOfT vp prims (ss[j], tbls[j]))
          ((ysOf pkSeedDist n ss xs).drop (j * openPreTargets vp)) (userLog j log) m sig =
          openPreAnswer (pkOfT vp prims (ss[j], tbls[j]))
            (imgsOf (vp := vp) ss[j] (blk (vp := vp) xs j)) (userLog j log) m sig := by
        refine openPreAnswer_congr _ _ _ (fun leaf hl => ?_) _ _ _
        unfold leafImage
        exact ys_block n ss ss[j] xs hxs j hjn (List.getElem?_eq_getElem hjs) _
          (leafTarget_lt leaf hl)
      have hout : openOutMU (List.zipWith Prod.mk ss tbls) (ysOf pkSeedDist n ss xs)
          (((j, m), some sig), log) =
          (j * openPreTargets vp + (openPreAnswer (pkOfT vp prims (ss[j], tbls[j]))
            (imgsOf (vp := vp) ss[j] (blk (vp := vp) xs j)) (userLog j log) m sig).1,
            (openPreAnswer (pkOfT vp prims (ss[j], tbls[j]))
            (imgsOf (vp := vp) ss[j] (blk (vp := vp) xs j)) (userLog j log) m sig).2) := by
        unfold openOutMU
        dsimp only
        rw [List.getElem?_eq_getElem hj, hUj]
        dsimp only
        rw [hans]
      rw [hout]
      generalize openPreAnswer (pkOfT vp prims (ss[j], tbls[j]))
        (imgsOf (vp := vp) ss[j] (blk (vp := vp) xs j)) (userLog j log) m sig = a at hw ⊢
      unfold opWin at hw
      cases hr : ((forsLeafKeys vp prims).zip (blk (vp := vp) xs j))[a.1]? with
      | none => rw [hr] at hw; simp at hw
      | some p =>
        obtain ⟨t, x⟩ := p
        rw [hr] at hw
        dsimp only at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have hk : a.1 < openPreTargets vp := by
          have := (List.getElem?_eq_some_iff.1 hr).1
          simp only [List.length_zip, forsLeafKeys_length] at this
          omega
        refine ⟨(⟨j, hjn⟩, t), x, ?_, ?_, ?_⟩
        · rw [zip_block n xs hxs j hjn _ hk, hr]
          rfl
        · intro hin
          unfold openedMU at hin
          obtain ⟨e, he, hin⟩ := List.mem_flatMap.1 hin
          unfold entryOpened at hin
          cases hpe : ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims))[e.1.1]? with
          | none => rw [hpe] at hin; simp at hin
          | some pk =>
            cases hse : e.2 with
            | none => rw [hpe, hse] at hin; simp at hin
            | some s' =>
              rw [hpe, hse] at hin
              dsimp only at hin
              obtain ⟨v, hv, hveq⟩ := List.mem_map.1 hin
              obtain ⟨hij, rfl⟩ := block_inj (openIdx_lt _ _ _ v hv) hk hveq
              rw [hij] at hpe
              have hpk2 : pk = pkOfT vp prims (ss[j], tbls[j]) := by
                rw [List.getElem?_map, List.getElem?_eq_getElem hj, hUj] at hpe
                exact (Option.some.inj hpe).symm
              apply hw.1
              unfold openedOf
              refine List.mem_flatMap.2 ⟨(e.1.2, default, s'.randomness), ?_, ?_⟩
              · unfold userLog
                refine List.mem_filterMap.2 ⟨e, he, ?_⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hij), hse]
                rfl
              · rw [← hpk2]
                exact hv
        · have hs : ss[(⟨j, hjn⟩ : Fin n).val]? = some ss[j] := List.getElem?_eq_getElem hjs
          have e := thN_eval (fHash vp prims pkSeedDist) n ss ⟨j, hjn⟩ ss[j] hs
          exact (e t _).trans (hw.2.trans (e t x).symm)

end Win

/-! ## Embedding the preimages leaves the tables' law unchanged -/

section Dist

theorem sampleList_add (a b : ℕ) :
    Tables.sampleList prims.Y (a + b) = Tables.sampleList prims.Y a >>= fun xs =>
      Tables.sampleList prims.Y b >>= fun ys => pure (xs ++ ys) := by
  induction a with
  | zero => simp [Tables.sampleList]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [Tables.sampleList, ih, bind_assoc, pure_bind, List.cons_append]

theorem updAll_cons_append (t : SecretTable vp prims) (ts : List (SecretTable vp prims))
    (a b : List prims.Y) (ha : a.length = openPreTargets vp) :
    updAll vp (t :: ts) (a ++ b) =
      Tables.updateList t (forsSkIdx vp) a :: updAll vp ts b := by
  rw [updAll, List.take_left' ha, List.drop_left' ha]

theorem evalDist_updAll (hS : Structural vp prims) :
    ∀ (k : ℕ) (F : List (SecretTable vp prims) → ProbComp Bool),
      𝒟[genList (sampleTable vp prims) k >>= fun tbls =>
          Tables.sampleList prims.Y (k * openPreTargets vp) >>= fun xs => F (updAll vp tbls xs)] =
        𝒟[genList (sampleTable vp prims) k >>= F]
  | 0, F => by simp [genList, Tables.sampleList, updAll]
  | k + 1, F => by
      have hL : (forsSkIdx vp).length = openPreTargets vp := by
        rw [forsSkIdx_length, ← forsLeafKeys_length (prims := prims)]
        simp [forsLeafKeys]
      calc _ = 𝒟[sampleTable vp prims >>= fun t => genList (sampleTable vp prims) k >>= fun ts =>
            Tables.sampleList prims.Y (openPreTargets vp) >>= fun a =>
              Tables.sampleList prims.Y (k * openPreTargets vp) >>= fun b =>
                F (Tables.updateList t (forsSkIdx vp) a :: updAll vp ts b)] := by
            rw [show (k + 1) * openPreTargets vp = openPreTargets vp + k * openPreTargets vp by
              rw [Nat.succ_mul, Nat.add_comm], sampleList_add, genList_succ]
            simp only [bind_assoc, pure_bind]
            refine evalDist_bind_congr_of_support _ _ _ fun t _ => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun ts _ => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun a ha => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun b _ => ?_
            rw [updAll_cons_append t ts a b (Tables.length_of_mem_support_sampleList ha)]
        _ = 𝒟[sampleTable vp prims >>= fun t =>
            Tables.sampleList prims.Y (openPreTargets vp) >>= fun a =>
              genList (sampleTable vp prims) k >>= fun ts =>
              Tables.sampleList prims.Y (k * openPreTargets vp) >>= fun b =>
                F (Tables.updateList t (forsSkIdx vp) a :: updAll vp ts b)] := by
            refine evalDist_bind_congr_of_support _ _ _ fun t _ => ?_
            exact OracleComp.evalDist_bind_bind_swap _ _ _
        _ = 𝒟[sampleTable vp prims >>= fun t =>
            Tables.sampleList prims.Y (openPreTargets vp) >>= fun a =>
              genList (sampleTable vp prims) k >>= fun ts =>
                F (Tables.updateList t (forsSkIdx vp) a :: ts)] := by
            refine evalDist_bind_congr_of_support _ _ _ fun t _ => ?_
            refine evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
            exact evalDist_updAll hS k (fun ts => F (Tables.updateList t (forsSkIdx vp) a :: ts))
        _ = 𝒟[genList (sampleTable vp prims) (k + 1) >>= F] := by
            have hx := evalDist_sampleTable_extract_list (vp := vp) (prims := prims)
              (forsSkIdx_nodup hS)
              (fun _ T => genList (sampleTable vp prims) k >>= fun ts => F (T :: ts))
            rw [hL] at hx
            refine hx.trans ?_
            rw [genList_succ]
            simp only [bind_assoc, pure_bind]

end Dist

/-! ## The bound -/

section Bound

variable (n : ℕ)

theorem pks_eq {users users' : Users vp prims} {ys : List prims.Y}
    {targets : List (prims.AdrsKey × prims.Y)} (H : UsersHyp users users' ys targets) :
    users'.map (pkOfT vp prims) = users.map (pkOfT vp prims) := by
  refine List.ext_getElem (by simp [H.1]) fun j h1 h2 => ?_
  simp only [List.getElem_map]
  exact (H.2 j (by simpa using h2) (by simpa using h1)).2.1

/-- **Multi-user open-preimage branch**, without validity or freshness. -/
theorem open_mu (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    prTrue (g2MUW n A (atUser evOpen)) ≤ advantage (bOpenPreMU n A) := by
  rw [prTrue_g2MUW_eq]
  change _ ≤ prTrue (experiment _)
  rw [experimentN]
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  have hlen := (mem_support_genList _ n ss hss).1
  rw [← prTrue_congr (evalDist_updAll hS n _), muKeys_length]
  refine prTrue_bind_mono _ _ _ fun tbls htbs => ?_
  have htl := (mem_support_genList _ n tbls htbs).1
  refine prTrue_bind_mono _ _ _ fun xs hxs => ?_
  have hxl := Tables.length_of_mem_support_sampleList hxs
  rw [initStN_initial n hS xs (by rw [muKeys_length]; exact hxl)]
  have hU := usersHyp (pkSeedDist := pkSeedDist) n hS ss tbls xs hlen htl hxl
  have hsim := sim_run (optRand := optRand) n hU
    (A.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims))) ([], ∅)
  have h0 : openedMU ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims))
      ([] : MULog vp prims) = [] := rfl
  rw [h0] at hsim
  unfold bOpenPreMU
  dsimp only
  rw [findOracles_relabel (fun p : Fin n × prims.AdrsKey => p.2)]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind]
  change _ ≤ prTrue ((simulateQ (findOracles (tgtOf vp n xs))
      ((simulateQ (impB optRand n (List.zipWith Prod.mk ss tbls) (ysOf pkSeedDist n ss xs))
        (A.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)))).run ([], ∅))).run [] >>= _)
  rw [hsim, bind_map_left, ← pks_eq hU]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  rw [prTrue_pure]
  by_cases h : atUser evOpen (List.zipWith Prod.mk ss (updAll vp tbls xs)) (z.1, z.2.1) = true
  · obtain ⟨t, x, hch, hno, heq⟩ := open_wins (pkSeedDist := pkSeedDist) n hS ss tbls xs hlen htl
      hxl _ h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    unfold ysOf at hch hno heq
    unfold expWinN
    dsimp only
    rw [hch]
    dsimp only
    rw [← pks_eq hU] at hno
    simp only [heq, decide_true, Bool.and_true, Bool.true_and, prTrue_pure]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hno))]
  · simp [h]

end Bound

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.open_mu
