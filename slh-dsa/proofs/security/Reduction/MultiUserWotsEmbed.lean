import Reduction.MultiUserWots
import Reduction.MultiUserColl

/-!
# Embedding the multi-user WOTS event into the `n`-user WOTS game

`bWotsMU A` is `bWots` run once per user inside the WOTS game of `primsMU prims n` over
`muInsts n` (`Reduction.MultiUserWots`):

* `choose`: for each user `i`, sample a table and run `chooseBody` of the single-user embedding,
  translated to user `i` (`trW i`): a signing query at an instance `a` goes to `liftAdrs i a`, a
  collection query at key `k` goes to `(i, k)`;
* `forge`: answer the multi-user forger's signing queries of user `j` by `signFromHist` from user
  `j`'s mirrored history, and output `bWots`' answer for the forged user, shifted past the
  history entries of the users before it.

The proof follows `stepWotsEmbed`:

* `sim_trW`: the translated run of user `i` in the `n`-user game is the single-user run at the
  `i`-th seed, with its history entries lifted to user `i`;
* the coupling of the fresh start values with the table cells (`fresh_eq_table` of the
  single-user proof) applies once per user (`couple_user`);
* with the start values read from the tables, phase 1 of every user is deterministic
  (`chooseBody_run`), the forger's view is `G2` for `n` users, and a forgery of class `wots` of
  user `j` wins at user `j`'s entry (`win_mu`).

`wots_embed_mu` is the embedding; `wotsBranch_mu` composes it with `wots_mu`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params} {n : ℕ} [NeZero n]
variable [Inhabited prims.Y] [Inhabited prims.PkSeed]
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-! ## Lifting the WOTS+ computations to user `i` -/

section Lift

theorem liftAdrs_layer_lt {a : Adrs} (ha : a.layer < vp.params.d) (i : ℕ) (t : ℕ) :
    ((wotsChainAdrs a i).setHashAddress t).layer < vp.params.d := ha

theorem F_lift (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) (b : Adrs) (hb : b.layer < vp.params.d) (y : prims.Y) :
    (primsMU prims n).F ss (liftAdrs vp i.val b) y = prims.F s b y := by
  show (primsMU prims n).Thash ss (adrsUser vp n (liftAdrs vp i.val b),
    prims.adrsToKey (stripAdrs vp (liftAdrs vp i.val b))) [y] = _
  rw [adrsUser_liftAdrs n i b hb, stripAdrs_liftAdrs i.val b hb, primsMU_Thash prims n ss i s hs]

theorem chain_lift (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) {a : Adrs} (ha : a.layer < vp.params.d) (j : ℕ) (x : prims.Y)
    (c : ℕ) : ∀ k : ℕ,
    chain (primsMU prims n) ss (wotsChainAdrs (liftAdrs vp i.val a) j) x c k =
      chain prims s (wotsChainAdrs a j) x c k
  | 0 => rfl
  | k + 1 => by
    rw [chain_succ, chain_succ, chain_lift ss i s hs ha j x c k]
    exact F_lift ss i s hs _ (liftAdrs_layer_lt ha j _) _

theorem hybSig_lift (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) {a : Adrs} (ha : a.layer < vp.params.d) (k : ℕ) (m : prims.Y)
    (starts : Vector prims.Y vp.params.len) :
    WotsGame.hybSig (prims := primsMU prims n) k ss (liftAdrs vp i.val a) m starts =
      WotsGame.hybSig (prims := prims) k s a m starts := by
  unfold WotsGame.hybSig
  congr 1
  funext j
  exact chain_lift ss i s hs ha j.val _ _ _

theorem tops_lift (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) {a : Adrs} (ha : a.layer < vp.params.d) (m : prims.Y)
    (sig : WotsSig vp.params prims.core) :
    wotsPkFromSigTops (primsMU prims n) sig m ss (liftAdrs vp i.val a) =
      wotsPkFromSigTops prims sig m s a := by
  rw [wotsPkFromSigTops_eq_ofFn, wotsPkFromSigTops_eq_ofFn]
  congr 1
  funext j
  exact chain_lift ss i s hs ha j.val _ _ _

/-- A history entry of the single-user game, lifted to user `i`. -/
def liftE (i : ℕ) (e : WotsGame.Entry prims) : WotsGame.Entry (primsMU prims n) :=
  (liftAdrs vp i e.1, e.2.1, e.2.2.1, e.2.2.2)

theorem liftAdrs_injective (i : ℕ) : Function.Injective (liftAdrs vp i) := by
  intro a b h
  have h1 := congrArg Adrs.layer h
  simp only [liftAdrs] at h1
  cases a; cases b
  simp only [liftAdrs, Adrs.mk.injEq] at h ⊢
  omega

end Lift

/-! ## Reserved keys of the `n`-user game -/

section Reserved

theorem reservedKey_mu (hS : Structural vp prims) (i : Fin n) (k : prims.AdrsKey) :
    WotsGame.reservedKey (prims := primsMU prims n) (muInsts (vp := vp) n) (i, k) =
      WotsGame.reservedKey (prims := prims) (wotsInsts vp) k := by
  rw [Bool.eq_iff_iff]
  simp only [WotsGame.reservedKey, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, j, hj, t, ht, h⟩
    obtain ⟨i', a₀, ha₀, rfl⟩ := mem_muInsts n ha
    have e := stepKey_muInsts n hS i' ha₀ hj ht
    have h' := h.trans e
    exact ⟨a₀, ha₀, j, hj, t, ht, (Prod.mk.inj h').2⟩
  · rintro ⟨a₀, ha₀, j, hj, t, ht, h⟩
    refine ⟨liftAdrs vp i.val a₀, ?_, j, hj, t, ht, ?_⟩
    · simp only [muInsts, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, a₀, ha₀, rfl⟩
    · refine Eq.trans ?_ (stepKey_muInsts n hS i ha₀ hj ht).symm
      rw [h]
      rfl

end Reserved

/-! ## One step of the WOTS game's oracles -/

section Steps

variable {P : Primitives vp.params} [SampleableType P.Y] [DecidableEq P.AdrsKey]

theorem oracles_unif_run (insts : List Adrs) (pk : P.PkSeed) (k : ℕ)
    (h : List (WotsGame.Entry P)) :
    ((WotsGame.oracles 0 insts pk) (Sum.inl k)).run h =
      (fun u => (u, h)) <$> (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) := by
  simp [WotsGame.oracles]

theorem oracles_coll_run (insts : List Adrs) (pk : P.PkSeed) (q : P.AdrsKey × List P.Y)
    (h : List (WotsGame.Entry P)) :
    ((WotsGame.oracles 0 insts pk) (Sum.inr (Sum.inr q))).run h =
      pure (if WotsGame.reservedKey insts q.1 then none else some (P.Thash pk q.1 q.2), h) := by
  simp [WotsGame.oracles, WotsGame.collOracle]

theorem oracles_sign_run (insts : List Adrs) (pk : P.PkSeed) (q : Adrs × P.Y)
    (h : List (WotsGame.Entry P)) :
    ((WotsGame.oracles 0 insts pk) (Sum.inr (Sum.inl q))).run h =
      if q.1 ∉ insts ∨ q.1 ∈ h.map (·.1) then pure (none, h)
      else ($ᵗ (Vector P.Y vp.params.len) : ProbComp _) >>= fun st =>
        pure (some (WotsGame.hybSig 0 pk q.1 q.2 st,
            wotsPkFromSigTops P (WotsGame.hybSig 0 pk q.1 q.2 st) q.2 pk q.1),
          h ++ [(q.1, q.2, WotsGame.hybSig 0 pk q.1 q.2 st,
            wotsPkFromSigTops P (WotsGame.hybSig 0 pk q.1 q.2 st) q.2 pk q.1)]) := by
  split_ifs with hc
  · simp [WotsGame.oracles, WotsGame.signOracle, -wotsPkFromSigTops_eq_ofFn]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; simp
  · simp [WotsGame.oracles, WotsGame.signOracle, -wotsPkFromSigTops_eq_ofFn]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; simp [-wotsPkFromSigTops_eq_ofFn]

end Steps

/-! ## One user's run inside the `n`-user game -/

section Sim

variable (prims n) in
/-- A single-user WOTS-game query, sent as user `i`: a signing query at an instance `a` goes to
`liftAdrs i a` (and is refused locally off `wotsInsts`), a collection query at `k` goes to
`(i, k)`. -/
def trW (i : Fin n) : QueryImpl (WSpec prims) (OracleComp (WSpec (primsMU prims n))) where
  toFun
  | Sum.inl k => (liftM ((WSpec (primsMU prims n)).query (Sum.inl k)) :
      OracleComp (WSpec (primsMU prims n)) (Fin (k + 1)))
  | Sum.inr (Sum.inl q) =>
      if q.1 ∈ wotsInsts vp then
        (liftM ((WSpec (primsMU prims n)).query (Sum.inr (Sum.inl (liftAdrs vp i.val q.1, q.2)))) :
          OracleComp (WSpec (primsMU prims n))
            (Option (WotsSig vp.params prims.core × Vector prims.Y vp.params.len)))
      else pure none
  | Sum.inr (Sum.inr q) =>
      (liftM ((WSpec (primsMU prims n)).query (Sum.inr (Sum.inr ((i, q.1), q.2)))) :
        OracleComp (WSpec (primsMU prims n)) (Option prims.Y))

/-- No entry of `H` belongs to user `i`: every entry is another user's copy of an in-range
address. -/
def UserFree (i : Fin n) (H : List (WotsGame.Entry (primsMU prims n))) : Prop :=
  ∀ e : WotsGame.Entry (primsMU prims n), e ∈ H → ∃ j : Fin n, j ≠ i ∧ ∃ b : Adrs, b.layer < vp.params.d ∧ e.1 = liftAdrs vp j.val b

theorem liftAdrs_ne_of_userFree {i : Fin n} {H : List (WotsGame.Entry (primsMU prims n))}
    (hH : UserFree i H) {a : Adrs} (ha : a.layer < vp.params.d) :
    liftAdrs vp i.val a ∉ H.map (·.1) := by
  intro hm
  obtain ⟨e, he, hea⟩ := List.mem_map.1 hm
  obtain ⟨j, hji, b, hb, hbe⟩ := hH e he
  have h1 := congrArg (adrsUser vp n) (hbe.symm.trans hea)
  rw [adrsUser_liftAdrs n j b hb, adrsUser_liftAdrs n i a ha] at h1
  exact hji h1

theorem mem_liftE_iff (i : Fin n) {H : List (WotsGame.Entry (primsMU prims n))} (hH : UserFree i H)
    (h : List (WotsGame.Entry prims)) {a : Adrs} (ha : a.layer < vp.params.d) :
    liftAdrs vp i.val a ∈ (H ++ h.map (liftE (n := n) i.val)).map
      (fun e : WotsGame.Entry (primsMU prims n) => e.1) ↔ a ∈ h.map (·.1) := by
  rw [List.map_append, List.mem_append, List.map_map]
  constructor
  · rintro (hm | hm)
    · exact absurd hm (liftAdrs_ne_of_userFree hH ha)
    · obtain ⟨e, he, hea⟩ := List.mem_map.1 hm
      exact List.mem_map.2 ⟨e, he, liftAdrs_injective i.val hea⟩
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact Or.inr (List.mem_map.2 ⟨e, he, rfl⟩)

theorem lift_mem_muInsts (i : Fin n) {a : Adrs} (ha : a ∈ wotsInsts vp) :
    liftAdrs vp i.val a ∈ muInsts (vp := vp) n := by
  simp only [muInsts, List.mem_flatMap, List.mem_map]
  exact ⟨i, List.mem_finRange i, a, ha, rfl⟩

theorem layer_lt_of_mem (hS : Structural vp prims) {a : Adrs} (ha : a ∈ wotsInsts vp) :
    a.layer < vp.params.d :=
  layer_lt_of_step hS ha (Params.len_pos vp.params) (firstWotsStep vp).isLt

theorem trW_step (hS : Structural vp prims) (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) (H : List (WotsGame.Entry (primsMU prims n))) (hH : UserFree i H)
    (t : (WSpec prims).Domain) (h : List (WotsGame.Entry prims)) :
    (simulateQ (WotsGame.oracles (prims := primsMU prims n) 0 (muInsts (vp := vp) n) ss)
        (trW prims n i t)).run (H ++ h.map (liftE i.val)) =
      (fun p => (p.1, H ++ p.2.map (liftE i.val))) <$>
        ((WotsGame.oracles (prims := prims) 0 (wotsInsts vp) s) t).run h := by
  rcases t with k | q | q
  · simp only [trW, simulateQ_spec_query]
    rw [oracles_unif_run, oracles_unif_run, Functor.map_map]
  · by_cases ha : q.1 ∈ wotsInsts vp
    · have hl := layer_lt_of_mem hS ha
      simp only [trW, ha, ite_true, simulateQ_spec_query]
      rw [oracles_sign_run, oracles_sign_run]
      have hc : (liftAdrs vp i.val q.1 ∉ muInsts (vp := vp) n ∨
          liftAdrs vp i.val q.1 ∈ (H ++ h.map (liftE (n := n) i.val)).map
            (fun e : WotsGame.Entry (primsMU prims n) => e.1)) ↔
          (q.1 ∉ wotsInsts vp ∨ q.1 ∈ h.map (·.1)) := by
        rw [mem_liftE_iff i hH h hl]
        simp [lift_mem_muInsts i ha, ha]
      by_cases hr : q.1 ∉ wotsInsts vp ∨ q.1 ∈ h.map (·.1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc.2 hr)), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hr (hc.1 h'))),
          ite_eq_right_of_eq_false _ _ (eq_false hr), map_bind]
        refine bind_congr fun st => ?_
        rw [hybSig_lift ss i s hs hl, tops_lift ss i s hs hl]
        simp [liftE, List.map_append]
    · simp only [trW, ha, ite_false, simulateQ_pure, StateT.run_pure]
      rw [oracles_sign_run, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ha))]
      simp
  · simp only [trW, simulateQ_spec_query]
    rw [oracles_coll_run, oracles_coll_run, reservedKey_mu hS i q.1]
    simp only [map_pure]
    congr 3
    exact congrArg some (primsMU_Thash prims n ss i s hs q.1 q.2)

/-- **One user's run inside the `n`-user game** is the single-user run at the user's seed, with
its history entries lifted to the user. -/
theorem sim_trW (hS : Structural vp prims) (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) (H : List (WotsGame.Entry (primsMU prims n))) (hH : UserFree i H)
    {α : Type} (c : OracleComp (WSpec prims) α) (h : List (WotsGame.Entry prims)) :
    (simulateQ (WotsGame.oracles (prims := primsMU prims n) 0 (muInsts (vp := vp) n) ss)
        (simulateQ (trW prims n i) c)).run (H ++ h.map (liftE i.val)) =
      (fun p => (p.1, H ++ p.2.map (liftE i.val))) <$>
        (simulateQ (WotsGame.oracles (prims := prims) 0 (wotsInsts vp) s) c).run h := by
  induction c using OracleComp.inductionOn generalizing h with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind,
      trW_step hS ss i s hs H hH t h, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      map_bind, bind_map_left]
    exact bind_congr fun p => ih p.1 p.2

end Sim

/-! ## The adversary -/

section Adv

variable (vp prims) in
/-- What `bWotsMU` keeps of one user's phase 1: the table, the mirrored history, the root. -/
abbrev UState : Type := SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y

variable (prims n) in
/-- Phase 1 of user `i`: sample a table and run `chooseBody` as user `i`. -/
noncomputable def chooseUser (i : Fin n) : OracleComp (WSpec (primsMU prims n)) (UState vp prims) :=
  do
  let tbl ← (monadLift (sampleTable vp prims) :
    OracleComp (WSpec (primsMU prims n)) (SecretTable vp prims))
  let r ← simulateQ (trW prims n i) ((chooseBody tbl).run [])
  pure (tbl, r.2, r.1)

/-- The users' public keys: each user's seed and recorded root. -/
def pksW (ss : List prims.PkSeed) (st : List (UState vp prims)) : List (PublicKeyCore prims.core) :=
  List.zipWith (fun s x => ⟨s, x.2.2⟩) ss st

/-- The phase-2 signer of user `j`: `signFromHist` from user `j`'s table and history. -/
def sgnOf (st : List (UState vp prims)) (j : ℕ) (pk : PublicKeyCore prims.core) (m : List Byte)
    (R : prims.Y) : GeneralScheme.SignatureCore vp prims.core :=
  signFromHist (st.getD j default).1 (st.getD j default).2.1 pk m R

variable (optRand n) in
/-- The signature returned to the request `(j, M)`, with user `j`'s signature built by `sgn`. -/
noncomputable def sigW (pks : List (PublicKeyCore prims.core))
    (sgn : ℕ → PublicKeyCore prims.core → List Byte → prims.Y →
      GeneralScheme.SignatureCore vp prims.core) (im : ℕ × List Byte) :
    StateT (MsgCache prims n) ProbComp (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match pks[im.1]? with
  | some pk => some <$> (do
      let addrnd ← (monadLift (optRand pk) : StateT (MsgCache prims n) ProbComp prims.Y)
      let R ← randR n im.1 (addrnd, im.2)
      pure (sgn im.1 pk im.2 R))
  | none => pure none

variable (optRand n) in
/-- The `G2` oracles with signatures built by `sgn`. -/
noncomputable def implW (pks : List (PublicKeyCore prims.core))
    (sgn : ℕ → PublicKeyCore prims.core → List Byte → prims.Y →
      GeneralScheme.SignatureCore vp prims.core) :
    QueryImpl (unifSpec + ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core)))
      (StateT (MULog vp prims × MsgCache prims n) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) ProbComp) +
    QueryImpl.mk (spec := (ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))
      (m := StateT (MULog vp prims × MsgCache prims n) ProbComp) fun im =>
        StateT.mk fun st : MULog vp prims × MsgCache prims n => do
          let (σ, c) ← (sigW n optRand pks sgn im).run st.2
          pure (σ, (st.1 ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], c))

/-- The number of history entries of the users before user `j`. -/
def offset (st : List (UState vp prims)) (j : ℕ) : ℕ :=
  ((st.take j).map fun x => x.2.1.length).sum

/-- The WOTS-game answer extracted from a multi-user forgery: `bWots`' answer for the forged
user, shifted past the entries of the users before it. -/
def wotsOutMU (st : List (UState vp prims)) (pks : List (PublicKeyCore prims.core))
    (z : MUOut vp prims) : ℕ × prims.Y × WotsSig vp.params prims.core :=
  match st[z.1.1.1]?, pks[z.1.1.1]?, z.1.2 with
  | some x, some pk, some σ =>
      let a := wotsAnswer x.1 x.2.1 pk z.1.1.2 σ
      (offset st z.1.1.1 + a.1, a.2.1, a.2.2)
  | _, _, _ => (0, default, Vector.replicate vp.params.len default)

/-- **The multi-user WOTS-game adversary.** -/
noncomputable def bWotsMU (A : MUForger vp prims optRand pkSeedDist n) :
    WotsGame.Adversary (primsMU prims n) where
  State := List (UState vp prims)
  choose := (List.finRange n).mapM (chooseUser prims n)
  forge := fun st ss => do
    let pks := pksW ss st
    let z ← (simulateQ (implW n optRand pks (sgnOf st)) (A.main pks)).run ([], ∅)
    pure (wotsOutMU (prims := prims) st pks (z.1, z.2.1))

end Adv

/-! ## Recorded instances are allowed instances -/

section Inv

variable {P : Primitives vp.params} [SampleableType P.Y] [DecidableEq P.AdrsKey]

theorem oraclesIn_step_mem (samp : Adrs → ProbComp (Vector P.Y vp.params.len)) (insts : List Adrs)
    (pk : P.PkSeed) (t : (WSpec P).Domain) (h : List (WotsGame.Entry P))
    (hh : ∀ e ∈ h, e.1 ∈ insts) (p : (WSpec P).Range t × List (WotsGame.Entry P))
    (hp : p ∈ support ((oraclesIn (m := ProbComp) (QueryImpl.ofLift unifSpec ProbComp) samp insts
      pk t).run h)) :
    ∀ e ∈ p.2, e.1 ∈ insts := by
  rcases t with k | q | q
  · simp [oraclesIn] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hh
  · by_cases hc : q.1 ∉ insts ∨ q.1 ∈ h.map (·.1)
    · simp [oraclesIn, signOracleIn, -wotsPkFromSigTops_eq_ofFn] at hp
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hp
      simp at hp
      rw [hp]
      exact hh
    · simp [oraclesIn, signOracleIn, -wotsPkFromSigTops_eq_ofFn] at hp
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hp
      simp [-wotsPkFromSigTops_eq_ofFn] at hp
      obtain ⟨st, -, rfl⟩ := hp
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hh e he
      · rw [List.mem_singleton.1 he]
        simp only [not_or, not_not] at hc
        exact hc.1
  · simp [oraclesIn, collOracleIn] at hp
    rw [hp]
    exact hh

theorem oraclesIn_hist_mem (samp : Adrs → ProbComp (Vector P.Y vp.params.len))
    (insts : List Adrs) (pk : P.PkSeed) {α : Type} (c : OracleComp (WSpec P) α)
    (h : List (WotsGame.Entry P)) (hh : ∀ e ∈ h, e.1 ∈ insts)
    (x : α × List (WotsGame.Entry P))
    (hx : x ∈ support ((simulateQ (oraclesIn (m := ProbComp) (QueryImpl.ofLift unifSpec ProbComp)
      samp insts pk) c).run h)) :
    ∀ e ∈ x.2, e.1 ∈ insts := by
  induction c using OracleComp.inductionOn generalizing h with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact hh
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hx
    obtain ⟨p, hp, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
    exact ih p.1 p.2 (oraclesIn_step_mem samp insts pk t h hh p hp) hx

end Inv

/-! ## Phase 1 of all users -/

section Phase1

variable (prims) in
/-- One user's phase 1 against single-user oracles `O tbl`: sample a table, run `chooseBody`. -/
noncomputable def runU (O : SecretTable vp prims →
      QueryImpl (WSpec prims) (StateT (List (WotsGame.Entry prims)) ProbComp)) :
    ProbComp (UState vp prims × List (WotsGame.Entry prims)) := do
  let tbl ← sampleTable vp prims
  let r ← (simulateQ (O tbl) ((chooseBody tbl).run [])).run []
  pure ((tbl, r.1.2, r.1.1), r.2)

variable (prims) in
/-- Phase 1 of the users `is` in turn, the history of the `n`-user game starting at `H`. -/
noncomputable def runAll (O : prims.PkSeed → SecretTable vp prims →
      QueryImpl (WSpec prims) (StateT (List (WotsGame.Entry prims)) ProbComp))
    (ss : List prims.PkSeed) :
    List (Fin n) → List (WotsGame.Entry (primsMU prims n)) →
      ProbComp (List (UState vp prims) × List (WotsGame.Entry (primsMU prims n)))
  | [], H => pure ([], H)
  | i :: is, H => runU prims (O (ss.getD i.val default)) >>= fun p =>
      runAll O ss is (H ++ p.2.map (liftE i.val)) >>= fun q => pure (p.1 :: q.1, q.2)

variable (prims) in
/-- The single-user game's oracles (fresh start values). -/
noncomputable abbrev oF (s : prims.PkSeed) (_ : SecretTable vp prims) :
    QueryImpl (WSpec prims) (StateT (List (WotsGame.Entry prims)) ProbComp) :=
  WotsGame.oracles 0 (wotsInsts vp) s

variable (prims) in
/-- The single-user game's oracles with the start values read from the table. -/
noncomputable abbrev oT (s : prims.PkSeed) (tbl : SecretTable vp prims) :
    QueryImpl (WSpec prims) (StateT (List (WotsGame.Entry prims)) ProbComp) :=
  tblOracles tbl s

theorem getElem?_eq_getD {ss : List prims.PkSeed} (hss : ss.length = n) (i : Fin n) :
    ss[i.val]? = some (ss.getD i.val default) := by
  rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem]

theorem userFree_append (hS : Structural vp prims) {i j : Fin n} (hij : i ≠ j)
    {H : List (WotsGame.Entry (primsMU prims n))} (hH : UserFree j H)
    {h : List (WotsGame.Entry prims)} (hh : ∀ e ∈ h, e.1 ∈ wotsInsts vp) :
    UserFree j (H ++ h.map (liftE i.val)) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hH e he
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact ⟨i, hij, e₀.1, layer_lt_of_mem hS (hh e₀ he₀), rfl⟩

/-- **Phase 1 of `bWotsMU` in the `n`-user game** is phase 1 of the single-user embedding, run for
each user at the user's seed. -/
theorem sim_choose (hS : Structural vp prims) {ss : List prims.PkSeed} (hss : ss.length = n) :
    ∀ (is : List (Fin n)) (H : List (WotsGame.Entry (primsMU prims n))), is.Nodup →
      (∀ i ∈ is, UserFree i H) →
      (simulateQ (WotsGame.oracles (prims := primsMU prims n) 0 (muInsts (vp := vp) n) ss)
          (is.mapM (chooseUser prims n))).run H =ᵈ runAll prims (oF prims) ss is H
  | [], H, _, _ => by simp [runAll]
  | i :: is, H, hnd, hfree => by
    have hs := getElem?_eq_getD hss i
    rw [List.mapM_cons, simulateQ_bind, StateT.run_bind]
    unfold chooseUser
    rw [oracles_eq_oraclesIn, oraclesIn_run_lift, ← oracles_eq_oraclesIn]
    unfold runAll runU
    simp only [bind_assoc]
    refine EvalDistEq.bind_right _ fun tbl => ?_
    have hsim := sim_trW hS ss i _ hs H (hfree i (List.mem_cons_self ..))
      ((chooseBody tbl).run []) []
    simp only [List.map_nil, List.append_nil] at hsim
    rw [simulateQ_bind, StateT.run_bind, hsim, bind_map_left]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
    refine EvalDistEq.bind_congr_of_support _ fun p hp => ?_
    rw [oracles_eq_oraclesIn] at hp
    have hmem : ∀ e ∈ p.2, e.1 ∈ wotsInsts vp :=
      oraclesIn_hist_mem (fun _ => ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _))
        (wotsInsts vp) (ss.getD i.val default) ((chooseBody tbl).run []) [] (by simp) p hp
    have hnd' := List.nodup_cons.1 hnd
    have ih := sim_choose hS hss is (H ++ p.2.map (liftE i.val)) hnd'.2 fun j hj =>
      userFree_append hS (fun (h : i = j) => hnd'.1 (h ▸ hj)) (hfree j (List.mem_cons_of_mem _ hj)) hmem
    rw [simulateQ_bind, StateT.run_bind]
    simp only [simulateQ_pure, StateT.run_pure]
    exact ih.bind_left _

/-- Two user states agree off the WOTS+ cells of the table. -/
def UAgree (u u' : UState vp prims) : Prop :=
  (∀ c, ¬ IsWotsCell vp c → u.1 c = u'.1 c) ∧ u.2 = u'.2

/-- **One user's coupling.**  For a continuation that reads the table only off the WOTS+ cells,
phase 1 with fresh start values and phase 1 with the start values read from the table give the
same distribution. -/
theorem couple_user (hS : Structural vp prims) (s : prims.PkSeed)
    (K : UState vp prims × List (WotsGame.Entry prims) → ProbComp Bool)
    (hK : ∀ u u', UAgree u u' → ∀ h, K (u, h) = K (u', h)) :
    (runU prims (oF prims s) >>= K) =ᵈ (runU prims (oT prims s) >>= K) := by
  let K' : SecretTable vp prims →
      (prims.Y × List (WotsGame.Entry prims)) × List (WotsGame.Entry prims) → ProbComp Bool :=
    fun tbl r => K ((tbl, r.1.2, r.1.1), r.2)
  let qG : SecretTable vp prims → OracleComp (QSpec prims) Bool := fun tbl =>
    (simulateQ (qOracles (vp := vp) s) ((chooseBody tbl).run [])).run [] >>= fun r =>
      (liftM (K' tbl r) : OracleComp (QSpec prims) Bool)
  have hF : runU prims (oF prims s) >>= K = sampleTable vp prims >>= fun tbl =>
      simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len)) (qG tbl) := by
    unfold runU
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun tbl => ?_
    rw [simulateQ_bind, q_push _ (fun _ => rfl)]
    exact bind_congr fun r => (Tables.simulateQ_freshImpl_liftM _).symm
  have hT : runU prims (oT prims s) >>= K = sampleTable vp prims >>= fun tbl =>
      simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a)) (qG tbl) := by
    unfold runU
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun tbl => ?_
    rw [simulateQ_bind, q_push _ (fun _ => rfl)]
    exact bind_congr fun r => (Tables.simulateQ_fnImpl_liftM _ _).symm
  have hempty : ({a : Adrs | a ∈ ([] : List (WotsGame.Entry prims)).map (·.1)} : Set Adrs) = ∅ := by
    ext a; simp
  rw [hF, hT]
  refine EvalDistEq.of_evalDist_eq <|
    evalDist_sampleTable_bind_freshImpl_block (wotsCells vp) (S := {a | a ∈ wotsInsts vp})
    (fun a ha a' ha' j j' h => wotsCell_inj hS a ha a' ha' j j' h) qG
    (fun tbl => q_queriesIn s _ _ _) (fun tbl => hempty ▸ q_noRepeat s _ _ _) ?_
  intro tbl tbl' h
  have h' : ∀ i, ¬ IsWotsCell vp i → tbl i = tbl' i :=
    fun i hi => h i fun d hd j hji => hi ⟨d, hd, j, hji⟩
  have hK' : K' tbl = K' tbl' := funext fun r =>
    hK (tbl, r.1.2, r.1.1) (tbl', r.1.2, r.1.1) ⟨h', rfl⟩ r.2
  simp only [qG]
  rw [chooseBody_congr hS h', hK']

/-- **All users' coupling**, user by user. -/
theorem couple_all (hS : Structural vp prims) (ss : List prims.PkSeed) :
    ∀ (is : List (Fin n)) (H : List (WotsGame.Entry (primsMU prims n)))
      (K : List (UState vp prims) × List (WotsGame.Entry (primsMU prims n)) → ProbComp Bool),
      (∀ us us', List.Forall₂ UAgree us us' → ∀ h, K (us, h) = K (us', h)) →
      (runAll prims (oF prims) ss is H >>= K) =ᵈ (runAll prims (oT prims) ss is H >>= K)
  | [], H, K, _ => EvalDistEq.refl _
  | i :: is, H, K, hK => by
    unfold runAll
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun p =>
      couple_all hS ss is (H ++ p.2.map (liftE i.val)) (fun q => K (p.1 :: q.1, q.2))
        fun us us' hu h => hK _ _ (List.Forall₂.cons ⟨fun _ _ => rfl, rfl⟩ hu) h) ?_
    exact couple_user hS _ (fun p => runAll prims (oT prims) ss is (H ++ p.2.map (liftE i.val)) >>=
        fun q => K (p.1 :: q.1, q.2))
      fun u u' hu h => by
        simp only []
        exact bind_congr fun q => hK _ _ (List.Forall₂.cons hu (List.forall₂_same.2 fun _ _ => ⟨fun _ _ => rfl, rfl⟩)) _

end Phase1

/-! ## Phase 1 with the start values read from the tables -/

section Det

/-- The mirrored history of a user's phase 1 with the start values read from the table. -/
noncomputable def histT (hS : Structural vp prims) (s : prims.PkSeed) (tbl : SecretTable vp prims) :
    List (WotsGame.Entry prims) :=
  Classical.choose (chooseBody_run hS tbl s)

theorem histT_spec (hS : Structural vp prims) (s : prims.PkSeed) (tbl : SecretTable vp prims) :
    (simulateQ (tblOracles tbl s) ((chooseBody tbl).run [])).run [] =
        pure ((idealRoot vp prims tbl s, histT hS s tbl), histT hS s tbl) ∧
      HistGood tbl s (histT hS s tbl) :=
  Classical.choose_spec (chooseBody_run hS tbl s)

theorem histT_mem (hS : Structural vp prims) (s : prims.PkSeed) (tbl : SecretTable vp prims) :
    ∀ e ∈ histT hS s tbl, e.1 ∈ wotsInsts vp := by
  have h := oraclesIn_hist_mem
    (fun a => (pure (startsOf tbl a) : ProbComp (Vector prims.Y vp.params.len)))
    (wotsInsts vp) s ((chooseBody tbl).run []) [] (by simp)
    ((idealRoot vp prims tbl s, histT hS s tbl), histT hS s tbl)
  exact h (by
    change _ ∈ support ((simulateQ (tblOracles tbl s) ((chooseBody tbl).run [])).run [])
    rw [(histT_spec hS s tbl).1]
    simp)

/-- A user's state after phase 1 with the start values read from the table. -/
noncomputable def uOf (hS : Structural vp prims) (s : prims.PkSeed) (tbl : SecretTable vp prims) :
    UState vp prims :=
  (tbl, histT hS s tbl, idealRoot vp prims tbl s)

theorem runU_oT (hS : Structural vp prims) (s : prims.PkSeed) :
    runU prims (oT prims s) =
      sampleTable vp prims >>= fun tbl => pure (uOf hS s tbl, histT hS s tbl) := by
  unfold runU
  refine bind_congr fun tbl => ?_
  rw [(histT_spec hS s tbl).1, pure_bind]
  rfl

theorem runAll_oT (hS : Structural vp prims) (ss : List prims.PkSeed) :
    ∀ (is : List (Fin n)) (H : List (WotsGame.Entry (primsMU prims n))),
      runAll prims (oT prims) ss is H = genList (sampleTable vp prims) is.length >>= fun tbls =>
        pure (List.zipWith (fun i tbl => uOf hS (ss.getD i.val default) tbl) is tbls,
          H ++ (List.zipWith (fun i tbl =>
            (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val)) is tbls).flatten)
  | [], H => by simp [runAll, genList]
  | i :: is, H => by
    unfold runAll
    rw [runU_oT hS, List.length_cons, genList_succ]
    simp only [bind_assoc, pure_bind, runAll_oT hS ss is]
    refine bind_congr fun tbl => bind_congr fun tbls => ?_
    simp [List.append_assoc]

end Det

/-! ## Phase 2 reads the tables only off the WOTS+ cells -/

section Cong

theorem agree_snd {us us' : List (UState vp prims)} (h : List.Forall₂ UAgree us us') :
    us.map Prod.snd = us'.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.map_cons, hx.2, ih]

theorem agree_getElem? {us us' : List (UState vp prims)} (h : List.Forall₂ UAgree us us') :
    ∀ j : ℕ, (us[j]? = none ∧ us'[j]? = none) ∨
      ∃ x x', us[j]? = some x ∧ us'[j]? = some x' ∧ UAgree x x' := by
  induction h with
  | nil => intro j; left; simp
  | cons hx _ ih =>
    intro j
    cases j with
    | zero => exact Or.inr ⟨_, _, rfl, rfl, hx⟩
    | succ j => simpa using ih j

theorem pksW_agree (ss : List prims.PkSeed) {us us' : List (UState vp prims)}
    (h : List.Forall₂ UAgree us us') : pksW ss us = pksW ss us' := by
  have e : ∀ v : List (UState vp prims), pksW ss v =
      List.zipWith (fun s y => (⟨s, y.2⟩ : PublicKeyCore prims.core)) ss (v.map Prod.snd) :=
    fun v => by simp [pksW, List.zipWith_map_right]
  rw [e, e, agree_snd h]

theorem offset_agree {us us' : List (UState vp prims)} (h : List.Forall₂ UAgree us us') (j : ℕ) :
    offset us j = offset us' j := by
  have e : ∀ v : List (UState vp prims), offset v j =
      (((v.map Prod.snd).take j).map fun y => y.1.length).sum :=
    fun v => by simp [offset, List.map_take, Function.comp_def]
  rw [e, e, agree_snd h]

theorem wotsAnswer_agree (hS : Structural vp prims) {x x' : UState vp prims} (hx : UAgree x x') :
    wotsAnswer x.1 x.2.1 = wotsAnswer x'.1 x'.2.1 := by
  have hs : ∀ hist pk', signFromHist x.1 hist pk' = signFromHist x'.1 hist pk' :=
    fun hist pk' => funext fun m => funext fun R => signFromHist_congr hS hx.1 hist pk' m R
  rw [show x.2.1 = x'.2.1 from congrArg Prod.fst hx.2]
  funext pk m σ
  simp only [wotsAnswer, hs]

theorem sgnOf_agree (hS : Structural vp prims) {us us' : List (UState vp prims)}
    (h : List.Forall₂ UAgree us us') : sgnOf us = sgnOf us' := by
  funext j pk m R
  unfold sgnOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases agree_getElem? h j with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [Option.getD_some]
    rw [signFromHist_congr hS hx.1, show x.2.1 = x'.2.1 from congrArg Prod.fst hx.2]

theorem wotsOutMU_agree (hS : Structural vp prims) {us us' : List (UState vp prims)}
    (h : List.Forall₂ UAgree us us') : wotsOutMU (prims := prims) us = wotsOutMU us' := by
  funext pks z
  unfold wotsOutMU
  rw [offset_agree h]
  rcases agree_getElem? h z.1.1.1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]
  · rw [h1, h2]
    rcases pks[z.1.1.1]? with _ | pk <;> rcases z.1.2 with _ | σ
    all_goals simp only [wotsAnswer_agree hS hx]

end Cong

/-! ## The forgery wins the `n`-user WOTS game -/

section Final

theorem flatten_getElem?_offset {α : Type} :
    ∀ (L : List (List α)) (j k : ℕ) (hj : j < L.length), k < L[j].length →
      L.flatten[((L.take j).map List.length).sum + k]? = L[j][k]?
  | [], j, k, hj, _ => absurd hj (by simp)
  | l :: L, 0, k, _, hk => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getElem_cons_zero] at hk ⊢
    exact List.getElem?_append_left hk
  | l :: L, j + 1, k, hj, hk => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getElem_cons_succ] at hk ⊢
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact flatten_getElem?_offset L j k (by simpa using hj) hk

theorem hyb_form (pkd : ProbComp (List prims.PkSeed)) (insts : List Adrs)
    (W : WotsGame.Adversary (primsMU prims n)) :
    WotsGame.hyb pkd insts 0 W = pkd >>= fun ss =>
      (simulateQ (WotsGame.oracles 0 insts ss) W.choose).run [] >>= fun y =>
        W.forge y.1 ss >>= fun f => pure (WotsGame.win ss y.2 f.1 f.2.1 f.2.2) := by
  simp only [WotsGame.hyb]
  refine bind_congr fun pk => bind_congr fun y => bind_congr fun f => ?_
  simp only [WotsGame.win]
  cases y.2[f.1]? <;> rfl

/-- The end of the `n`-user WOTS game at `bWotsMU A`, given the outcome of phase 1. -/
noncomputable def kW (A : MUForger vp prims optRand pkSeedDist n) (ss : List prims.PkSeed)
    (y : List (UState vp prims) × List (WotsGame.Entry (primsMU prims n))) : ProbComp Bool :=
  (bWotsMU A).forge y.1 ss >>= fun f => pure (WotsGame.win ss y.2 f.1 f.2.1 f.2.2)

theorem implW_eq (users : Users vp prims)
    (sgn : ℕ → PublicKeyCore prims.core → List Byte → prims.Y →
      GeneralScheme.SignatureCore vp prims.core)
    (hsgn : ∀ j u, users[j]? = some u → ∀ m R,
      sgn j (pkOfT vp prims u) m R = idealSign vp prims u.2 m (pkOfT vp prims u) R) :
    implW n optRand (users.map (pkOfT vp prims)) sgn = g2Impl optRand n users := by
  have hs : ∀ im, sigW n optRand (users.map (pkOfT vp prims)) sgn im = sigR optRand n users im := by
    intro im
    unfold sigW sigR
    rw [List.getElem?_map]
    rcases hu : users[im.1]? with _ | u
    · rfl
    · simp only [Option.map_some, hsgn im.1 u hu]
  unfold implW g2Impl
  simp only [hs]

variable {ss : List prims.PkSeed} {tbls : List (SecretTable vp prims)}

theorem st_eq (hS : Structural vp prims) (hss : ss.length = n) (htb : tbls.length = n) :
    List.zipWith (fun (i : Fin n) tbl => uOf hS (ss.getD i.val default) tbl) (List.finRange n) tbls =
      (List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2 := by
  refine List.ext_getElem (by simp [hss, htb]) fun k h1 _ => ?_
  have hk : k < ss.length := by simp at h1; omega
  simp [List.getElem_zipWith, List.getElem?_eq_getElem hk]

theorem pksW_eq (hS : Structural vp prims) (hss : ss.length = n) (htb : tbls.length = n) :
    pksW ss ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2) =
      (List.zipWith Prod.mk ss tbls).map (pkOfT vp prims) := by
  refine List.ext_getElem (by simp [pksW, hss, htb]) fun k h1 _ => ?_
  simp [pksW, List.getElem_zipWith, uOf, pkOfT, idealPk]

theorem sgnOf_users (hS : Structural vp prims) (j : ℕ) (u : prims.PkSeed × SecretTable vp prims)
    (hu : (List.zipWith Prod.mk ss tbls)[j]? = some u) (m : List Byte) (R : prims.Y) :
    sgnOf ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2) j (pkOfT vp prims u) m R =
      idealSign vp prims u.2 m (pkOfT vp prims u) R := by
  unfold sgnOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hu]
  exact signFromHist_eq_idealSign hS u.2 (histT hS u.1 u.2) _ (histT_spec hS u.1 u.2).2 m R

theorem offset_eq (hS : Structural vp prims) (hss : ss.length = n) (htb : tbls.length = n) (j : ℕ) :
    offset ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2) j =
      (((List.zipWith (fun (i : Fin n) tbl =>
        (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val))
          (List.finRange n) tbls).take j).map List.length).sum := by
  have e : ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2).map
      (fun x => x.2.1.length) = (List.zipWith (fun (i : Fin n) tbl =>
        (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val))
          (List.finRange n) tbls).map List.length := by
    refine List.ext_getElem (by simp [hss, htb]) fun k h1 _ => ?_
    have hk : k < ss.length := by simp at h1; omega
    simp [List.getElem_zipWith, uOf, List.getElem?_eq_getElem hk]
  simp only [offset, List.map_take]
  rw [e]

/-- **The per-user win.**  A WOTS+ event at the forged user wins the `n`-user WOTS game at the
forged user's history entry. -/
theorem win_mu (hS : Structural vp prims) (hss : ss.length = n) (htb : tbls.length = n)
    (z : MUOut vp prims)
    (hz : atUser evWots (List.zipWith Prod.mk ss tbls) z = true) :
    WotsGame.win (prims := primsMU prims n) ss ([] ++ (List.zipWith (fun (i : Fin n) tbl =>
        (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val))
          (List.finRange n) tbls).flatten)
      (wotsOutMU ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2)
        ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)) z).1
      (wotsOutMU ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2)
        ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)) z).2.1
      (wotsOutMU ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2)
        ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)) z).2.2 = true := by
  obtain ⟨⟨⟨j, m⟩, σo⟩, log⟩ := z
  unfold atUser at hz
  dsimp only at hz
  rcases hu : (List.zipWith Prod.mk ss tbls)[j]? with _ | u
  · rw [hu] at hz; exact absurd hz (by simp)
  rcases σo with _ | σ
  · rw [hu] at hz; exact absurd hz (by simp)
  rw [hu] at hz
  dsimp only at hz
  obtain ⟨hjl, hju⟩ := List.getElem?_eq_some_iff.1 hu
  have hj : j < n := by simp at hjl; omega
  have hjs : j < ss.length := by omega
  have hjt : j < tbls.length := by omega
  rw [List.getElem_zipWith] at hju
  subst hju
  set s := ss[j]
  set tbl := tbls[j]
  -- the single-user win
  have hg := (histT_spec hS s tbl).2
  unfold evWots verifies refSig at hz
  rw [Bool.and_eq_true] at hz
  have hw := wotsAnswer_wins hS tbl (histT hS s tbl) (idealPk vp prims tbl s) [] m σ hg
    (by unfold g2Valid; rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by simp), hz.1⟩)
    (classify_nil_wots _ _ _ _ hz.2)
  set a := wotsAnswer tbl (histT hS s tbl) (idealPk vp prims tbl s) m σ with ha
  unfold WotsGame.win at hw
  rcases he : (histT hS s tbl)[a.1]? with _ | e
  · rw [he] at hw; exact absurd hw (by simp)
  rw [he] at hw
  have hlt : a.1 < (histT hS s tbl).length := (List.getElem?_eq_some_iff.1 he).1
  have hmem : e ∈ histT hS s tbl := List.mem_of_getElem? he
  -- the extracted answer
  have hout : wotsOutMU ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2)
      ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)) (((j, m), some σ), log) =
      (offset ((List.zipWith Prod.mk ss tbls).map fun u => uOf hS u.1 u.2) j + a.1, a.2.1, a.2.2) := by
    unfold wotsOutMU
    simp only [List.getElem?_map, hu, Option.map_some]
    rfl
  rw [hout, offset_eq hS hss htb, List.nil_append]
  simp only []
  unfold WotsGame.win
  have hL : j < (List.zipWith (fun (i : Fin n) tbl =>
      (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val))
        (List.finRange n) tbls).length := by simp [htb]; omega
  have hLj : (List.zipWith (fun (i : Fin n) tbl =>
      (histT hS (ss.getD i.val default) tbl).map (liftE (n := n) i.val))
        (List.finRange n) tbls)[j] = (histT hS s tbl).map (liftE (n := n) j) := by
    simp [List.getElem_zipWith, List.getElem?_eq_getElem hjs, s, tbl]
  rw [flatten_getElem?_offset _ j a.1 hL (by rw [hLj, List.length_map]; exact hlt), hLj,
    List.getElem?_map, he, Option.map_some]
  have hs : ss[(⟨j, hj⟩ : Fin n).val]? = some s := List.getElem?_eq_getElem hjs
  have hlay := layer_lt_of_mem hS (histT_mem hS s tbl e hmem)
  simp only [liftE]
  simp only [tops_lift ss ⟨j, hj⟩ s hs hlay]
  exact hw

/-- **The multi-user WOTS+ branch, embedding half.**  The WOTS+ event at the forged user is
bounded by the `n`-user WOTS game at `bWotsMU A`. -/
theorem wots_embed_mu (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    prTrue (g2MUW n A (atUser evWots)) ≤
      prTrue (WotsGame.hyb (genList pkSeedDist n) (muInsts (vp := vp) n) 0 (bWotsMU A)) := by
  rw [prTrue_g2MUW_eq, hyb_form]
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  have hlen := (mem_support_genList _ n ss hss).1
  change _ ≤ prTrue ((simulateQ (WotsGame.oracles 0 (muInsts (vp := vp) n) ss)
    ((List.finRange n).mapM (chooseUser prims n))).run [] >>= kW A ss)
  have hKc : ∀ us us', List.Forall₂ UAgree us us' → ∀ h, kW A ss (us, h) = kW A ss (us', h) := by
    intro us us' hu h
    simp only [kW, bWotsMU, pksW_agree ss hu, sgnOf_agree hS hu, wotsOutMU_agree hS hu]
  have h1 := (sim_choose hS hlen (List.finRange n) [] (List.nodup_finRange n)
    (fun i _ e he => by simp at he)).bind_left (kW A ss)
  have h2 := couple_all hS ss (List.finRange n) [] (kW A ss) hKc
  rw [prTrue_congr (h1.trans h2).evalDist_eq, runAll_oT hS ss, List.length_finRange, bind_assoc]
  simp only [pure_bind]
  refine prTrue_bind_mono _ _ _ fun tbls htbls => ?_
  have htb := (mem_support_genList _ n tbls htbls).1
  rw [st_eq hS hlen htb]
  simp only [kW, bWotsMU, bind_assoc, pure_bind]
  rw [pksW_eq hS hlen htb,
    implW_eq _ _ fun j u hu m R => sgnOf_users hS j u hu m R]
  exact prTrue_bind_pure_mono _ _ _ fun z _ hz => win_mu hS hlen htb _ hz

end Final

/-- **Multi-user WOTS+ branch.**  The WOTS+ event at the forged user costs one `n`-instance UD,
PRE and TCR advantage on `F`. -/
theorem wotsBranch_mu (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    prTrue (g2MUW n A (atUser evWots)) ≤
      ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
        (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
          SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A))) :=
  (wots_embed_mu hS A).trans (wots_mu prims n pkSeedDist hS (bWotsMU A))

end MultiUser

end Reduction
