import Reduction.MultiUserExternal
import Reduction.VerifyArity

/-!
# The tight multi-user bound with the `Thash` SM-TCR term split by arity

`suf_mu_tight` (`Reduction/MultiUserTight.lean`) has one `n`-instance SM-TCR term
`Adv^{n-TCR}(bTcrMU n A)` on the variable-arity `Thash`, in which a collision between inputs of
different lengths also wins. For one key, `Reduction/HeadlineSplit.lean` splits that term into
four per-arity games (`F`, `H`, `T_len`, `T_k`). This file does the same for `n` keys:

`Adv^{n-TCR}_{Thash|1}(bTcrArMU 1 A) + Adv^{n-TCR}_{Thash|2}(bTcrArMU 2 A)
   + Adv^{n-TCR}_{Thash|len}(bTcrArMU len A) + Adv^{n-TCR}_{Thash|k}(bTcrArMU k A)`.

**Games.** The arity-`a` game is `tcrN (thashArityProblem … a) n`: `n` instances of the
single-user arity-`a` game (`Reduction/TcrSplitFinal.lean`), lifted by `tcrN`
(`Reduction/MultiUserProblems.lean`). Each class is one game across all users; the cap is
`n · tcrTargets vp`, as for the unsplit term.

**Why the split applies.** `tcrMU n = tcrN (standalone thashList N) n` has an empty collection,
so it is the stand-alone problem on `thN thashList n` with cap `n · N` (`toStandalone`,
`oracles_tcrN_standalone`), and `TcrSplit.restrict` applies. The class game of
`thN thashList n` at arity `a` is, by definition, `tcrN (thashArityProblem … a) n`.

**Adversaries.** `bTcrMU` names the first target that collides with the forgery's colliding
input, whatever its arity, so its winning collision can be cross-arity. `bTcrMUAr n A` is
`bTcrMU n A` with that search restricted to targets of the colliding input's arity (same
`choose`). Then `bTcrArMU a A := TcrSplit.restrict (·.length = a) _ (toStandalone (bTcrMUAr n A))`.
The forged user's own colliding target is of the right arity (`verifyCalls_honestCalls_arity`),
so the restricted search still succeeds whenever `bTcrMU`'s does (`coll_wins_split`).

Main results: `coll_mu_split`, `g2MU_le_tight_split`, `suf_mu_tight_split`, and the same bound
for the external pure interface and on byte strings (`slhdsa_pure_suf_mu_tight_split`,
`slhdsa_bytes_suf_mu_tight_split`, `slhdsa_pure_bytes_suf_mu_tight_split`, `…_128s`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

/-! ## `n` instances of a stand-alone problem are a stand-alone problem -/

section Standalone

variable {PkSeed Tweak M Y : Type} [Inhabited Y]

/-- An adversary against `n` instances of a stand-alone SM-TCR problem, as an adversary against
the stand-alone problem on `thN th n` with cap `n · N`: the same program. -/
def toStandalone {th : TweakableHash PkSeed Tweak M Y} {N n : ℕ}
    (B : SM_DT_TCR_Adversary (tcrN (SM_DT_TCR_Problem.standalone th N) n)) :
    SM_DT_TCR_Adversary (SM_DT_TCR_Problem.standalone (thN th n) (n * N)) where
  State := B.State
  choose := B.choose
  forge := B.forge

/-- The two problems have the same oracles (the collection oracle is never called: its query
type is empty). -/
theorem oracles_tcrN_standalone [DecidableEq Tweak] (th : TweakableHash PkSeed Tweak M Y)
    (N n : ℕ) (ss : List PkSeed) :
    SM_DT_TCR_oracles (tcrN (SM_DT_TCR_Problem.standalone th N) n) ss =
      SM_DT_TCR_oracles (SM_DT_TCR_Problem.standalone (thN th n) (n * N)) ss := by
  ext q : 1
  rcases q with q | q | q
  · rfl
  · rfl
  · exact q.1.elim

end Standalone

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The adversaries -/

section Adv

variable (n : ℕ)

/-- `forge`'s answer, restricted to targets of the colliding input's arity: the first such target
the colliding input collides with. -/
noncomputable def tcrOutAr (ss : List prims.PkSeed) (tbls : List (SecretTable vp prims))
    (z : MUOut vp prims) : ℕ × List prims.Y :=
  match collMsg (List.zipWith Prod.mk ss tbls) z with
  | some mm => ((histS n ss 0 tbls).findIdx fun x =>
      decide (x.2.length = mm.length ∧ mm ≠ x.2 ∧
        (tcrMU vp prims pkSeedDist n).th.eval ss x.1 mm =
          (tcrMU vp prims pkSeedDist n).th.eval ss x.1 x.2), mm)
  | none => (0, [])

/-- **The multi-user TCR adversary with an arity-respecting answer**: `bTcrMU n A` (same
`choose`), whose `forge` names only targets of the colliding input's arity. -/
noncomputable def bTcrMUAr (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Adversary (tcrMU vp prims pkSeedDist n) where
  State := List (SecretTable vp prims)
  choose := (bTcrMU (pkSeedDist := pkSeedDist) n A).choose
  forge := fun tbls ss => do
    let users := List.zipWith Prod.mk ss tbls
    let z ← (simulateQ (g2Impl optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
    pure (tcrOutAr (pkSeedDist := pkSeedDist) n ss tbls (z.1, z.2.1))

variable {n} in
/-- **The arity-`a` multi-user SM-TCR adversary**: `bTcrMUAr n A`, with its hash calls of arity
`a` sent to the challenge oracle and the others to the collection oracle
(`TcrSplit.restrict`). -/
noncomputable def bTcrArMU (a : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Adversary (tcrN (thashArityProblem vp prims pkSeedDist a) n) :=
  TcrSplit.restrict (fun xs => xs.length = a) (arityDefault prims a)
    (toStandalone (bTcrMUAr (pkSeedDist := pkSeedDist) n A))

/-- The four per-arity `n`-instance SM-TCR terms: `F`, `H`, `T_len`, `T_k`. -/
noncomputable def tcrSplitSumMU (A : MUForger vp prims optRand pkSeedDist n) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (bTcrArMU 1 A) + SM_DT_TCR_Advantage (bTcrArMU 2 A) +
    SM_DT_TCR_Advantage (bTcrArMU vp.params.len A) +
      SM_DT_TCR_Advantage (bTcrArMU vp.params.k A)

variable (vp prims pkSeedDist) in
/-- The arity-`a` class game shares the cap `n · tcrTargets vp` of the unsplit term. -/
theorem tcrArMU_numTargets (a : ℕ) :
    (tcrN (thashArityProblem vp prims pkSeedDist a) n).numTargets = n * tcrTargets vp := rfl

theorem sum_aritiesMU_eq (A : MUForger vp prims optRand pkSeedDist n) :
    ∑ i, SM_DT_TCR_Advantage (bTcrArMU (arities vp i) A) = tcrSplitSumMU n A := by
  rw [Fin.sum_univ_four]
  rfl

end Adv

/-! ## The collision branch, split -/

section Bound

variable (n : ℕ)

/-- **The deterministic core.** If the forgery's verification collides with the forged user's
honest structure, then `bTcrMUAr`'s answer wins its game by a collision of one of the arities
`1, 2, len, k`. -/
theorem coll_wins_split (hS : Structural vp prims) (ss : List prims.PkSeed)
    (tbls : List (SecretTable vp prims)) (hss : ss.length = n) (htb : tbls.length = n)
    (z : MUOut vp prims) (h : atUser evColl (List.zipWith Prod.mk ss tbls) z = true) :
    ∃ i : Fin 4, TcrSplit.winIn (thN (thashList vp prims pkSeedDist) n)
      (fun xs => xs.length = arities vp i)
      (ss, histS n ss 0 tbls, tcrOutAr (pkSeedDist := pkSeedDist) n ss tbls z) = true := by
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold atUser at h
  dsimp only at h
  cases hu : (List.zipWith Prod.mk ss tbls)[j]? with
  | none => rw [hu] at h; simp at h
  | some u =>
    cases σ with
    | none => rw [hu] at h; simp at h
    | some sig =>
      rw [hu] at h
      dsimp only at h
      unfold evColl at h
      obtain ⟨⟨idx, mm⟩, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨c, hcv, t, ht, hmm, hkey, hne, heq⟩ := findCollision_spec _ _ _ idx mm hf
      obtain ⟨hlen, i, hi⟩ := verifyCalls_honestCalls_arity hS u.2 u.1 _ m sig c hcv t
        (List.mem_of_getElem? ht) hkey
      have hc : collMsg (List.zipWith Prod.mk ss tbls) (((j, m), some sig), log) = some mm := by
        unfold collMsg
        dsimp only
        rw [hu]
        dsimp only
        unfold pkOfT
        rw [hf]
        rfl
      rw [List.getElem?_zipWith] at hu
      obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, ss[j]? = some a ∧ tbls[j]? = some b ∧ (a, b) = u := by
        revert hu
        cases ss[j]? <;> cases tbls[j]? <;> simp
      have hjs : j < ss.length := (List.getElem?_eq_some_iff.1 ha).1
      have hjt : j < tbls.length := (List.getElem?_eq_some_iff.1 hb).1
      have hjn : j < n := by omega
      have hgd : ss.getD j default = a := by
        rw [List.getD_eq_getElem?_getD, ha]; rfl
      have htb' : tbls[j] = b := by
        rw [List.getElem?_eq_getElem hjt] at hb
        exact Option.some.inj hb
      have hmem : tagC ⟨j, hjn⟩ t ∈ histS n ss 0 tbls := by
        have := mem_histS n ss 0 tbls j hjt (by omega) t (by
          rw [Nat.zero_add, hgd, htb']
          exact List.mem_of_getElem? ht)
        simpa using this
      have hev : ∀ key xs, (tcrMU vp prims pkSeedDist n).th.eval ss (⟨j, hjn⟩, key) xs =
          prims.Thash a key xs := by
        intro key xs
        simp [tcrMU, tcrN, thN, tcrProblem, SM_DT_TCR_Problem.standalone, thashList, ha]
      have hmlen : mm.length = arities vp i := by rw [hmm, hlen, hi]
      have hex : ∃ x ∈ histS n ss 0 tbls, (fun x => decide (x.2.length = mm.length ∧ mm ≠ x.2 ∧
          (tcrMU vp prims pkSeedDist n).th.eval ss x.1 mm =
            (tcrMU vp prims pkSeedDist n).th.eval ss x.1 x.2)) x = true := by
        refine ⟨_, hmem, ?_⟩
        simp only [tagC, hev, decide_eq_true_eq]
        exact ⟨by rw [hmm, hlen], hmm ▸ hne, hmm ▸ heq⟩
      have hlt := List.findIdx_lt_length_of_exists hex
      have hP := List.findIdx_getElem (w := hlt)
      simp only [decide_eq_true_eq] at hP
      refine ⟨i, ?_⟩
      unfold tcrOutAr
      rw [hc]
      unfold TcrSplit.winIn
      dsimp only
      rw [List.getElem?_eq_getElem hlt]
      dsimp only
      simp only [decide_eq_true_eq]
      exact ⟨hP.1.trans hmlen, hmlen, hP.2.1, hP.2.2⟩

/-- **Multi-user collision branch, split by arity.** -/
theorem coll_mu_split (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    prTrue (g2MUW n A (atUser evColl)) ≤ tcrSplitSumMU n A := by
  rw [← sum_aritiesMU_eq]
  let E : TcrSplit.Raw (List prims.PkSeed) (Fin n × prims.AdrsKey) prims.Y → Bool := fun r =>
    decide (∃ i : Fin 4, TcrSplit.winIn (thN (thashList vp prims pkSeedDist) n)
      (fun xs => xs.length = arities vp i) r = true)
  have hsum := TcrSplit.prEvent_le_sum_restrict
    (fun (i : Fin 4) (xs : List prims.Y) => xs.length = arities vp i)
    (fun i => arityDefault prims (arities vp i))
    (toStandalone (bTcrMUAr (pkSeedDist := pkSeedDist) n A)) E
    (fun r hr => by simpa [E] using hr)
  refine le_trans ?_ hsum
  rw [prTrue_g2MUW_eq]
  change _ ≤ prTrue (E <$> TcrSplit.raw _)
  unfold TcrSplit.raw
  simp only [map_bind, map_pure]
  change _ ≤ prTrue (genList pkSeedDist n >>= _)
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  have hlen := (mem_support_genList _ n ss hss).1
  rw [← oracles_tcrN_standalone]
  change _ ≤ prTrue ((simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
    (bTcrMU (pkSeedDist := pkSeedDist) n A).choose).run ([], []) >>= _)
  rw [bTcrMU_choose_run n hS A ss hlen]
  refine le_of_le_of_eq ?_ (congrArg prTrue (bind_map_left _ _ _).symm)
  refine prTrue_bind_mono _ _ _ fun tbls htbs => ?_
  have htl := (mem_support_genList _ n tbls htbs).1
  change _ ≤ prTrue (((simulateQ (g2Impl optRand n (List.zipWith Prod.mk ss tbls))
    (A.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)))).run ([], ∅) >>= fun z =>
      pure (tcrOutAr (pkSeedDist := pkSeedDist) n ss tbls (z.1, z.2.1))) >>= _)
  simp only [bind_assoc, pure_bind]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  rw [prTrue_pure, prTrue_pure]
  by_cases h : atUser evColl (List.zipWith Prod.mk ss tbls) (z.1, z.2.1) = true
  · have hw := coll_wins_split (pkSeedDist := pkSeedDist) n hS ss tbls hlen htl _ h
    have hE : E (ss, histS n ss 0 tbls, tcrOutAr (pkSeedDist := pkSeedDist) n ss tbls
        (z.1, z.2.1)) = true := by simpa [E] using hw
    rw [ite_eq_left h, hE]
    rfl
  · rw [ite_eq_right h]
    exact zero_le

end Bound

/-! ## The bounds -/

section Headline

/-- `G2` for `n` users, with the collision branch split by arity. -/
theorem g2MU_le_tight_split (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[g2MU n A] {true} ≤
      (KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
        advantage (bOpenPreMU n A) + tcrSplitSumMU n A +
        (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
            SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
          (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
            SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A)))) :=
  (g2MU_le_events hS n A).trans <|
    add_le_add (add_le_add (add_le_add (itsr_mu n A) (open_mu n hS A)) (coll_mu_split n hS A))
      (wotsBranch_mu hS A)

/-- **The tight multi-user SUF-CMA bound, with the `Thash` SM-TCR term split by arity.** -/
theorem suf_mu_tight_split (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n A) + tcrSplitSumMU n A +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A))))) := by
  refine (mu_prf_hops hS n A).trans ?_
  calc 𝒟[g2MU n A] {true} + (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A)
      = (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
          (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) + 𝒟[g2MU n A] {true} := by
        ring
    _ ≤ _ := add_le_add le_rfl (g2MU_le_tight_split hS n A)

/-- **The split bound for the external pure interface (typed).** -/
theorem slhdsa_pure_suf_mu_tight_split (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : ExtMUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (toInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (toInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (toInternalMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (toInternalMU S)) + tcrSplitSumMU n (toInternalMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (toInternalMU S)))))) :=
  (external_strong_advantage_le_mu S).trans (suf_mu_tight_split hS n _)

variable {codec : CoreWireCodec vp.params prims.core}

/-- **The split bound on byte strings (internal interface, FIPS 205 Alg. 18–20).** -/
theorem slhdsa_bytes_suf_mu_tight_split (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : BytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) + tcrSplitSumMU n (bytesToTypedMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (suf_mu_tight_split hS n _)

/-- **The split bound on byte strings (external pure interface, FIPS 205 Alg. 22/24).** -/
theorem slhdsa_pure_bytes_suf_mu_tight_split (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          tcrSplitSumMU n (pureBytesToInternalMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage
                (rPreMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage
                (rTcrMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (slhdsa_pure_suf_mu_tight_split hS n _)

end Headline

/-! ## SLH-DSA-SHA2-128s -/

/-- **The split multi-user bound for SLH-DSA-SHA2-128s on byte strings (internal interface)**,
uniform seeds. The four arities are `1, 2, 35, 14` (`arities_injective_128s`). -/
theorem slhdsa_bytes_suf_mu_tight_split_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : BytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) + tcrSplitSumMU n (bytesToTypedMU S) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S)))))) :=
  slhdsa_bytes_suf_mu_tight_split structural_128s n S

/-- **The split multi-user bound for SLH-DSA-SHA2-128s on byte strings (external pure
interface)**, uniform seeds. -/
theorem slhdsa_pure_bytes_suf_mu_tight_split_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage
          (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          tcrSplitSumMU n (pureBytesToInternalMU S) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S)))))) :=
  slhdsa_pure_bytes_suf_mu_tight_split structural_128s n S

end MultiUser

end Reduction
