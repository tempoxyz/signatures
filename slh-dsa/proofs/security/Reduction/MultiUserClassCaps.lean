import Reduction.MultiUserTcrSplit
import Reduction.TightCaps

/-!
# The tight multi-user bound with per-class TCR caps

`suf_mu_tight_split` (`Reduction/MultiUserTcrSplit.lean`) bounds the multi-user collision branch
by four per-arity `n`-instance SM-TCR games `tcrN (thashArityProblem … a) n`, each with the
shared cap `n · tcrTargets vp`. For one key, `Reduction/TightCaps.lean` lowers the cap of the
arity-`a` class game to `arityTargets vp a`, the number of arity-`a` hash calls of one key
structure (`thashArityProblemT`). This file does the same for `n` keys:

* the arity-`a` class game is `tcrN (thashArityProblemT vp prims pkSeedDist a) n`: `n` instances
  of the single-user tight class game, cap `n · arityTargets vp a` (`tcrArMUT_numTargets`);
* its adversary `bTcrArMUT a A` is `bTcrArMU a A` re-typed (`TightCaps.retype`: same `choose`,
  same `forge`).

**Transfer.** For every seed list the experiment draws (length `n`), the `choose` phase of
`bTcrArMU a A` in the loose game is one draw of the `n` tables followed by the class-`a` part of
the `n` users' honest calls (`bTcrArMU_choose_run`), so it registers exactly
`n · arityTargets vp a` targets (`histS_countP`, `bTcrArMU_targets`). The cap is never reached
early, so the two games answer every query the same way and the experiments are equal
(`TightCaps.experiment_retype_eq_on`, `bTcrArMUT_experiment_eq`). The bound with the tight caps
therefore *equals* the split bound (`tcrSplitSumMUT_eq`); only the assumption is weaker.
The tight cap is attained in every run (`bTcrArMUT_targets_eq_cap`).

Main results: `suf_mu_tight_caps`, `slhdsa_pure_suf_mu_tight_caps`,
`slhdsa_bytes_suf_mu_tight_caps`, `slhdsa_pure_bytes_suf_mu_tight_caps` and the 128s forms
`slhdsa_bytes_suf_mu_tight_caps_128s`, `slhdsa_pure_bytes_suf_mu_tight_caps_128s`; the `n`-user
caps at 128s: `tcrArMUT_cap_128s`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

set_option linter.unusedSectionVars false

/-! ## Generic: lowering the cap when the bound holds on the seeds the experiment draws -/

namespace TightCaps

variable {ι PkSeed Tweak M Y : Type} [DecidableEq Tweak] [DecidableEq M] [DecidableEq Y]

/-- `experiment_retype_eq` with the target bound needed only for public seeds in the support of
the seed generator. -/
theorem experiment_retype_eq_on {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (N : ℕ)
    (hN : N ≤ prob.numTargets) (B : SM_DT_TCR_Adversary prob)
    (h : ∀ pk ∈ support prob.th.seedGen,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles prob pk) B.choose).run ([], [])),
        z.2.1.length ≤ N) :
    SM_DT_TCR_Experiment (retype N B) = SM_DT_TCR_Experiment B := by
  unfold SM_DT_TCR_Experiment
  refine bind_congr_of_forall_mem_support _ fun pk hpk => ?_
  have := run_recap_eq prob N hN pk B.choose ([], []) (h pk hpk)
  exact congrArg (· >>= _) this

/-- **Equality of the advantages** under the hypotheses of `experiment_retype_eq_on`. -/
theorem advantage_retype_eq_on {prob : SM_DT_TCR_Problem ι PkSeed Tweak M Y} (N : ℕ)
    (hN : N ≤ prob.numTargets) (B : SM_DT_TCR_Adversary prob)
    (h : ∀ pk ∈ support prob.th.seedGen,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles prob pk) B.choose).run ([], [])),
        z.2.1.length ≤ N) :
    SM_DT_TCR_Advantage (retype N B) = SM_DT_TCR_Advantage B := by
  unfold SM_DT_TCR_Advantage
  rw [experiment_retype_eq_on N hN B h]

end TightCaps

/-- Membership in the support of a mapped computation, as a hypothesis-level lemma (so that
tactics never unfold the sampler). -/
theorem mem_support_map_exists {α β : Type} (mx : ProbComp α) (f : α → β) (z : β)
    (h : z ∈ support (f <$> mx)) : ∃ x ∈ support mx, f x = z := by
  simp only [support_map, Set.mem_image] at h
  exact h

namespace MultiUser

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The tight class games and their adversaries -/

section Adv

variable (n : ℕ)

variable (vp prims pkSeedDist) in
/-- The arity-`a` tight class game for `n` users has cap `n · arityTargets vp a`. -/
theorem tcrArMUT_numTargets (a : ℕ) :
    (tcrN (thashArityProblemT vp prims pkSeedDist a) n).numTargets = n * arityTargets vp a :=
  rfl

/-- The per-class cap is at most the shared cap. -/
theorem mul_arityTargets_le (vp : ValidatedParams) (a : ℕ) :
    n * arityTargets vp a ≤ n * tcrTargets vp :=
  Nat.mul_le_mul_left n (arityTargets_le_tcrTargets vp a)

variable {n} in
/-- **The arity-`a` multi-user adversary against the tight class game**: `bTcrArMU a A`
re-typed (same `choose`, same `forge`). -/
noncomputable def bTcrArMUT (a : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Adversary (tcrN (thashArityProblemT vp prims pkSeedDist a) n) :=
  TightCaps.retype (prob := tcrN (thashArityProblem vp prims pkSeedDist a) n)
    (n * arityTargets vp a) (bTcrArMU a A)

theorem bTcrArMUT_choose (a : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    (bTcrArMUT a A).choose = (bTcrArMU a A).choose := rfl

theorem bTcrArMUT_forge (a : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    (bTcrArMUT a A).forge = (bTcrArMU a A).forge := rfl

/-- The arity-`a` calls among the `n` users' honest calls: `arityTargets vp a` per user. -/
theorem histS_countP (ss : List prims.PkSeed) (a : ℕ) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims)), k + tbls.length ≤ n →
      (histS n ss k tbls).countP (fun x => decide (x.2.length = a)) =
        tbls.length * arityTargets vp a
  | _, [], _ => by simp [histS]
  | k, tbl :: rest, h => by
    have hk : k < n := by simp at h; omega
    have ih := histS_countP ss a (k + 1) rest (by simp at h ⊢; omega)
    unfold histS
    rw [List.countP_append, ih]
    simp only [hk, ↓reduceDIte, List.countP_map]
    have hc : (fun x : (Fin n × prims.AdrsKey) × List prims.Y => decide (x.2.length = a)) ∘
        tagC ⟨k, hk⟩ = fun c => decide (c.2.length = a) := rfl
    rw [hc, honestCalls_countP, List.length_cons, Nat.succ_mul]
    omega

/-- **The `choose` phase of `bTcrArMU a A` in its loose class game**, for a seed list of length
`n`: draw the `n` tables; the final state is `gState` of the `n` users' honest calls. -/
theorem bTcrArMU_choose_run (hS : Structural vp prims) (a : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) (ss : List prims.PkSeed) (hss : ss.length = n) :
    (simulateQ (SM_DT_TCR_oracles (tcrN (thashArityProblem vp prims pkSeedDist a) n) ss)
        (bTcrArMU a A).choose).run ([], []) =
      (fun tbls => ((tbls, histS n ss 0 tbls),
        TcrSplit.gState (fun xs => xs.length = a) (histS n ss 0 tbls))) <$>
          genList (sampleTable vp prims) n := by
  have h := restrict_choose_run (fun xs : List prims.Y => xs.length = a) (arityDefault prims a)
    (toStandalone (bTcrMUAr (pkSeedDist := pkSeedDist) n A)) ss
  rw [← oracles_tcrN_standalone] at h
  have h' := bTcrMU_choose_run n hS A ss hss
  unfold bTcrArMU
  refine h.trans ?_
  refine (congrArg (· >>= _) h').trans ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbls => ?_
  exact pure_bind _ _

/-- **Targets of `bTcrArMU a A`**: for `n` tables, exactly `n · arityTargets vp a`. -/
theorem bTcrArMU_targets (ss : List prims.PkSeed) (a : ℕ) (tbls : List (SecretTable vp prims))
    (htb : tbls.length = n) :
    (TcrSplit.gState (fun xs : List prims.Y => xs.length = a) (histS n ss 0 tbls)).1.length =
      n * arityTargets vp a := by
  refine (classTargets_length (fun xs : List prims.Y => xs.length = a) _).trans ?_
  rw [histS_countP n ss a 0 tbls (by omega), htb]

/-- `bTcrArMU a A` stays within the tight cap in its loose game, on every seed list the
experiment draws. -/
theorem bTcrArMU_within (hS : Structural vp prims) (a : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    ∀ ss ∈ support (tcrN (thashArityProblem vp prims pkSeedDist a) n).th.seedGen,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles
          (tcrN (thashArityProblem vp prims pkSeedDist a) n) ss) (bTcrArMU a A).choose).run
            ([], [])), z.2.1.length ≤ n * arityTargets vp a := by
  intro ss hss z hz
  have hlen := (mem_support_genList _ n ss hss).1
  rw [bTcrArMU_choose_run n hS a A ss hlen] at hz
  obtain ⟨tbls, htbs, rfl⟩ := mem_support_map_exists _ _ z hz
  exact (bTcrArMU_targets n ss a tbls (mem_support_genList _ n tbls htbs).1).le

-- Unification must not evaluate the target counts nor unfold the adversary.
attribute [local irreducible] arityTargets tcrTargets bTcrArMU in
/-- **Transfer: the experiments are equal.** -/
theorem bTcrArMUT_experiment_eq (hS : Structural vp prims) (a : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Experiment (bTcrArMUT a A) = SM_DT_TCR_Experiment (bTcrArMU a A) :=
  TightCaps.experiment_retype_eq_on (n * arityTargets vp a) (mul_arityTargets_le n vp a)
    (bTcrArMU a A) (bTcrArMU_within n hS a A)

attribute [local irreducible] arityTargets tcrTargets bTcrArMU in
/-- **Transfer: equal advantages.** -/
theorem bTcrArMUT_advantage_eq (hS : Structural vp prims) (a : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Advantage (bTcrArMUT a A) = SM_DT_TCR_Advantage (bTcrArMU a A) :=
  TightCaps.advantage_retype_eq_on (n * arityTargets vp a) (mul_arityTargets_le n vp a)
    (bTcrArMU a A) (bTcrArMU_within n hS a A)

attribute [local irreducible] arityTargets tcrTargets in
/-- **The tight cap is attained**: on every seed list the experiment draws, every run of the
`choose` phase of `bTcrArMUT a A` in its tight game registers exactly `n · arityTargets vp a`
targets. -/
theorem bTcrArMUT_targets_eq_cap (hS : Structural vp prims) (a : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    ∀ ss ∈ support (tcrN (thashArityProblemT vp prims pkSeedDist a) n).th.seedGen,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles
          (tcrN (thashArityProblemT vp prims pkSeedDist a) n) ss) (bTcrArMUT a A).choose).run
            ([], [])),
        z.2.1.length = (tcrN (thashArityProblemT vp prims pkSeedDist a) n).numTargets := by
  intro ss hss z hz
  have hlen := (mem_support_genList _ n ss hss).1
  have hrun := TightCaps.run_recap_eq (tcrN (thashArityProblem vp prims pkSeedDist a) n)
    (n * arityTargets vp a) (mul_arityTargets_le n vp a) ss (bTcrArMU a A).choose ([], [])
    (bTcrArMU_within n hS a A ss hss)
  change z ∈ support ((simulateQ (SM_DT_TCR_oracles (TightCaps.recap
    (tcrN (thashArityProblem vp prims pkSeedDist a) n) (n * arityTargets vp a)) ss)
      (bTcrArMU a A).choose).run ([], [])) at hz
  rw [hrun, bTcrArMU_choose_run n hS a A ss hlen] at hz
  obtain ⟨tbls, htbs, rfl⟩ := mem_support_map_exists _ _ z hz
  exact bTcrArMU_targets n ss a tbls (mem_support_genList _ n tbls htbs).1

/-- The four per-arity `n`-instance SM-TCR terms at their tight caps. -/
noncomputable def tcrSplitSumMUT (A : MUForger vp prims optRand pkSeedDist n) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (bTcrArMUT 1 A) + SM_DT_TCR_Advantage (bTcrArMUT 2 A) +
    SM_DT_TCR_Advantage (bTcrArMUT vp.params.len A) +
      SM_DT_TCR_Advantage (bTcrArMUT vp.params.k A)

/-- **The tight-cap sum equals the split sum.** -/
theorem tcrSplitSumMUT_eq (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    tcrSplitSumMUT n A = tcrSplitSumMU n A := by
  unfold tcrSplitSumMUT tcrSplitSumMU
  rw [bTcrArMUT_advantage_eq n hS 1 A, bTcrArMUT_advantage_eq n hS 2 A,
    bTcrArMUT_advantage_eq n hS vp.params.len A, bTcrArMUT_advantage_eq n hS vp.params.k A]

end Adv

/-! ## The bounds -/

section Headline

/-- **The tight multi-user SUF-CMA bound, with the `Thash` SM-TCR term split by arity and each
class game at cap `n · arityTargets vp a`.** -/
theorem suf_mu_tight_caps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n A) + tcrSplitSumMUT n A +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A))))) := by
  rw [tcrSplitSumMUT_eq n hS A]
  exact suf_mu_tight_split hS n A

/-- **The tight-cap bound for the external pure interface (typed).** -/
theorem slhdsa_pure_suf_mu_tight_caps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : ExtMUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (toInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (toInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (toInternalMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (toInternalMU S)) + tcrSplitSumMUT n (toInternalMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (toInternalMU S)))))) :=
  (external_strong_advantage_le_mu S).trans (suf_mu_tight_caps hS n _)

variable {codec : CoreWireCodec vp.params prims.core}

/-- **The tight-cap bound on byte strings (internal interface, FIPS 205 Alg. 18–20).** -/
theorem slhdsa_bytes_suf_mu_tight_caps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : BytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) + tcrSplitSumMUT n (bytesToTypedMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (suf_mu_tight_caps hS n _)

/-- **The tight-cap bound on byte strings (external pure interface, FIPS 205 Alg. 22/24).** -/
theorem slhdsa_pure_bytes_suf_mu_tight_caps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          tcrSplitSumMUT n (pureBytesToInternalMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage
                (rPreMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage
                (rTcrMU prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (slhdsa_pure_suf_mu_tight_caps hS n _)

end Headline

/-! ## SLH-DSA-SHA2-128s -/

/-- **Caps of the four tight class games for `n` users at SHA2-128s**: `n` times the
single-user caps `thashArityProblemT_cap_128s`
(`F`: `533756792467910173399552 ≈ 2^78.82`; `H`: `528785142244921151848447 ≈ 2^78.81`;
`T_len`: `9241421688590303744 ≈ 2^63.003`; `T_k`: `9223372036854775808 = 2^63`), against the
shared cap `n · 1062560399506556770327551 ≈ n · 2^79.81` of the split bound. -/
theorem tcrArMUT_cap_128s (pkSeedDist : ProbComp Link.prims.PkSeed) (n : ℕ) :
    (tcrN (thashArityProblemT Link.vp Link.prims pkSeedDist 1) n).numTargets =
        n * 533756792467910173399552 ∧
    (tcrN (thashArityProblemT Link.vp Link.prims pkSeedDist 2) n).numTargets =
        n * 528785142244921151848447 ∧
    (tcrN (thashArityProblemT Link.vp Link.prims pkSeedDist Link.vp.params.len) n).numTargets =
        n * 9241421688590303744 ∧
    (tcrN (thashArityProblemT Link.vp Link.prims pkSeedDist Link.vp.params.k) n).numTargets =
        n * 9223372036854775808 ∧
    (tcrN (thashArityProblem Link.vp Link.prims pkSeedDist 1) n).numTargets =
        n * 1062560399506556770327551 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := thashArityProblemT_cap_128s pkSeedDist
  exact ⟨congrArg (n * ·) h1, congrArg (n * ·) h2, congrArg (n * ·) h3, congrArg (n * ·) h4,
    congrArg (n * ·) h5⟩

/-- **The tight-cap multi-user bound for SLH-DSA-SHA2-128s on byte strings (internal
interface)**, uniform seeds. The class caps are `tcrArMUT_cap_128s`. -/
theorem slhdsa_bytes_suf_mu_tight_caps_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : BytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) + tcrSplitSumMUT n (bytesToTypedMU S) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S)))))) :=
  slhdsa_bytes_suf_mu_tight_caps structural_128s n S

/-- **The tight-cap multi-user bound for SLH-DSA-SHA2-128s on byte strings (external pure
interface)**, uniform seeds. -/
theorem slhdsa_pure_bytes_suf_mu_tight_caps_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : PureBytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (pureBytesToInternalMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage
          (bMsgMU n (pureBytesToInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (pureBytesToInternalMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (pureBytesToInternalMU S)) +
          tcrSplitSumMUT n (pureBytesToInternalMU S) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S)))))) :=
  slhdsa_pure_bytes_suf_mu_tight_caps structural_128s n S

end MultiUser

end Reduction
