import Reduction.MultiUserClassCaps

/-!
# The tight multi-user bound with the chain SM-TCR game at its tight cap

The `n`-user WOTS branch (`Reduction/MultiUserWots.lean`) bounds the chain SM-TCR term by the
advantage of `rTcrMU W` against `tcrN (wotsTcrProblem …) n`, whose cap is
`n · wotsStepTargets vp = n · #inst · len · w`. For one key, `Reduction/TightCaps.lean` lowers the
cap of the chain game to `wotsStepTargetsT vp = #inst · len · (w − 1)` (`wotsTcrProblemT`, `rTcrT`).
This file does the same for `n` keys:

* the `n`-user tight chain game is `tcrN (wotsTcrProblemT vp prims pkSeedDist) n`: `n` instances
  of the single-user tight chain game, cap `n · wotsStepTargetsT vp` (`wotsTcrMUT_numTargets`);
* its adversary `rTcrMUT W` is `rTcrMU W` re-typed (`TightCaps.retype`: same `choose`, same
  `forge`).

**Transfer.** Over any instance list `insts`, every run of the `choose` phase of `rTcrOn` mirrors
a duplicate-free signing history over `insts` and registers `w − 1 − b` targets per chain with
digit `b` of a signed instance, so at most `#insts · len · (w − 1)` targets
(`WotsOn.rTcrOn_targets_le`, the instance-list form of `Resources.rTcr_targets_le`). For the `n`
users, `#muInsts n = n · #inst`, so `rTcrMU W` never has more than `n · wotsStepTargetsT vp`
targets (`rTcrMU_within`). The two games then answer every query the same way and the experiments
are equal (`TightCaps.experiment_retype_eq_on`, `rTcrMUT_experiment_eq`, `rTcrMUT_advantage_eq`).
The bound with the tight WOTS cap therefore *equals* the bound of `suf_mu_tight_caps`; only the
assumption is weaker. In the tight game `rTcrMUT W` stays within the tight cap in every run
(`rTcrMUT_targets_le`). Unlike the class games (`bTcrArMUT_targets_eq_cap`), it does not reach
the cap: a signed instance registers `w − 1 − b` targets per chain with digit `b`, and the checksum
chains keep the sum of the digits of an instance positive, so the count is below `len · (w − 1)`
per instance (not formalized here). As for one key (`rTcrT_targets_le`), only the upper bound is
proved.

Main results: `suf_mu_tight_wcaps`, `slhdsa_pure_suf_mu_tight_wcaps`,
`slhdsa_bytes_suf_mu_tight_wcaps`, `slhdsa_pure_bytes_suf_mu_tight_wcaps` and the 128s forms
`slhdsa_bytes_suf_mu_tight_wcaps_128s`, `slhdsa_pure_bytes_suf_mu_tight_wcaps_128s`; the `n`-user
chain cap at 128s: `wotsTcrMUT_cap_128s`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

set_option linter.unusedSectionVars false

/-! ## Generic: targets of `rTcrOn` over an instance list -/

namespace WotsOn

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]

/-- A duplicate-free signing history over `insts` has at most `#insts` entries. -/
theorem hist_length_le_insts {insts : List Adrs} {hist : List (WotsGame.Entry prims)}
    (hnodup : (hist.map (·.1)).Nodup) (hmem : ∀ e ∈ hist, e.1 ∈ insts) :
    hist.length ≤ insts.length := by
  have h2 : hist.map (·.1) ⊆ insts := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hmem e he
  simpa using (List.subperm_of_subset hnodup h2).length_le

variable (pkSeedDist : ProbComp prims.PkSeed)

/-- **Targets of `rTcrOn` over an instance list.** In every run of
`(rTcrOn pkSeedDist insts cap W).choose` inside its SM-TCR game (any seed, any `W`), the mirrored
history has at most `#insts` entries and the game has accepted at most `#insts · len · (w − 1)`
targets. -/
theorem rTcrOn_targets_le (insts : List Adrs) (cap : ℕ) (hInj : StepKeyInj prims insts)
    (hcapT : insts.length * vp.params.len * vp.params.w ≤ cap) (W : WotsGame.Adversary prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (tcrP pkSeedDist cap) pk)
        (rTcrOn pkSeedDist insts cap W).choose).run ([], [])),
      z.1.2.length ≤ insts.length ∧
        z.2.1.length ≤ insts.length * (vp.params.len * (vp.params.w - 1)) := by
  intro z hz
  have hI : TcrInv insts pk z.1.2 z.2 :=
    (WotsFinal.nested_run _ (WotsFinal.outer (tcrO₂ pkSeedDist cap pk))
      (WotsGame.oracles (vp.params.w - 2) insts pk) (TcrInv insts pk)
      (WotsFinal.sim_step (tcrO₂ pkSeedDist cap pk) (vp.params.w - 2) insts pk
        (tcrStart pkSeedDist) (tcrChainHash pkSeedDist) (wtcrColl pkSeedDist) (TcrInv insts pk)
        (tcr_hcoll pkSeedDist insts cap pk) (tcr_hsign pkSeedDist insts cap hInj hcapT pk))
      W.choose [] ([], [])
      ⟨by simp, by simp, by simp, by simp, by intro j e h; simp at h, by simp, by simp⟩).2 z hz
  have hl := hist_length_le_insts hI.nodup hI.mem
  refine ⟨hl, ?_⟩
  rw [hI.len]
  exact (sum_tcrCount_le _).trans (Nat.mul_le_mul_right _ hl)

end WotsOn

namespace MultiUser

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]

/-! ## The tight `n`-user chain game and its adversary -/

section Adv

variable (n : ℕ) [NeZero n] {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims pkSeedDist) in
/-- The `n`-user tight chain game has cap `n · #inst · len · (w − 1)`. -/
theorem wotsTcrMUT_numTargets :
    (tcrN (wotsTcrProblemT vp prims pkSeedDist) n).numTargets = n * wotsStepTargetsT vp :=
  rfl

/-- The tight `n`-user chain cap is at most the loose one. -/
theorem mul_wotsStepTargetsT_le (vp : ValidatedParams) :
    n * wotsStepTargetsT vp ≤ n * wotsStepTargets vp :=
  Nat.mul_le_mul_left n (wotsStepTargetsT_le vp)

variable (prims pkSeedDist) in
/-- **The chain SM-TCR adversary of all users against the tight game**: `rTcrMU W` re-typed
(same state type, same `choose`, same `forge`). -/
noncomputable def rTcrMUT (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_TCR_Adversary (tcrN (wotsTcrProblemT vp prims pkSeedDist) n) :=
  TightCaps.retype (prob := tcrN (wotsTcrProblem vp prims pkSeedDist) n)
    (n * wotsStepTargetsT vp) (rTcrMU prims n pkSeedDist W)

theorem rTcrMUT_choose (W : WotsGame.Adversary (primsMU prims n)) :
    (rTcrMUT prims n pkSeedDist W).choose = (rTcrMU prims n pkSeedDist W).choose := rfl

theorem rTcrMUT_forge (W : WotsGame.Adversary (primsMU prims n)) :
    (rTcrMUT prims n pkSeedDist W).forge = (rTcrMU prims n pkSeedDist W).forge := rfl

/-- The step instances of all users: `n · #inst · len · (w − 1)` is the tight `n`-user cap. -/
theorem muInsts_steps :
    (muInsts (vp := vp) n).length * (vp.params.len * (vp.params.w - 1)) =
      n * wotsStepTargetsT vp := by
  rw [muInsts_length, wotsStepTargetsT, Nat.mul_assoc]

/-- **`rTcrMU W` stays within the tight cap in its loose game**, for every seed list (in
particular every one the experiment draws). -/
theorem rTcrMU_within (hS : Structural vp prims) (W : WotsGame.Adversary (primsMU prims n)) :
    ∀ ss : List prims.PkSeed,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles
          (tcrN (wotsTcrProblem vp prims pkSeedDist) n) ss) (rTcrMU prims n pkSeedDist W).choose).run
            ([], [])), z.2.1.length ≤ n * wotsStepTargetsT vp := by
  intro ss z hz
  have hcapT : (muInsts (vp := vp) n).length * vp.params.len * vp.params.w ≤
      n * wotsStepTargets vp := by
    rw [muInsts_length, wotsInsts_length, show wotsStepTargets vp =
      wotsInstanceCount vp.params * vp.params.len * vp.params.w from rfl]
    simp only [Nat.mul_assoc, le_refl]
  have h := WotsOn.rTcrOn_targets_le (prims := primsMU prims n) (genList pkSeedDist n)
    (muInsts (vp := vp) n) (n * wotsStepTargets vp) (stepKeyInj_muInsts n hS) hcapT W ss z hz
  exact h.2.trans (muInsts_steps n).le

-- Unification must not evaluate the target counts nor unfold the adversary.
attribute [local irreducible] wotsStepTargets wotsStepTargetsT rTcrMU in
/-- **Transfer: the experiments are equal.** -/
theorem rTcrMUT_experiment_eq (hS : Structural vp prims)
    (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_TCR_Experiment (rTcrMUT prims n pkSeedDist W) =
      SM_DT_TCR_Experiment (rTcrMU prims n pkSeedDist W) :=
  TightCaps.experiment_retype_eq_on (n * wotsStepTargetsT vp) (mul_wotsStepTargetsT_le n vp)
    (rTcrMU prims n pkSeedDist W) fun ss _ => rTcrMU_within n hS W ss

attribute [local irreducible] wotsStepTargets wotsStepTargetsT rTcrMU in
/-- **Transfer: equal advantages.** -/
theorem rTcrMUT_advantage_eq (hS : Structural vp prims)
    (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_TCR_Advantage (rTcrMUT prims n pkSeedDist W) =
      SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist W) :=
  TightCaps.advantage_retype_eq_on (n * wotsStepTargetsT vp) (mul_wotsStepTargetsT_le n vp)
    (rTcrMU prims n pkSeedDist W) fun ss _ => rTcrMU_within n hS W ss

attribute [local irreducible] wotsStepTargets wotsStepTargetsT in
/-- **`rTcrMUT W` stays within the tight cap in the tight game**: in every run of its `choose`
phase, at any seed list, at most `n · #inst · len · (w − 1)` targets are accepted. -/
theorem rTcrMUT_targets_le (hS : Structural vp prims) (W : WotsGame.Adversary (primsMU prims n)) :
    ∀ ss : List prims.PkSeed,
      ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles
          (tcrN (wotsTcrProblemT vp prims pkSeedDist) n) ss) (rTcrMUT prims n pkSeedDist W).choose).run
            ([], [])),
        z.2.1.length ≤ (tcrN (wotsTcrProblemT vp prims pkSeedDist) n).numTargets := by
  intro ss z hz
  have hrun := TightCaps.run_recap_eq (tcrN (wotsTcrProblem vp prims pkSeedDist) n)
    (n * wotsStepTargetsT vp) (mul_wotsStepTargetsT_le n vp) ss (rTcrMU prims n pkSeedDist W).choose
    ([], []) (rTcrMU_within n hS W ss)
  change z ∈ support ((simulateQ (SM_DT_TCR_oracles (TightCaps.recap
    (tcrN (wotsTcrProblem vp prims pkSeedDist) n) (n * wotsStepTargetsT vp)) ss)
      (rTcrMU prims n pkSeedDist W).choose).run ([], [])) at hz
  rw [hrun] at hz
  exact rTcrMU_within n hS W ss z hz

end Adv

/-! ## The bounds -/

section Headline

variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-- **The tight multi-user SUF-CMA bound with every TCR game at its tight cap**: the `Thash`
SM-TCR term split by arity with each class game at cap `n · arityTargets vp a`, and the chain
SM-TCR(`F`) game at cap `n · #inst · len · (w − 1)`. -/
theorem suf_mu_tight_wcaps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n A) + tcrSplitSumMUT n A +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
              SM_DT_TCR_Advantage (rTcrMUT prims n pkSeedDist (bWotsMU A))))) := by
  rw [rTcrMUT_advantage_eq n hS]
  exact suf_mu_tight_caps hS n A

/-- **The tight-cap bound for the external pure interface (typed).** -/
theorem slhdsa_pure_suf_mu_tight_wcaps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : ExtMUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (toInternalMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (toInternalMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (toInternalMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (toInternalMU S)) + tcrSplitSumMUT n (toInternalMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (toInternalMU S))) +
              SM_DT_TCR_Advantage (rTcrMUT prims n pkSeedDist (bWotsMU (toInternalMU S)))))) :=
  (external_strong_advantage_le_mu S).trans (suf_mu_tight_wcaps hS n _)

variable {codec : CoreWireCodec vp.params prims.core}

/-- **The tight-cap bound on byte strings (internal interface, FIPS 205 Alg. 18–20).** -/
theorem slhdsa_bytes_suf_mu_tight_wcaps (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : BytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) + tcrSplitSumMUT n (bytesToTypedMU S) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMUT prims n pkSeedDist (bWotsMU (bytesToTypedMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (suf_mu_tight_wcaps hS n _)

/-- **The tight-cap bound on byte strings (external pure interface, FIPS 205 Alg. 22/24).** -/
theorem slhdsa_pure_bytes_suf_mu_tight_wcaps (hS : Structural vp prims) (n : ℕ) [NeZero n]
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
                (rTcrMUT prims n pkSeedDist (bWotsMU (pureBytesToInternalMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (slhdsa_pure_suf_mu_tight_wcaps hS n _)

end Headline

/-! ## SLH-DSA-SHA2-128s -/

/-- **Cap of the tight chain game for `n` users at SHA2-128s**: `n · 4851746386509909465600 ≈
n · 2^72.04` (`wotsTcrProblemT_cap_128s`), against `n · 5175196145610570096640 ≈ n · 2^72.13`
for the loose game `tcrN (wotsTcrProblem …) n` of `suf_mu_tight_caps`. -/
theorem wotsTcrMUT_cap_128s (pkSeedDist : ProbComp Link.prims.PkSeed) (n : ℕ) :
    (tcrN (wotsTcrProblemT Link.vp Link.prims pkSeedDist) n).numTargets =
        n * 4851746386509909465600 ∧
    (tcrN (wotsTcrProblem Link.vp Link.prims pkSeedDist) n).numTargets =
        n * 5175196145610570096640 := by
  obtain ⟨h1, h2⟩ := wotsTcrProblemT_cap_128s pkSeedDist
  exact ⟨congrArg (n * ·) h1, congrArg (n * ·) h2⟩

/-- **The tight-cap multi-user bound for SLH-DSA-SHA2-128s on byte strings (internal
interface)**, uniform seeds. The class caps are `tcrArMUT_cap_128s`, the chain cap
`wotsTcrMUT_cap_128s`. -/
theorem slhdsa_bytes_suf_mu_tight_wcaps_128s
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
              SM_DT_TCR_Advantage (rTcrMUT Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S)))))) :=
  slhdsa_bytes_suf_mu_tight_wcaps structural_128s n S

/-- **The tight-cap multi-user bound for SLH-DSA-SHA2-128s on byte strings (external pure
interface)**, uniform seeds. -/
theorem slhdsa_pure_bytes_suf_mu_tight_wcaps_128s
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
              SM_DT_TCR_Advantage (rTcrMUT Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (pureBytesToInternalMU S)))))) :=
  slhdsa_pure_bytes_suf_mu_tight_wcaps structural_128s n S

end MultiUser

end Reduction

