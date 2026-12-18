import Reduction.MultiUserProblems
import Reduction.WotsUDOn

/-!
# The `n`-user WOTS game as one WOTS game

The WOTS branch of the multi-user bound (`status/MU-TIGHT.md`, piece 6) needs one SM-UD, one
SM-PRE and one SM-TCR advantage for all `n` users, against the `n`-instance problems `udN`,
`preN`, `tcrN` of `Reduction.MultiUserProblems`. This file gets them from the single-seed proofs
over an instance list (`Reduction.WotsUDOn`, `Reduction.WotsFinalOn`) without new hybrids.

`primsMU prims n` is the primitive bundle of `n` users:

* its public seed is the list of the `n` users' seeds;
* user `i`'s copy of an address `a` is `liftAdrs i a`, with layer `a.layer + i · d`; the key of an
  address is `(user, key of the address at its layer mod d)`;
* its `Thash` at key `(i, k)` is `prims.Thash` at the `i`-th seed and key `k`, i.e. the lift
  `thN`, so its WOTS problems are `udN`, `preN`, `tcrN` (`udP_eq`, `preP_eq`, `tcrP_eq`, by `rfl`).

`muInsts n` lists every user's copy of every WOTS instance. Their chain-step tweaks are distinct
(`stepKeyInj_muInsts`): the user part separates users and the key injectivity of `prims`
separates the rest. So the WOTS game of `primsMU` over `muInsts n` is the `n`-user WOTS game, and
`wots_mu` bounds it by one advantage of each `n`-instance problem.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} (prims : Primitives vp.params) (n : ℕ) [NeZero n]

/-! ## Addresses of `n` users -/

variable (vp) in
/-- User `i`'s copy of an address: its layer is shifted by `i · d`. -/
def liftAdrs (i : ℕ) (a : Adrs) : Adrs := { a with layer := a.layer + i * vp.params.d }

variable (vp) in
/-- The user an address belongs to. -/
def adrsUser (a : Adrs) : Fin n := ⟨(a.layer / vp.params.d) % n, Nat.mod_lt _ (NeZero.pos n)⟩

variable (vp) in
/-- An address with its user removed. -/
def stripAdrs (a : Adrs) : Adrs := { a with layer := a.layer % vp.params.d }

theorem adrsUser_liftAdrs (i : Fin n) (a : Adrs) (ha : a.layer < vp.params.d) :
    adrsUser vp n (liftAdrs vp i a) = i := by
  have hd : 0 < vp.params.d := by omega
  ext
  simp only [adrsUser, liftAdrs]
  rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

theorem stripAdrs_liftAdrs (i : ℕ) (a : Adrs) (ha : a.layer < vp.params.d) :
    stripAdrs vp (liftAdrs vp i a) = a := by
  simp only [stripAdrs, liftAdrs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem stripAdrs_of_lt (a : Adrs) (ha : a.layer < vp.params.d) : stripAdrs vp a = a := by
  simp only [stripAdrs, Nat.mod_eq_of_lt ha]

theorem liftAdrs_step (i : ℕ) (a : Adrs) (j t : ℕ) :
    (wotsChainAdrs (liftAdrs vp i a) j).setHashAddress t =
      liftAdrs vp i ((wotsChainAdrs a j).setHashAddress t) := rfl

/-! ## The primitives of `n` users -/

variable [Inhabited prims.Y] [Inhabited prims.PkSeed]
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey]

/-- The primitives of `n` users: seeds are lists of `n` seeds, keys carry the user, and `Thash` at
`(i, k)` is `prims.Thash` at the `i`-th seed and `k` (the lift `collN`). Only `Thash` and the
address key enter the WOTS game; `PRF` and `Hmsg` use the first seed. -/
abbrev primsMU : Primitives vp.params where
  PkSeed := List prims.PkSeed
  SkSeed := prims.SkSeed
  SkPrf := prims.SkPrf
  Y := prims.Y
  AdrsKey := Fin n × prims.AdrsKey
  adrsToKey a := (adrsUser vp n a, prims.adrsToKey (stripAdrs vp a))
  PRF ss := prims.PRF (ss.headD default)
  PRFmsg := prims.PRFmsg
  yToBytes := prims.yToBytes
  Thash := (collN (thashColl vp prims) n).eval ()
  Hmsg R ss := prims.Hmsg R (ss.headD default)

theorem primsMU_Thash (ss : List prims.PkSeed) (i : Fin n) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) (k : prims.AdrsKey) (xs : List prims.Y) :
    (primsMU prims n).Thash ss (i, k) xs = prims.Thash s k xs :=
  collN_eval (thashColl vp prims) n () ss i s hs k xs

/-- All instances of all users: user `i`'s copy of every instance of `wotsInsts vp`. -/
def muInsts : List Adrs :=
  (List.finRange n).flatMap fun i => (wotsInsts vp).map (liftAdrs vp i.val)

theorem muInsts_length : (muInsts (vp := vp) n).length = n * (wotsInsts vp).length := by
  simp [muInsts, List.length_flatMap]

theorem mem_muInsts {a : Adrs} (h : a ∈ muInsts (vp := vp) n) :
    ∃ i : Fin n, ∃ a₀ ∈ wotsInsts vp, a = liftAdrs vp i.val a₀ := by
  simp only [muInsts, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, -, a₀, ha₀, rfl⟩ := h
  exact ⟨i, a₀, ha₀, rfl⟩

/-! ## Structural facts -/

variable {prims}

theorem layer_lt_of_step (hS : Structural vp prims) {a : Adrs} (ha : a ∈ wotsInsts vp) {i t : ℕ}
    (hi : i < vp.params.len) (ht : t < vp.params.w - 1) : a.layer < vp.params.d := by
  simp only [wotsInsts, List.mem_map] at ha
  obtain ⟨pos, -, rfl⟩ := ha
  exact (addressFacts_wotsStepAdrs hS.bounds (pos, ⟨i, hi⟩) ⟨t, ht⟩).layer_lt

theorem stepKey_muInsts (hS : Structural vp prims) (i : Fin n) {a : Adrs} (ha : a ∈ wotsInsts vp)
    {j t : ℕ} (hj : j < vp.params.len) (ht : t < vp.params.w - 1) :
    WotsFinal.stepKey (primsMU prims n) (liftAdrs vp i.val a) j t =
      (i, WotsFinal.stepKey prims a j t) := by
  have hl := layer_lt_of_step hS ha hj ht
  have hl' : ((wotsChainAdrs a j).setHashAddress t).layer < vp.params.d := hl
  simp only [WotsFinal.stepKey, primsMU, liftAdrs_step]
  rw [adrsUser_liftAdrs n i _ hl', stripAdrs_liftAdrs _ _ hl']

theorem stepKeyInj_muInsts (hS : Structural vp prims) :
    WotsOn.StepKeyInj (primsMU prims n) (muInsts (vp := vp) n) := by
  intro a a' ha ha' j j' t t' hj hj' ht ht' h
  obtain ⟨i, a₀, ha₀, rfl⟩ := mem_muInsts n ha
  obtain ⟨i', a₀', ha₀', rfl⟩ := mem_muInsts n ha'
  rw [stepKey_muInsts n hS i ha₀ hj ht, stepKey_muInsts n hS i' ha₀' hj' ht'] at h
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl, rfl⟩ := WotsFinal.stepKey_inj hS ha₀ ha₀' hj hj' ht ht' h2
  exact ⟨rfl, rfl, rfl⟩

theorem structural_primsMU (hS : Structural vp prims) : Structural vp (primsMU prims n) where
  byteLaws := ⟨hS.byteLaws.yToBytes_injective⟩
  keyInj := by
    intro a ha b hb h
    have h2 := (Prod.mk.inj h).2
    rw [stripAdrs_of_lt a ha.layer_lt, stripAdrs_of_lt b hb.layer_lt] at h2
    exact hS.keyInj ha hb h2
  bounds := hS.bounds

/-! ## The WOTS problems of `primsMU` are the `n`-instance problems -/

variable (prims)
variable (pkSeedDist : ProbComp prims.PkSeed)

theorem udP_eq :
    WotsOn.udP (prims := primsMU prims n) (genList pkSeedDist n) (n * wotsChainTargets vp) =
      udN (wotsUdProblem vp prims pkSeedDist) n := rfl

theorem preP_eq :
    WotsOn.preP (prims := primsMU prims n) (genList pkSeedDist n) (n * wotsChainTargets vp) =
      preN (wotsPreProblem vp prims pkSeedDist) n := rfl

theorem tcrP_eq :
    WotsOn.tcrP (prims := primsMU prims n) (genList pkSeedDist n) (n * wotsStepTargets vp) =
      tcrN (wotsTcrProblem vp prims pkSeedDist) n := rfl

/-! ## The bound -/

/-- The SM-UD adversary of all users: `rUdOn` over every user's instances. -/
noncomputable def rUdMU (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_UD_Adversary (udN (wotsUdProblem vp prims pkSeedDist) n) :=
  WotsOn.rUdOn (prims := primsMU prims n) (genList pkSeedDist n) (muInsts (vp := vp) n)
    (n * wotsChainTargets vp) W

/-- The SM-PRE adversary of all users. -/
noncomputable def rPreMU (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_PRE_Adversary (preN (wotsPreProblem vp prims pkSeedDist) n) :=
  WotsOn.rPreOn (prims := primsMU prims n) (genList pkSeedDist n) (muInsts (vp := vp) n)
    (n * wotsChainTargets vp) W

/-- The SM-TCR adversary of all users. -/
noncomputable def rTcrMU (W : WotsGame.Adversary (primsMU prims n)) :
    SM_DT_TCR_Adversary (tcrN (wotsTcrProblem vp prims pkSeedDist) n) :=
  WotsOn.rTcrOn (prims := primsMU prims n) (genList pkSeedDist n) (muInsts (vp := vp) n)
    (n * wotsStepTargets vp) W

theorem wotsInsts_length : (wotsInsts vp).length = wotsInstanceCount vp.params := by
  simp [wotsInsts]

/-- **The `n`-user WOTS game**: one SM-UD, one SM-PRE and one SM-TCR advantage of the
`n`-instance problems on `F`, whatever the number of users. -/
theorem wots_mu (hS : Structural vp prims) (W : WotsGame.Adversary (primsMU prims n)) :
    prTrue (WotsGame.hyb (genList pkSeedDist n) (muInsts (vp := vp) n) 0 W) ≤
      ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * SM_DT_UD_Advantage (rUdMU prims n pkSeedDist W) +
        (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist W) +
          SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist W)) := by
  have hlen : (muInsts (vp := vp) n).length = n * wotsInstanceCount vp.params := by
    rw [muInsts_length, wotsInsts_length]
  have hcapP : (muInsts (vp := vp) n).length * vp.params.len ≤ n * wotsChainTargets vp := by
    rw [hlen, show wotsChainTargets vp = wotsInstanceCount vp.params * vp.params.len from rfl,
      Nat.mul_assoc]
  have hcapT : (muInsts (vp := vp) n).length * vp.params.len * vp.params.w ≤
      n * wotsStepTargets vp := by
    rw [hlen, show wotsStepTargets vp =
      wotsInstanceCount vp.params * vp.params.len * vp.params.w from rfl]
    simp only [Nat.mul_assoc, le_refl]
  have hInj : WotsOn.StepKeyInj (primsMU prims n) (muInsts (vp := vp) n) :=
    stepKeyInj_muInsts n hS
  have h1 := stepWotsUDOn (prims := primsMU prims n) (genList pkSeedDist n) (muInsts n) hInj
    (n * wotsChainTargets vp) hcapP W
  have h2 := stepWotsFinalOn (structural_primsMU n hS) (genList pkSeedDist n) (muInsts n) hInj
    (n * wotsChainTargets vp) (n * wotsStepTargets vp) hcapP hcapT W
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add_left h2 _
    _ = _ := add_comm _ _

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.wots_mu
