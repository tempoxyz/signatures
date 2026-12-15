import Reduction.MultiUserSplit

/-!
# `n`-instance hash problems and the seed-collision term

The tight multi-user bound (`status/MU-TIGHT.md`) charges each tweakable-hash term once, as one
`n`-instance advantage: the challenger draws `n` independent public seeds, a target names its
instance, and a win on any instance counts. This is the same move as `listPrf` for the PRF terms.

The `n`-instance problems are not new games. `thN th n` is the tweakable hash with public seed
a list of `n` seeds and tweak `(i, t)`, which evaluates `th` at the `i`-th seed and tweak `t`;
`collN` lifts a collection the same way. Lifting a VCVio problem through them (`tcrN`,
`openPreN`, `udN`, `preN`) gives a problem of the same VCVio type, so the `n`-instance advantage
is that type's advantage, and its game, oracles and lemmas apply unchanged. The tweak-freshness
discipline of the games is per `(i, t)`, so distinct instances may reuse a tweak, as distinct
users of SLH-DSA do. The target cap is `n` times the single-instance cap, shared by all instances.

ITSR stays single-instance (piece 3). Its target inputs carry the public key, so it needs only
`seedColl d n`, the probability that two of `n` draws of `d` are equal; `seedColl_le` bounds it by
`C(n, 2) · p` when every seed has probability at most `p`.
-/

open OracleComp OracleSpec ENNReal TweakableHash

namespace Reduction

namespace MultiUser

/-! ## The `n`-fold tweakable hash -/

section Lift

variable {ι PkSeed Tweak M M' Y : Type} [Inhabited Y]

/-- `n` instances of `th` as one tweakable hash: the public seed is a list of `n` seeds, the tweak
`(i, t)` selects the `i`-th seed. -/
def thN (th : TweakableHash PkSeed Tweak M Y) (n : ℕ) :
    TweakableHash (List PkSeed) (Fin n × Tweak) M Y where
  seedGen := genList th.seedGen n
  eval ss t m := match ss[t.1.val]? with
    | some s => th.eval s t.2 m
    | none => default

/-- `n` instances of a collection, lifted as `thN`. -/
def collN (c : TweakableHashCollection ι PkSeed Tweak Y) (n : ℕ) :
    TweakableHashCollection ι (List PkSeed) (Fin n × Tweak) Y where
  Msg := c.Msg
  eval i ss t m := match ss[t.1.val]? with
    | some s => c.eval i s t.2 m
    | none => default

theorem thN_eval (th : TweakableHash PkSeed Tweak M Y) (n : ℕ) (ss : List PkSeed) (i : Fin n)
    (s : PkSeed) (hs : ss[i.val]? = some s) (t : Tweak) (m : M) :
    (thN th n).eval ss (i, t) m = th.eval s t m := by
  simp [thN, hs]

theorem collN_eval (c : TweakableHashCollection ι PkSeed Tweak Y) (n : ℕ) (j : ι)
    (ss : List PkSeed) (i : Fin n) (s : PkSeed) (hs : ss[i.val]? = some s) (t : Tweak)
    (m : c.Msg j) : (collN c n).eval j ss (i, t) m = c.eval j s t m := by
  simp [collN, hs]

/-- `n`-instance SM-DT-TCR. -/
def tcrN (p : SM_DT_TCR_Problem ι PkSeed Tweak M Y) (n : ℕ) :
    SM_DT_TCR_Problem ι (List PkSeed) (Fin n × Tweak) M Y where
  th := thN p.th n
  thColl := collN p.thColl n
  numTargets := n * p.numTargets

/-- `n`-instance SM-DT-OpenPRE (source final validity). -/
def openPreN (p : SM_DT_OpenPRE_SourceFinalValidity.Problem ι PkSeed Tweak M Y) (n : ℕ) :
    SM_DT_OpenPRE_SourceFinalValidity.Problem ι (List PkSeed) (Fin n × Tweak) M Y where
  th := thN p.th n
  inputGen := p.inputGen
  thColl := collN p.thColl n
  numTargets := n * p.numTargets

/-- `n`-instance SM-DT-UD. -/
def udN (p : SM_DT_UD_Problem ι PkSeed Tweak M M' Y) (n : ℕ) :
    SM_DT_UD_Problem ι (List PkSeed) (Fin n × Tweak) M M' Y where
  th := thN p.th n
  emb := p.emb
  emb_injective := p.emb_injective
  inputGen := p.inputGen
  outputGen := p.outputGen
  thColl := collN p.thColl n
  numTargets := n * p.numTargets

/-- `n`-instance SM-DT-PRE. -/
def preN (p : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y) (n : ℕ) :
    SM_DT_PRE_Problem ι (List PkSeed) (Fin n × Tweak) M M' Y where
  th := thN p.th n
  emb := p.emb
  emb_injective := p.emb_injective
  thColl := collN p.thColl n
  numTargets := n * p.numTargets

/-- At one instance the lift is the problem itself, up to the tweak's user index. -/
theorem thN_one_eval (th : TweakableHash PkSeed Tweak M Y) (s : PkSeed) (t : Tweak) (m : M) :
    (thN th 1).eval [s] (0, t) m = th.eval s t m := rfl

end Lift

/-! ## Probability bookkeeping -/

section Bound

variable {α : Type}

theorem prTrue_bind_le_const (oa : ProbComp α) (f : α → ProbComp Bool) (c : ℝ≥0∞)
    (h : ∀ x ∈ support oa, prTrue (f x) ≤ c) : prTrue (oa >>= f) ≤ c := by
  let : MeasurableSpace α := ⊤
  rw [prTrue_bind]
  calc _ ≤ ∫⁻ _, c ∂𝒟[oa] :=
        MeasureTheory.lintegral_mono_ae (evalDist.ae_of_forall_mem_support oa _ .of_discrete h)
    _ = c * 𝒟[oa] Set.univ := MeasureTheory.lintegral_const c
    _ ≤ c * 1 := by gcongr; exact MeasureTheory.prob_le_one
    _ = c := mul_one c

/-- A trailing computation whose result is ignored does not raise a probability. -/
theorem prTrue_bind_drop {β : Type} (oa : ProbComp α) (ob : α → ProbComp β) (b : α → Bool) :
    prTrue (oa >>= fun x => ob x >>= fun _ => pure (b x)) ≤
      prTrue (oa >>= fun x => pure (b x)) :=
  prTrue_bind_mono _ _ _ fun _ _ => prTrue_bind_le_const _ _ _ fun _ _ => le_rfl

end Bound

/-! ## The seed-collision term -/

section SeedColl

variable {S : Type} [DecidableEq S]

/-- **Seed collision**: the probability that two of `n` independent draws of `d` are equal. -/
noncomputable def seedColl (d : ProbComp S) (n : ℕ) : ℝ≥0∞ :=
  prTrue (genList d n >>= fun ss => pure (!decide ss.Nodup))

/-- A fixed value is among `k` draws with probability at most `k · p`. -/
theorem pr_mem_genList_le (d : ProbComp S) (p : ℝ≥0∞)
    (hp : ∀ s, prTrue (d >>= fun y => pure (decide (y = s))) ≤ p) (x : S) :
    ∀ k : ℕ, prTrue (genList d k >>= fun ys => pure (decide (x ∈ ys))) ≤ k * p
  | 0 => by simp [genList, prTrue_pure]
  | k + 1 => by
    rw [genList_succ]
    simp only [bind_assoc, pure_bind]
    have h1 := prTrue_bind_le_add d
      (fun y => genList d k >>= fun ys => pure (decide (x ∈ y :: ys)))
      (fun y => genList d k >>= fun _ => pure (decide (y = x)))
      (fun y => genList d k >>= fun ys => pure (decide (x ∈ ys)))
      (fun y _ => prTrue_bind_pure_le_add _ _ _ _ fun ys _ h => by
        simp only [List.mem_cons, decide_eq_true_eq] at h ⊢
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h)
    refine h1.trans ?_
    have h2 := (prTrue_bind_drop d (fun _ => genList d k) (fun y => decide (y = x))).trans (hp x)
    have h3 := prTrue_bind_le_const d _ _ fun _ _ => pr_mem_genList_le d p hp x k
    calc _ ≤ p + k * p := add_le_add h2 h3
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * p := by push_cast; ring

/-- **Seed-collision bound**: if every value has probability at most `p` under `d`, two of `n`
draws coincide with probability at most `C(n, 2) · p`. -/
theorem seedColl_le (d : ProbComp S) (p : ℝ≥0∞)
    (hp : ∀ s, prTrue (d >>= fun y => pure (decide (y = s))) ≤ p) :
    ∀ n : ℕ, seedColl d n ≤ (n.choose 2 : ℕ) * p
  | 0 => by simp [seedColl, genList, prTrue_pure]
  | k + 1 => by
    unfold seedColl
    rw [genList_succ]
    simp only [bind_assoc, pure_bind]
    have h1 := prTrue_bind_le_add d
      (fun y => genList d k >>= fun ys => pure (!decide (y :: ys).Nodup))
      (fun y => genList d k >>= fun ys => pure (decide (y ∈ ys)))
      (fun _ => genList d k >>= fun ys => pure (!decide ys.Nodup))
      (fun y _ => prTrue_bind_pure_le_add _ _ _ _ fun ys _ h => by
        simp only [List.nodup_cons, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
          decide_eq_true_eq] at h ⊢
        by_cases hy : y ∈ ys
        · exact Or.inl hy
        · exact Or.inr (h hy))
    refine h1.trans ?_
    have h2 := prTrue_bind_le_const d _ _ fun y _ => pr_mem_genList_le d p hp y k
    have h3 := prTrue_bind_le_const d _ _ fun _ _ => seedColl_le d p hp k
    calc _ ≤ k * p + (k.choose 2 : ℕ) * p := add_le_add h2 h3
      _ = ((k + 1).choose 2 : ℕ) * p := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        push_cast
        ring

end SeedColl

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.seedColl_le
