import PQ.Interactive.ApproxExtra
import Integration.SlhDsaAll

/-!
# Quantum two-phase adversaries from classical ones (integration)

NOT part of the default target; checked by `scripts/check-integration.sh`.

A reduction adversary whose first phase does not run the forger keeps that phase classical; its
second phase becomes a quantum machine. `qUdOfClassical`, `qPreOfClassical`, `qTcrFVOfClassical`,
`qDsprFVOfClassical` build such adversaries for SM-DT-UD, SM-DT-PRE and the source-final-validity
SM-DT-TCR and SM-DT-DSPR games (`qTcrOfClassical`, `Integration/SlhDsaQuantumTight.lean`, does it
for SM-DT-TCR). The `toClassicalWith_…` lemmas identify the `s`-approximant: it is the classical
adversary `B'` as soon as the phases agree, the second one up to classicalisation. They take the
two classical adversaries as separate arguments, so that applying them never asks Lean to compare
two concrete forgers.

`toProbCompWith_wrapL`, `toProbCompCWith_closeL`: classicalisation of a quantum machine run behind
a harness "forward uniform sampling + `impl'`".
-/

open OracleComp OracleSpec ENNReal PQ.Interactive
open scoped ComplexOrder

namespace Reduction

open TweakableHash

variable {W : Type} [Fintype W] {ι PkSeed Tweak M M' Y : Type}

/-- A quantum SM-DT-UD adversary from a classical one: the classical state type and `pick` phase
are kept, the `distinguish` phase is a quantum machine. -/
def qUdOfClassical {P : SM_DT_UD_Problem ι PkSeed Tweak M M' Y} (B : SM_DT_UD_Adversary P)
    (qd : B.State → PkSeed → Closed W Bool) (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef)
    (h₂ : ρ₀.trace = 1) : QSM_DT_UD_Adversary W P where
  State := B.State
  pick := B.pick
  distinguish := qd
  ρ₀ := ρ₀
  posSemidef := h₁
  trace_eq_one := h₂

theorem toClassicalWith_qUdOfClassical (s : Sampler W) {P : SM_DT_UD_Problem ι PkSeed Tweak M M' Y}
    (B B' : SM_DT_UD_Adversary P) (qd : B.State → PkSeed → Closed W Bool) (ρ₀ : Matrix W W ℂ)
    (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1) (hS : B.State = B'.State) (hc : HEq B.pick B'.pick)
    (hd : HEq (fun st pk => toProbCompCWith s (qd st pk) ρ₀) B'.distinguish) :
    (qUdOfClassical B qd ρ₀ h₁ h₂).toClassicalWith s = B' := by
  obtain ⟨S, c, f⟩ := B
  obtain ⟨S', c', f'⟩ := B'
  cases hS
  cases hc
  cases hd
  rfl

/-- A quantum SM-DT-PRE adversary from a classical one. -/
def qPreOfClassical {P : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y} (B : SM_DT_PRE_Adversary P)
    (qi : B.State → PkSeed → Closed W (ℕ × M')) (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef)
    (h₂ : ρ₀.trace = 1) : QSM_DT_PRE_Adversary W P where
  State := B.State
  choose := B.choose
  invert := qi
  ρ₀ := ρ₀
  posSemidef := h₁
  trace_eq_one := h₂

theorem toClassicalWith_qPreOfClassical (s : Sampler W)
    {P : SM_DT_PRE_Problem ι PkSeed Tweak M M' Y} (B B' : SM_DT_PRE_Adversary P)
    (qi : B.State → PkSeed → Closed W (ℕ × M')) (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef)
    (h₂ : ρ₀.trace = 1) (hS : B.State = B'.State) (hc : HEq B.choose B'.choose)
    (hi : HEq (fun st pk => toProbCompCWith s (qi st pk) ρ₀) B'.invert) :
    (qPreOfClassical B qi ρ₀ h₁ h₂).toClassicalWith s = B' := by
  obtain ⟨S, c, f⟩ := B
  obtain ⟨S', c', f'⟩ := B'
  cases hS
  cases hc
  cases hi
  rfl

/-- A quantum source-final-validity SM-DT-TCR adversary from a classical one. -/
def qTcrFVOfClassical {P : SM_DT_TCR_SourceFinalValidity.Problem ι PkSeed Tweak M Y}
    (B : SM_DT_TCR_SourceFinalValidity.Adversary P) (qf : B.State → PkSeed → Closed W (ℕ × M))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1) : QTcrFV_Adversary W P where
  State := B.State
  choose := B.choose
  forge := qf
  ρ₀ := ρ₀
  posSemidef := h₁
  trace_eq_one := h₂

theorem toClassicalWith_qTcrFVOfClassical (s : Sampler W)
    {P : SM_DT_TCR_SourceFinalValidity.Problem ι PkSeed Tweak M Y}
    (B B' : SM_DT_TCR_SourceFinalValidity.Adversary P) (qf : B.State → PkSeed → Closed W (ℕ × M))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1) (hS : B.State = B'.State)
    (hc : HEq B.choose B'.choose)
    (hf : HEq (fun st pk => toProbCompCWith s (qf st pk) ρ₀) B'.forge) :
    (qTcrFVOfClassical B qf ρ₀ h₁ h₂).toClassicalWith s = B' := by
  obtain ⟨S, c, f⟩ := B
  obtain ⟨S', c', f'⟩ := B'
  cases hS
  cases hc
  cases hf
  rfl

/-- A quantum source-final-validity SM-DT-DSPR adversary from a classical one. -/
def qDsprFVOfClassical {P : SM_DT_DSPR_SourceFinalValidity.Problem ι PkSeed Tweak M Y}
    (B : SM_DT_DSPR_SourceFinalValidity.Adversary P) (qg : B.State → PkSeed → Closed W (ℕ × Bool))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1) : QDsprFV_Adversary W P where
  State := B.State
  choose := B.choose
  guess := qg
  ρ₀ := ρ₀
  posSemidef := h₁
  trace_eq_one := h₂

theorem toClassicalWith_qDsprFVOfClassical (s : Sampler W)
    {P : SM_DT_DSPR_SourceFinalValidity.Problem ι PkSeed Tweak M Y}
    (B B' : SM_DT_DSPR_SourceFinalValidity.Adversary P)
    (qg : B.State → PkSeed → Closed W (ℕ × Bool)) (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef)
    (h₂ : ρ₀.trace = 1) (hS : B.State = B'.State) (hc : HEq B.choose B'.choose)
    (hg : HEq (fun st pk => toProbCompCWith s (qg st pk) ρ₀) B'.guess) :
    (qDsprFVOfClassical B qg ρ₀ h₁ h₂).toClassicalWith s = B' := by
  obtain ⟨S, c, f⟩ := B
  obtain ⟨S', c', f'⟩ := B'
  cases hS
  cases hc
  cases hg
  rfl

variable {ι₁ κ₁ τ α : Type} {spec : OracleSpec ι₁} {spec' : OracleSpec κ₁}

/-- `toProbCompWith_wrap` for a harness "forward uniform sampling + `impl'`". -/
theorem toProbCompWith_wrapL (s : Sampler W)
    (impl' : QueryImpl spec (StateT τ (OracleComp (unifSpec + spec'))))
    (X : QOC W (unifSpec + spec) α) (t : τ) (ρ : Matrix W W ℂ) :
    toProbCompWith s (wrap ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec'))).liftTarget
        (StateT τ (OracleComp (unifSpec + spec'))) + impl') X t) ρ =
      (simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec'))).liftTarget
        (StateT τ (OracleComp (unifSpec + spec'))) + impl') (toProbCompWith s X ρ)).run t :=
  toProbCompWith_wrap _ _ (forwardsUnifB_ofLift_add _) _ _ _

/-- `toProbCompCWith_close` for a harness "forward uniform sampling + `impl'`". -/
theorem toProbCompCWith_closeL (s : Sampler W) (impl' : QueryImpl spec (StateT τ ProbComp))
    (X : QOC W (unifSpec + spec) α) (t : τ) (ρ : Matrix W W ℂ) :
    toProbCompCWith s (close ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) +
        impl') X t) ρ =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + impl')
        (toProbCompWith s X ρ)).run t :=
  toProbCompCWith_close _ _ (forwardsUnif_ofLift_add _) _ _ _

end Reduction
