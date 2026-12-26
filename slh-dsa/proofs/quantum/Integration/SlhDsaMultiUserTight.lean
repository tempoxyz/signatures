import PQ.Interactive.ApproxExtra
import Integration.SlhDsaAll
import Reduction.MultiUserWotsCaps

/-!
# The tight multi-user bound against quantum forgers

NOT part of the default target; checked by `scripts/check-integration.sh`.

`security/Reduction/MultiUserWotsCaps.lean` proves the tight `n`-user SUF-CMA bound
`suf_mu_tight_wcaps` for classical forgers. This file proves it for every quantum forger `Q`
against `n` users (`QMUForger`: a quantum machine with classical signing queries, arbitrary
amplitudes). Every term of the bound is the quantum advantage of an explicit quantum machine that
runs `Q` once inside the classical code of the corresponding classical reduction adversary:

| term of `suf_mu_tight_wcaps` | classical adversary | quantum machine |
|---|---|---|
| `n`-key PRF | `bMU n A` | `qbMU Q` |
| `n`-key PRF_msg | `bMsgMU n A` | `qbMsgMU Q` |
| ITSR | `bItsrMU n A` | `qbItsrMU Q` |
| `n`-instance OpenPRE(F) | `bOpenPreMU n A` | split: `qToDsprMU Q`, `qToTcrMU Q` |
| `n`-instance SM-TCR, arity class `a` | `bTcrArMUT a A` | `qbTcrArMUT a Q` |
| `n`-instance SM-UD(F) | `rUdMU (bWotsMU A)` | `qrUdMU Q` |
| `n`-instance SM-PRE(F) | `rPreMU (bWotsMU A)` | `qrPreMU Q` |
| `n`-instance SM-TCR(F), tight cap | `rTcrMUT (bWotsMU A)` | `qrTcrMUT Q` |

The seed-collision term `seedColl pkSeedDist n` is a number. There is no quantum OpenPRE game:
as for one key (`Integration/SlhDsaQuantum.lean`), the OpenPRE term is first split classically
into SM-DSPR + 3·SM-TCR (`openPreMU_le`, from `ForsTight.openPRE_le_dspr_add_three_tcr`, whose
uniform-input hypothesis the `n`-instance problem inherits), and the two split adversaries are
lifted.

The headline is `slhdsa_suf_mu_tight_quantum`. Proof pattern (as in
`Integration/SlhDsaAll.lean`): for every sampler `s`, each classical adversary applied to the
classical approximant `Q.toClassicalStrongWith s` is the `s`-approximant of the quantum machine;
along the rational samplers `sampN` both sides of the classical bound converge; the inequality
passes to the limit.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal PQ.Interactive Topology
open Filter (Tendsto atTop)
open scoped ComplexOrder

namespace Reduction

open TweakableHash

set_option linter.unusedSectionVars false

/-! ## Quantum two-phase adversaries from classical ones -/

section generic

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

end generic

namespace MultiUser

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed] [Fintype prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}
variable {W : Type} [Fintype W] {n : ℕ} [NeZero n]

variable (vp prims optRand pkSeedDist W n) in
/-- A quantum forger against `n` users of SLH-DSA: a quantum machine with classical signing
queries `(j, M)`. -/
abbrev QMUForger : Type :=
  QForger W (muAlg (realAlg vp prims optRand pkSeedDist) n)

/-! ## The OpenPRE term, split -/

variable (vp prims pkSeedDist n) in
theorem openPreMU_uniform : (openPreMU vp prims pkSeedDist n).HasUniformInputs :=
  forsOpenPreProblem_uniform (pkSeedDist := pkSeedDist)

/-- **`n`-instance OpenPRE on `F` from SM-DSPR and SM-TCR**, for every adversary. -/
theorem openPreMU_le (B : SM_DT_OpenPRE_SourceFinalValidity.Adversary
    (openPreMU vp prims pkSeedDist n)) :
    SM_DT_OpenPRE_SourceFinalValidity.advantage B ≤
      SM_DT_DSPR_SourceFinalValidity.advantage (SM_DT_OpenPRE_SourceFinalValidity.toDSPR B) +
        3 * SM_DT_TCR_SourceFinalValidity.advantage
          (SM_DT_OpenPRE_SourceFinalValidity.toTCR B) :=
  ForsTight.openPRE_le_dspr_add_three_tcr (openPreMU_uniform vp prims pkSeedDist n) B

/-! ## The classical bound with the OpenPRE term split -/

/-- The right-hand side of `suf_mu_tight_wcaps` with the OpenPRE term replaced by
`DSPR + 3·TCR`. -/
noncomputable def betaMUSplit (A : MUForger vp prims optRand pkSeedDist n) : ℝ≥0∞ :=
  (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
    (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
    ((KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
      (SM_DT_DSPR_SourceFinalValidity.advantage
          (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A)) +
        3 * SM_DT_TCR_SourceFinalValidity.advantage
          (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A))) +
      tcrSplitSumMUT n A +
      (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
        (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
          SM_DT_TCR_Advantage (rTcrMUT prims n pkSeedDist (bWotsMU A)))))

/-- **The tight multi-user bound with the OpenPRE term split** (classical forgers). -/
theorem suf_mu_tight_open_split (hS : Structural vp prims)
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤ betaMUSplit A := by
  refine (suf_mu_tight_wcaps hS n A).trans ?_
  unfold betaMUSplit
  gcongr
  exact openPreMU_le _

/-! ## The machines -/

section machines

attribute [local instance] muQ muProbQ

variable (Q : QMUForger vp prims optRand pkSeedDist W n)

open scoped Classical in
/-- The quantum `n`-key PRF distinguisher "`bMU`'s code around `Q`". -/
noncomputable def qbMU : QOC W (MUSpec prims n) Bool :=
  liftQ (liftM (genList (seedPrf (prims := prims) pkSeedDist) n) :
      OracleComp (MUSpec prims n) _) >>= fun ps =>
  liftQ (rootsM (vp := vp) n 0 ps) >>= fun roots =>
  wrap ((QueryImpl.ofLift unifSpec (OracleComp (MUSpec prims n))).liftTarget
      (StateT (MULog vp prims) (OracleComp (MUSpec prims n))) +
        appendLog (signO optRand n ps roots)) (Q.main (pksOf ps roots)) [] >>= fun z =>
  liftQ (do
    let verified ← (monadLift ((muAlg (funAlg vp prims optRand pkSeedDist) n).verify
      (pksOf ps roots) z.1.1 z.1.2) : OracleComp (MUSpec prims n) Bool)
    return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) z.2 z.1.1 z.1.2 && verified)

open scoped Classical in
/-- The quantum `n`-key `PRF_msg` distinguisher "`bMsgMU`'s code around `Q`". -/
noncomputable def qbMsgMU : QOC W (MsgSpec prims n) Bool :=
  liftQ (liftM (genList (seedTbl vp pkSeedDist) n) : OracleComp (MsgSpec prims n) _) >>= fun users =>
  wrap ((QueryImpl.ofLift unifSpec (OracleComp (MsgSpec prims n))).liftTarget
      (StateT (MULog vp prims) (OracleComp (MsgSpec prims n))) +
        appendLog (signMsgO optRand n users)) (Q.main (users.map (pkOfT vp prims))) [] >>= fun z =>
  liftQ (do
    let verified ← (monadLift ((muAlg (tableAlg vp prims optRand pkSeedDist) n).verify
      (users.map (pkOfT vp prims)) z.1.1 z.1.2) : OracleComp (MsgSpec prims n) Bool)
    return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b)) z.2 z.1.1 z.1.2 && verified)

/-- The quantum ITSR adversary "`bItsrMU`'s code around `Q`". -/
noncomputable def qbItsrMU :
    QOC W (unifSpec + KeyedHash.ITSRTargetSpec (ItsrIn prims) prims.Y) (prims.Y × ItsrIn prims) :=
  liftQ (liftM (genList (seedTbl vp pkSeedDist) n) :
      OracleComp (itsrSpec prims) (Users vp prims)) >>= fun users =>
  wrap (implB optRand n users) (Q.main (users.map (pkOfT vp prims))) ([], ∅) >>= fun z =>
  liftQ (pure (candOf users (z.1, z.2.1)))

/-- The `find` phase of `bOpenPreMU` around `Q`. -/
noncomputable def qOpenPreFindMU (tbls : List (SecretTable vp prims)) (ss : List prims.PkSeed)
    (ys : List prims.Y) : QOC W (openSpecY prims) (ℕ × prims.Y) :=
  wrap (impB optRand n (List.zipWith Prod.mk ss tbls) ys)
      (Q.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims))) ([], ∅) >>= fun z =>
    liftQ (pure (openOutMU (List.zipWith Prod.mk ss tbls) ys (z.1, z.2.1)))

/-- The second phase shared by the two split adversaries: the `find` phase of `bOpenPreMU`
around `Q`, run against the simulated opening oracle. -/
noncomputable def qFindRunMU
    (st : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × prims.Y) × List prims.Y)
    (ss : List prims.PkSeed) : Closed W ((ℕ × prims.Y) × List ℕ) :=
  close (SM_DT_OpenPRE_SourceFinalValidity.findOracles st.2.1)
    (qOpenPreFindMU Q st.1 ss st.2.2) []

/-- The quantum SM-TCR(F) adversary "`toTCR (bOpenPreMU ·)`'s code around `Q`". -/
noncomputable def qToTcrMU :
    QTcrFV_Adversary W (openPreMU vp prims pkSeedDist n).toTCR :=
  qTcrFVOfClassical (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n Q.toClassicalStrong))
    (fun st ss => qFindRunMU Q st ss >>= fun r => liftU (pure (r.1.1, r.1.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The quantum SM-DSPR(F) adversary "`toDSPR (bOpenPreMU ·)`'s code around `Q`". -/
noncomputable def qToDsprMU :
    QDsprFV_Adversary W (openPreMU vp prims pkSeedDist n).toDSPR :=
  qDsprFVOfClassical (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n Q.toClassicalStrong))
    (fun st ss => qFindRunMU Q st ss >>= fun r =>
      liftU (pure (r.1.1, decide (((st.2.1[r.1.1]?.map Prod.snd).getD default) ≠ r.1.2 ∨
        r.1.1 ∈ r.2))))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The `forge` phase of `bTcrMUAr` around `Q`. -/
noncomputable def qTcrMUForge (tbls : List (SecretTable vp prims)) (ss : List prims.PkSeed) :
    Closed W (ℕ × List prims.Y) :=
  close (g2Impl optRand n (List.zipWith Prod.mk ss tbls))
      (Q.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims))) ([], ∅) >>= fun z =>
    liftU (pure (tcrOutAr (pkSeedDist := pkSeedDist) n ss tbls (z.1, z.2.1)))

/-- The `forge` phase of `bTcrArMUT a` around `Q`: `qTcrMUForge` and the classical re-indexing of
the collision into the arity class. -/
noncomputable def qTcrArMUForge (a : ℕ)
    (st : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × List prims.Y))
    (ss : List prims.PkSeed) : Closed W (ℕ × {xs : List prims.Y // xs.length = a}) :=
  qTcrMUForge Q st.1 ss >>= fun jm =>
    liftU (pure (restrictAnswer (fun xs : List prims.Y => xs.length = a) (arityDefault prims a)
      st.2 jm))

/-- The quantum arity-`a` SM-TCR adversary at the tight `n`-user cap, "`bTcrArMUT a`'s code
around `Q`". -/
noncomputable def qbTcrArMUT (a : ℕ) :
    QSM_DT_TCR_Adversary W (tcrN (thashArityProblemT vp prims pkSeedDist a) n) :=
  qTcrOfClassical (bTcrArMUT a Q.toClassicalStrong) (fun st ss => qTcrArMUForge Q a st ss)
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The `forge` phase of `bWotsMU` around `Q`. -/
noncomputable def qWotsForgeMU (st : List (UState vp prims)) (ss : List prims.PkSeed) :
    Closed W (ℕ × prims.Y × WotsSig vp.params prims.core) :=
  close (implW n optRand (pksW ss st) (sgnOf st)) (Q.main (pksW ss st)) ([], ∅) >>= fun z =>
    liftU (pure (wotsOutMU (prims := prims) st (pksW ss st) (z.1, z.2.1)))

/-- The quantum `n`-instance SM-UD(F) adversary "`rUdMU (bWotsMU ·)`'s code around `Q`". -/
noncomputable def qrUdMU : QSM_DT_UD_Adversary W (udN (wotsUdProblem vp prims pkSeedDist) n) :=
  qUdOfClassical (rUdMU prims n pkSeedDist (bWotsMU Q.toClassicalStrong))
    (fun st ss => qWotsForgeMU Q st.1 ss >>= fun x =>
      liftU (pure (WotsGame.win (prims := primsMU prims n) ss st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The quantum `n`-instance SM-PRE(F) adversary "`rPreMU (bWotsMU ·)`'s code around `Q`". -/
noncomputable def qrPreMU : QSM_DT_PRE_Adversary W (preN (wotsPreProblem vp prims pkSeedDist) n) :=
  qPreOfClassical (rPreMU prims n pkSeedDist (bWotsMU Q.toClassicalStrong))
    (fun st ss => qWotsForgeMU Q st.1 ss >>= fun x =>
      liftU (pure (preAnswer (prims := primsMU prims n) ss st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The quantum `n`-instance SM-TCR(F) adversary at the tight chain cap, "`rTcrMUT (bWotsMU ·)`'s
code around `Q`". -/
noncomputable def qrTcrMUT :
    QSM_DT_TCR_Adversary W (tcrN (wotsTcrProblemT vp prims pkSeedDist) n) :=
  qTcrOfClassical (rTcrMUT prims n pkSeedDist (bWotsMU Q.toClassicalStrong))
    (fun st ss => qWotsForgeMU Q st.1 ss >>= fun x =>
      liftU (pure (tcrAnswer (prims := primsMU prims n) ss st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

end machines

/-! ## Program equalities for an arbitrary sampler -/

section programs

attribute [local instance] muQ muProbQ

variable (s : Sampler W) (Q : QMUForger vp prims optRand pkSeedDist W n)

theorem toProbCompWith_qbMU :
    toProbCompWith s (qbMU Q) Q.ρ₀ = bMU n (Q.toClassicalStrongWith s) := by
  unfold qbMU
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ, toProbCompWith_wrapL]
  rfl

theorem toProbCompWith_qbMsgMU :
    toProbCompWith s (qbMsgMU Q) Q.ρ₀ = bMsgMU n (Q.toClassicalStrongWith s) := by
  unfold qbMsgMU
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ, toProbCompWith_wrapL]
  rfl

theorem forwardsUnifB_implB (users : Users vp prims) :
    ForwardsUnifB (implB optRand n users) :=
  forwardsUnifB_ofLift_add _

theorem toProbCompWith_qbItsrMU :
    toProbCompWith s (qbItsrMU Q) Q.ρ₀ = (bItsrMU n (Q.toClassicalStrongWith s)).main := by
  unfold qbItsrMU
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ,
    toProbCompWith_wrap _ _ (forwardsUnifB_implB _)]
  rfl

theorem forwardsUnifB_impB (users : Users vp prims) (ys : List prims.Y) :
    ForwardsUnifB (impB optRand n users ys) :=
  forwardsUnifB_ofLift_add _

theorem toProbCompWith_qOpenPreFindMU (tbls : List (SecretTable vp prims))
    (ss : List prims.PkSeed) (ys : List prims.Y) :
    toProbCompWith s (qOpenPreFindMU Q tbls ss ys) Q.ρ₀ =
      (bOpenPreMU n (Q.toClassicalStrongWith s)).find tbls ss ys := by
  rw [qOpenPreFindMU, toProbCompWith_bind_liftQ, toProbCompWith_wrap _ _ (forwardsUnifB_impB _ _)]
  rfl

theorem toProbCompCWith_qFindRunMU
    (st : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × prims.Y) × List prims.Y)
    (ss : List prims.PkSeed) :
    toProbCompCWith s (qFindRunMU Q st ss) Q.ρ₀ =
      (simulateQ (SM_DT_OpenPRE_SourceFinalValidity.findOracles st.2.1)
        ((bOpenPreMU n (Q.toClassicalStrongWith s)).find st.1 ss st.2.2)).run [] := by
  have hf : ForwardsUnif
      (SM_DT_OpenPRE_SourceFinalValidity.findOracles (M := prims.Y) st.2.1) :=
    forwardsUnif_ofLift_add _
  rw [qFindRunMU, toProbCompCWith_close _ _ hf, toProbCompWith_qOpenPreFindMU]

/-- Generic in the two forgers: no unification problem compares two concrete forgers. -/
theorem toClassicalWith_toTCR_bOpenPreMU (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qf : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × prims.Y) × List prims.Y →
      List prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qf st ss) ρ₀ =
      (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A₂)).forge st ss) :
    (qTcrFVOfClassical (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A₁)) qf ρ₀ h₁
      h₂).toClassicalWith s = SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A₂) :=
  toClassicalWith_qTcrFVOfClassical s
    (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A₁))
    (SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n A₂)) qf ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_toDSPR_bOpenPreMU (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qg : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × prims.Y) × List prims.Y →
      List prims.PkSeed → Closed W (ℕ × Bool))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qg st ss) ρ₀ =
      (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A₂)).guess st ss) :
    (qDsprFVOfClassical (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A₁)) qg ρ₀ h₁
      h₂).toClassicalWith s = SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A₂) :=
  toClassicalWith_qDsprFVOfClassical s
    (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A₁))
    (SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n A₂)) qg ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_qToTcrMU :
    (qToTcrMU Q).toClassicalWith s =
      SM_DT_OpenPRE_SourceFinalValidity.toTCR (bOpenPreMU n (Q.toClassicalStrongWith s)) :=
  toClassicalWith_toTCR_bOpenPreMU s _ _ _ _ _ _ fun st ss => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qFindRunMU]
    rfl

theorem toClassicalWith_qToDsprMU :
    (qToDsprMU Q).toClassicalWith s =
      SM_DT_OpenPRE_SourceFinalValidity.toDSPR (bOpenPreMU n (Q.toClassicalStrongWith s)) :=
  toClassicalWith_toDSPR_bOpenPreMU s _ _ _ _ _ _ fun st ss => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qFindRunMU]
    rfl

theorem forwardsUnif_g2Impl (users : Users vp prims) :
    ForwardsUnif (g2Impl optRand n users) :=
  forwardsUnif_ofLift_add _

theorem toProbCompCWith_qTcrMUForge (tbls : List (SecretTable vp prims))
    (ss : List prims.PkSeed) :
    toProbCompCWith s (qTcrMUForge Q tbls ss) Q.ρ₀ =
      (bTcrMUAr n (Q.toClassicalStrongWith s)).forge tbls ss := by
  rw [qTcrMUForge, toProbCompCWith_bind_liftU, toProbCompCWith_close _ _ (forwardsUnif_g2Impl _)]
  rfl

theorem toProbCompCWith_qTcrArMUForge (a : ℕ)
    (st : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × List prims.Y))
    (ss : List prims.PkSeed) :
    toProbCompCWith s (qTcrArMUForge Q a st ss) Q.ρ₀ =
      (bTcrArMUT a (Q.toClassicalStrongWith s)).forge st ss := by
  rw [qTcrArMUForge, toProbCompCWith_bind_liftU, toProbCompCWith_qTcrMUForge]
  rfl

theorem toClassicalWith_qTcrOfClassical_bTcrArMUT (a : ℕ)
    (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qf : List (SecretTable vp prims) × List ((Fin n × prims.AdrsKey) × List prims.Y) →
      List prims.PkSeed → Closed W (ℕ × {xs : List prims.Y // xs.length = a}))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qf st ss) ρ₀ = (bTcrArMUT a A₂).forge st ss) :
    (qTcrOfClassical (bTcrArMUT a A₁) qf ρ₀ h₁ h₂).toClassicalWith s = bTcrArMUT a A₂ :=
  toClassicalWith_qTcrOfClassical s (bTcrArMUT a A₁) (bTcrArMUT a A₂) qf ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_qbTcrArMUT (a : ℕ) :
    (qbTcrArMUT Q a).toClassicalWith s = bTcrArMUT a (Q.toClassicalStrongWith s) :=
  toClassicalWith_qTcrOfClassical_bTcrArMUT s a _ _ _ _ _ _
    fun st ss => toProbCompCWith_qTcrArMUForge s Q a st ss

theorem forwardsUnif_implW (pks : List (PublicKeyCore prims.core))
    (sgn : ℕ → PublicKeyCore prims.core → List Byte → prims.Y →
      GeneralScheme.SignatureCore vp prims.core) :
    ForwardsUnif (implW n optRand pks sgn) :=
  forwardsUnif_ofLift_add _

theorem toProbCompCWith_qWotsForgeMU (st : List (UState vp prims)) (ss : List prims.PkSeed) :
    toProbCompCWith s (qWotsForgeMU Q st ss) Q.ρ₀ =
      (bWotsMU (Q.toClassicalStrongWith s)).forge st ss := by
  rw [qWotsForgeMU, toProbCompCWith_bind_liftU,
    toProbCompCWith_close _ _ (forwardsUnif_implW _ _)]
  rfl

theorem toClassicalWith_rUdMU (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qd : List (UState vp prims) × List (WotsGame.Entry (primsMU prims n)) →
      List prims.PkSeed → Closed W Bool)
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qd st ss) ρ₀ =
      (rUdMU prims n pkSeedDist (bWotsMU A₂)).distinguish st ss) :
    (qUdOfClassical (rUdMU prims n pkSeedDist (bWotsMU A₁)) qd ρ₀ h₁ h₂).toClassicalWith s =
      rUdMU prims n pkSeedDist (bWotsMU A₂) :=
  toClassicalWith_qUdOfClassical s (rUdMU prims n pkSeedDist (bWotsMU A₁))
    (rUdMU prims n pkSeedDist (bWotsMU A₂)) qd ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_rPreMU (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qi : List (UState vp prims) × List (WotsGame.Entry (primsMU prims n)) →
      List prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qi st ss) ρ₀ =
      (rPreMU prims n pkSeedDist (bWotsMU A₂)).invert st ss) :
    (qPreOfClassical (rPreMU prims n pkSeedDist (bWotsMU A₁)) qi ρ₀ h₁ h₂).toClassicalWith s =
      rPreMU prims n pkSeedDist (bWotsMU A₂) :=
  toClassicalWith_qPreOfClassical s (rPreMU prims n pkSeedDist (bWotsMU A₁))
    (rPreMU prims n pkSeedDist (bWotsMU A₂)) qi ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_rTcrMUT (A₁ A₂ : MUForger vp prims optRand pkSeedDist n)
    (qf : List (UState vp prims) × List (WotsGame.Entry (primsMU prims n)) →
      List prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st ss, toProbCompCWith s (qf st ss) ρ₀ =
      (rTcrMUT prims n pkSeedDist (bWotsMU A₂)).forge st ss) :
    (qTcrOfClassical (rTcrMUT prims n pkSeedDist (bWotsMU A₁)) qf ρ₀ h₁ h₂).toClassicalWith s =
      rTcrMUT prims n pkSeedDist (bWotsMU A₂) :=
  toClassicalWith_qTcrOfClassical s (rTcrMUT prims n pkSeedDist (bWotsMU A₁))
    (rTcrMUT prims n pkSeedDist (bWotsMU A₂)) qf ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun ss => h st ss))

theorem toClassicalWith_qrUdMU :
    (qrUdMU Q).toClassicalWith s = rUdMU prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith s)) :=
  toClassicalWith_rUdMU s _ _ _ _ _ _ fun st ss => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeMU]
    rfl

theorem toClassicalWith_qrPreMU :
    (qrPreMU Q).toClassicalWith s =
      rPreMU prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith s)) :=
  toClassicalWith_rPreMU s _ _ _ _ _ _ fun st ss => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeMU]
    rfl

theorem toClassicalWith_qrTcrMUT :
    (qrTcrMUT Q).toClassicalWith s =
      rTcrMUT prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith s)) :=
  toClassicalWith_rTcrMUT s _ _ _ _ _ _ fun st ss => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeMU]
    rfl

end programs

/-! ## The quantum bound and the limits -/

/-- **The tight `n`-user bound against a quantum forger**: every term is the quantum advantage of
a quantum machine that runs `Q` once, except the seed-collision term `seedColl pkSeedDist n`. -/
noncomputable def qBetaMU (Q : QMUForger vp prims optRand pkSeedDist W n) : ℝ≥0∞ :=
  qPrfAdvantage (listPrf (skPrf vp prims) n) (qbMU Q) Q.ρ₀ +
    qPrfAdvantage (listPrf (msgPrf vp prims) n) (qbMsgMU Q) Q.ρ₀ +
    ((qItsrAdvantage (itsrProblem vp prims) (qbItsrMU Q) Q.ρ₀ + seedColl pkSeedDist n) +
      (qDsprFV_Advantage (qToDsprMU Q) + 3 * qTcrFV_Advantage (qToTcrMU Q)) +
      (qSM_DT_TCR_Advantage (qbTcrArMUT Q 1) + qSM_DT_TCR_Advantage (qbTcrArMUT Q 2) +
        qSM_DT_TCR_Advantage (qbTcrArMUT Q vp.params.len) +
          qSM_DT_TCR_Advantage (qbTcrArMUT Q vp.params.k)) +
      (((vp.params.w - 2 : ℕ) : ℝ≥0∞) * qSM_DT_UD_Advantage (qrUdMU Q) +
        (qSM_DT_PRE_Advantage (qrPreMU Q) + qSM_DT_TCR_Advantage (qrTcrMUT Q))))

section limits

variable {samp : ℕ → Sampler W} (hs : BornApprox samp)
  (Q : QMUForger vp prims optRand pkSeedDist W n)

include hs

theorem tendsto_betaMUSplit :
    Tendsto (fun k ↦ betaMUSplit (Q.toClassicalStrongWith (samp k))) atTop (𝓝 (qBetaMU Q)) := by
  have h₁ : Tendsto (fun k ↦ (listPrf (skPrf vp prims) n).prfAdvantage
      (bMU n (Q.toClassicalStrongWith (samp k)))) atTop
      (𝓝 (qPrfAdvantage (listPrf (skPrf vp prims) n) (qbMU Q) Q.ρ₀)) := by
    simp only [← toProbCompWith_qbMU]
    exact tendsto_prfAdvantage hs _ _ _ Q.posSemidef Q.trace_eq_one
  have h₂ : Tendsto (fun k ↦ (listPrf (msgPrf vp prims) n).prfAdvantage
      (bMsgMU n (Q.toClassicalStrongWith (samp k)))) atTop
      (𝓝 (qPrfAdvantage (listPrf (msgPrf vp prims) n) (qbMsgMU Q) Q.ρ₀)) := by
    simp only [← toProbCompWith_qbMsgMU]
    exact tendsto_prfAdvantage hs _ _ _ Q.posSemidef Q.trace_eq_one
  have h₃ : Tendsto (fun k ↦ KeyedHash.ITSRAdvantage
      (bItsrMU n (Q.toClassicalStrongWith (samp k)))) atTop
      (𝓝 (qItsrAdvantage (itsrProblem vp prims) (qbItsrMU Q) Q.ρ₀)) := by
    refine (tendsto_itsrAdvantage hs (itsrProblem vp prims) (qbItsrMU Q) Q.ρ₀ Q.posSemidef
      Q.trace_eq_one).congr fun k ↦ ?_
    rw [toProbCompWith_qbItsrMU]
  have hD : Tendsto (fun k ↦ SM_DT_DSPR_SourceFinalValidity.advantage
      (SM_DT_OpenPRE_SourceFinalValidity.toDSPR
        (bOpenPreMU n (Q.toClassicalStrongWith (samp k))))) atTop
      (𝓝 (qDsprFV_Advantage (qToDsprMU Q))) := by
    simp only [← toClassicalWith_qToDsprMU]
    exact tendsto_dsprFV_advantage hs _
  have hT : Tendsto (fun k ↦ SM_DT_TCR_SourceFinalValidity.advantage
      (SM_DT_OpenPRE_SourceFinalValidity.toTCR
        (bOpenPreMU n (Q.toClassicalStrongWith (samp k))))) atTop
      (𝓝 (qTcrFV_Advantage (qToTcrMU Q))) := by
    simp only [← toClassicalWith_qToTcrMU]
    exact tendsto_tcrFV_advantage hs _
  have hA : ∀ a, Tendsto (fun k ↦ SM_DT_TCR_Advantage
      (bTcrArMUT a (Q.toClassicalStrongWith (samp k)))) atTop
      (𝓝 (qSM_DT_TCR_Advantage (qbTcrArMUT Q a))) := fun a ↦ by
    simp only [← toClassicalWith_qbTcrArMUT]
    exact tendsto_SM_DT_TCR_Advantage hs _
  have hU : Tendsto (fun k ↦ SM_DT_UD_Advantage
      (rUdMU prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith (samp k))))) atTop
      (𝓝 (qSM_DT_UD_Advantage (qrUdMU Q))) := by
    simp only [← toClassicalWith_qrUdMU]
    exact tendsto_SM_DT_UD_Advantage hs _
  have hP : Tendsto (fun k ↦ SM_DT_PRE_Advantage
      (rPreMU prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith (samp k))))) atTop
      (𝓝 (qSM_DT_PRE_Advantage (qrPreMU Q))) := by
    simp only [← toClassicalWith_qrPreMU]
    exact tendsto_SM_DT_PRE_Advantage hs _
  have hW : Tendsto (fun k ↦ SM_DT_TCR_Advantage
      (rTcrMUT prims n pkSeedDist (bWotsMU (Q.toClassicalStrongWith (samp k))))) atTop
      (𝓝 (qSM_DT_TCR_Advantage (qrTcrMUT Q))) := by
    simp only [← toClassicalWith_qrTcrMUT]
    exact tendsto_SM_DT_TCR_Advantage hs _
  unfold betaMUSplit tcrSplitSumMUT qBetaMU
  exact (h₁.add h₂).add ((((h₃.add tendsto_const_nhds).add
    (hD.add (ENNReal.Tendsto.const_mul hT (Or.inr (by simp))))).add
    ((((hA 1).add (hA 2)).add (hA _)).add (hA _))).add
    ((ENNReal.Tendsto.const_mul hU (Or.inr (ENNReal.natCast_ne_top _))).add (hP.add hW)))

end limits

/-! ## The headline -/

/-- **Tight multi-user SUF-CMA of SLH-DSA against every quantum forger.** For every quantum
forger `Q` against `n` users (classical signing queries, arbitrary amplitudes), the quantum
SUF-CMA advantage is at most `qBetaMU Q`: the bound of `suf_mu_tight_wcaps` with every reduction
adversary a quantum machine that runs `Q` once, the OpenPRE term split into SM-DSPR + 3·SM-TCR. -/
theorem slhdsa_suf_mu_tight_quantum (hS : Structural vp prims)
    (Q : QMUForger vp prims optRand pkSeedDist W n) :
    qStrongUnforgeableAdvantage Q ≤ qBetaMU Q :=
  le_of_forall_classical_of_tendsto
    (f := fun S ↦ SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S)
    (g := fun S ↦ betaMUSplit S) (suf_mu_tight_open_split hS)
    (fun k ↦ Q.toClassicalStrongWith (sampN k))
    (tendsto_strongUnforgeableAdvantage bornApprox_sampN Q)
    (tendsto_betaMUSplit bornApprox_sampN Q)

/-! ## The other interfaces -/

section lifting

variable {Mb PKb SKb Sb : Type} {balg : SignatureAlg ProbComp Mb PKb SKb Sb}

/-- A classical bound `Adv(S) ≤ betaMUSplit (T S)` for every classical forger against `balg`, where
the classical translation `T` commutes with classicalisation of the quantum forger `Q` into the
`n`-user quantum forger `qT`, gives the quantum bound. -/
theorem suf_mu_all (Q : QForger W balg)
    (T : SignatureAlg.StrongUnforgeableAdversary balg → MUForger vp prims optRand pkSeedDist n)
    (qT : QMUForger vp prims optRand pkSeedDist W n)
    (hT : ∀ s, qT.toClassicalStrongWith s = T (Q.toClassicalStrongWith s))
    (h : ∀ S, SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      betaMUSplit (T S)) :
    qStrongUnforgeableAdvantage Q ≤ qBetaMU qT := by
  refine le_of_forall_classical_of_tendsto
    (f := fun S ↦ SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S)
    (g := fun S ↦ betaMUSplit (T S)) h (fun k ↦ Q.toClassicalStrongWith (sampN k))
    (tendsto_strongUnforgeableAdvantage bornApprox_sampN Q) ?_
  simp only [← hT]
  exact tendsto_betaMUSplit bornApprox_sampN qT

end lifting

lemma forwardsUnif0_signingImplMU {E M S PK ε : Type} (enc : E → Except ε M) (pks : List PK) :
    ForwardsUnif0 (Guarded.signingImplMU (S := S) enc pks) := fun _ ↦ rfl

/-- `toInternalMU` around a quantum forger against `n` users of the external pure interface: the
context-string encoding of the signing queries and of the forgery is classical code around the
quantum machine. -/
noncomputable def qToInternalMU
    (Q : QForger W (muAlg (externalAlg vp prims optRand pkSeedDist) n)) :
    QMUForger vp prims optRand pkSeedDist W n where
  main pks := Guarded.readForgeryMU pureEncode [] <$>
    wrap0 (Guarded.signingImplMU pureEncode pks) (Q.main pks)
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalStrongWith_qToInternalMU (s : Sampler W)
    (Q : QForger W (muAlg (externalAlg vp prims optRand pkSeedDist) n)) :
    (qToInternalMU Q).toClassicalStrongWith s = toInternalMU (Q.toClassicalStrongWith s) := by
  have hmain : ∀ pks, ((qToInternalMU Q).toClassicalStrongWith s).main pks =
      (toInternalMU (Q.toClassicalStrongWith s)).main pks := by
    intro pks
    change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
    rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ (forwardsUnif0_signingImplMU _ _)]
    rfl
  change SignatureAlg.StrongUnforgeableAdversary.mk _ =
    SignatureAlg.StrongUnforgeableAdversary.mk _
  congr 1
  funext pks
  exact hmain pks

variable {codec : CoreWireCodec vp.params prims.core}

/-- `bytesToTypedMU` around a quantum forger against `n` users of the byte-level internal scheme. -/
noncomputable def qBytesToTypedMU
    (Q : QForger W (muAlg (bytesAlg vp prims codec optRand pkSeedDist) n)) :
    QMUForger vp prims optRand pkSeedDist W n where
  main pks := Coded.readForgery ((bytesView vp prims codec optRand pkSeedDist).mu n) none <$>
    wrap0 (Coded.signingImpl ((bytesView vp prims codec optRand pkSeedDist).mu n))
      (Q.main (((bytesView vp prims codec optRand pkSeedDist).mu n).encPk pks))
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalStrongWith_qBytesToTypedMU (s : Sampler W)
    (Q : QForger W (muAlg (bytesAlg vp prims codec optRand pkSeedDist) n)) :
    (qBytesToTypedMU Q).toClassicalStrongWith s = bytesToTypedMU (Q.toClassicalStrongWith s) := by
  have hmain : ∀ pks, ((qBytesToTypedMU Q).toClassicalStrongWith s).main pks =
      (bytesToTypedMU (Q.toClassicalStrongWith s)).main pks := by
    intro pks
    change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
    rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ (forwardsUnif0_codedSigningImpl _)]
    rfl
  change SignatureAlg.StrongUnforgeableAdversary.mk _ =
    SignatureAlg.StrongUnforgeableAdversary.mk _
  congr 1
  funext pks
  exact hmain pks

/-- `pureBytesToTypedMU` around a quantum forger against `n` users of the byte-level external
pure scheme. -/
noncomputable def qPureBytesToTypedMU
    (Q : QForger W (muAlg (pureBytesAlg vp prims codec optRand pkSeedDist) n)) :
    QForger W (muAlg (externalAlg vp prims optRand pkSeedDist) n) where
  main pks := Coded.readForgery ((pureBytesView vp prims codec optRand pkSeedDist).mu n) none <$>
    wrap0 (Coded.signingImpl ((pureBytesView vp prims codec optRand pkSeedDist).mu n))
      (Q.main (((pureBytesView vp prims codec optRand pkSeedDist).mu n).encPk pks))
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalStrongWith_qPureBytesToTypedMU (s : Sampler W)
    (Q : QForger W (muAlg (pureBytesAlg vp prims codec optRand pkSeedDist) n)) :
    (qPureBytesToTypedMU Q).toClassicalStrongWith s =
      pureBytesToTypedMU (Q.toClassicalStrongWith s) := by
  have hmain : ∀ pks, ((qPureBytesToTypedMU Q).toClassicalStrongWith s).main pks =
      (pureBytesToTypedMU (Q.toClassicalStrongWith s)).main pks := by
    intro pks
    change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
    rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ (forwardsUnif0_codedSigningImpl _)]
    rfl
  change SignatureAlg.StrongUnforgeableAdversary.mk _ =
    SignatureAlg.StrongUnforgeableAdversary.mk _
  congr 1
  funext pks
  exact hmain pks

/-- The `n`-user internal quantum forger from one against the byte-level external pure scheme. -/
noncomputable def qPureBytesToInternalMU
    (Q : QForger W (muAlg (pureBytesAlg vp prims codec optRand pkSeedDist) n)) :
    QMUForger vp prims optRand pkSeedDist W n :=
  qToInternalMU (qPureBytesToTypedMU Q)

/-- **Tight multi-user SUF-CMA of the external pure interface against every quantum forger.** -/
theorem slhdsa_pure_suf_mu_tight_quantum (hS : Structural vp prims)
    (Q : QForger W (muAlg (externalAlg vp prims optRand pkSeedDist) n)) :
    qStrongUnforgeableAdvantage Q ≤ qBetaMU (qToInternalMU Q) :=
  suf_mu_all Q toInternalMU (qToInternalMU Q) (fun s ↦ toClassicalStrongWith_qToInternalMU s Q)
    fun S ↦ (external_strong_advantage_le_mu S).trans (suf_mu_tight_open_split hS _)

/-- **Tight multi-user SUF-CMA of SLH-DSA on byte strings (internal interface) against every
quantum forger.** -/
theorem slhdsa_bytes_suf_mu_tight_quantum (hS : Structural vp prims)
    (Q : QForger W (muAlg (bytesAlg vp prims codec optRand pkSeedDist) n)) :
    qStrongUnforgeableAdvantage Q ≤ qBetaMU (qBytesToTypedMU Q) :=
  suf_mu_all Q bytesToTypedMU (qBytesToTypedMU Q)
    (fun s ↦ toClassicalStrongWith_qBytesToTypedMU s Q)
    fun S ↦ (Coded.strongUnforgeableAdvantage_le _ _ S).trans (suf_mu_tight_open_split hS _)

/-- **Tight multi-user SUF-CMA of SLH-DSA on byte strings (external pure interface) against every
quantum forger.** -/
theorem slhdsa_pure_bytes_suf_mu_tight_quantum (hS : Structural vp prims)
    (Q : QForger W (muAlg (pureBytesAlg vp prims codec optRand pkSeedDist) n)) :
    qStrongUnforgeableAdvantage Q ≤ qBetaMU (qPureBytesToInternalMU Q) :=
  suf_mu_all Q pureBytesToInternalMU (qPureBytesToInternalMU Q)
    (fun s ↦ by
      rw [qPureBytesToInternalMU, toClassicalStrongWith_qToInternalMU,
        toClassicalStrongWith_qPureBytesToTypedMU]
      rfl)
    fun S ↦ (Coded.strongUnforgeableAdvantage_le _ _ S).trans
      ((external_strong_advantage_le_mu _).trans (suf_mu_tight_open_split hS _))

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.suf_mu_tight_open_split
#print axioms Reduction.MultiUser.toProbCompWith_qbMU
#print axioms Reduction.MultiUser.toProbCompWith_qbMsgMU
#print axioms Reduction.MultiUser.toProbCompWith_qbItsrMU
#print axioms Reduction.MultiUser.toClassicalWith_qToTcrMU
#print axioms Reduction.MultiUser.toClassicalWith_qToDsprMU
#print axioms Reduction.MultiUser.toClassicalWith_qbTcrArMUT
#print axioms Reduction.MultiUser.toClassicalWith_qrUdMU
#print axioms Reduction.MultiUser.toClassicalWith_qrPreMU
#print axioms Reduction.MultiUser.toClassicalWith_qrTcrMUT
#print axioms Reduction.MultiUser.tendsto_betaMUSplit
#print axioms Reduction.MultiUser.slhdsa_suf_mu_tight_quantum
#print axioms Reduction.MultiUser.slhdsa_pure_suf_mu_tight_quantum
#print axioms Reduction.MultiUser.slhdsa_bytes_suf_mu_tight_quantum
#print axioms Reduction.MultiUser.slhdsa_pure_bytes_suf_mu_tight_quantum
