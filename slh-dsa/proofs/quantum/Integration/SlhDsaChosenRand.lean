import Integration.QOfClassical
import Reduction.SufChosenRandLinear
import Reduction.SufChosenRandBytes

/-!
# SLH-DSA with caller-chosen `opt_rand` against quantum forgers

NOT part of the default target; checked by `scripts/check-integration.sh`.

`security/Reduction/SufChosenRand*.lean` proves SUF-CMA and EUF-CMA of SLH-DSA when the forger
picks `opt_rand` (`addrnd`) on every signing query, at the tightest bound available: the final
bound `boundFinalLC` (twelve games, tight caps, table-free reduction adversaries) and its linear
form `sufAdvC + linIdealC ≤ linRealC`. This file proves the same statements for every quantum
forger with classical signing queries `(M, addrnd)` (`QCForger`, arbitrary amplitudes):

* `slhdsa_suf_cma_chosenRand_quantum`: `qSufAdvC Q ≤ qBoundLC Q`;
* `slhdsa_euf_cma_chosenRand_quantum`: `qEufAdvC Q ≤ qBoundLC Q`;
* `slhdsa_suf_cma_chosenRand_linear_quantum`: `qSufAdvC Q + qLinIdealC Q ≤ qLinRealC Q`;
* `slhdsa_euf_cma_chosenRand_linear_quantum`: `qEufAdvC Q + qLinIdealC Q ≤ qLinRealC Q`.

Every term on the right is a Born probability or quantum advantage of an explicit quantum machine
that runs `Q` once inside the classical code of the corresponding table-free reduction adversary:

| classical adversary | quantum machine |
|---|---|
| `bPrfCC B` (PRF on `SkAdrs`) | `qbPrfCC Q` |
| `bPrfMsgCL B` (PRF_msg, lazy) | `qbPrfMsgCL Q` |
| `bItsrCL B` (ITSR, lazy) | `qbItsrCL Q` |
| `toDspr (bOpenPreSC B)`, `toTcr (bOpenPreSC B)` | `qToDsprC Q`, `qToTcrC Q` |
| `bTcrArMC n B` (arity class `n`, tight cap) | `qbTcrArMC n Q` |
| `rUd`, `rPre`, `rTcrT` of `bWotsSC B` | `qrUdC Q`, `qrPreC Q`, `qrTcrTC Q` |

Proof pattern (as in `Integration/SlhDsaAll.lean`): for every sampler `s`, each classical
adversary at the classical approximant `Q.toClassicalWith s` is the `s`-approximant of the quantum
machine; along the rational samplers `sampN` both sides of the classical inequality converge; the
inequality passes to the limit. The forger-independent first phases are those of the classical
adversaries at a placeholder forger (`dummyC`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal PQ.Interactive Topology
open Filter (Tendsto atTop)
open scoped ComplexOrder

namespace Reduction

namespace ChosenRand

open TweakableHash Lazy

set_option linter.unusedSectionVars false

attribute [local irreducible] arityTargets tcrTargets

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Fintype prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}
variable {W : Type} [Fintype W]

/-! ## The quantum game -/

variable (W vp prims) in
/-- A quantum forger that picks `opt_rand` on every signing query: a quantum machine with
classical access to uniform sampling and to signing queries `(M, addrnd)`. -/
structure QCForger where
  main : PublicKeyCore prims.core →
    QOC W (cSpec vp prims) (List Byte × GeneralScheme.SignatureCore vp prims.core)
  ρ₀ : Matrix W W ℂ
  posSemidef : ρ₀.PosSemidef
  trace_eq_one : ρ₀.trace = 1

/-- The classical forger simulating the quantum forger with the sampler `s`. -/
noncomputable def QCForger.toClassicalWith (s : Sampler W) (Q : QCForger vp prims W) :
    CForger vp prims :=
  ⟨fun pk => toProbCompWith s (Q.main pk) Q.ρ₀⟩

/-- A placeholder chosen-`addrnd` forger: names the forger-independent first phases. -/
def dummyC : CForger vp prims := ⟨fun _ => pure ([], dummySig default)⟩

variable (pkSeedDist) in
/-- Key generation of the chosen-`addrnd` games. -/
noncomputable def keyGenC : ProbComp (PublicKeyCore prims.core × SecretKeyCore prims.core) := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  pure (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed)

/-- A chosen-`addrnd` experiment against a quantum forger: classical key generation `keyGen`,
the forger's program `main pk` run against uniform sampling and the signing oracle `orc sk` from
the log `t₀`, and the classical winning check `check`. -/
noncomputable def qExpGameC {PK SK τ α ι : Type} {spec : OracleSpec ι} (keyGen : ProbComp (PK × SK))
    (orc : SK → QueryImpl spec (StateT τ ProbComp)) (t₀ : τ)
    (main : PK → QOC W (unifSpec + spec) α) (check : PK → α → τ → Bool) : Closed W Bool :=
  liftU keyGen >>= fun kp =>
    close ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + orc kp.2)
      (main kp.1) t₀ >>= fun z => liftU (pure (check kp.1 z.1 z.2))

/-- The classical experiments played by the approximants converge to the quantum experiment. -/
theorem tendsto_qExpGameC {PK SK τ α ι : Type} {spec : OracleSpec ι} {samp : ℕ → Sampler W}
    (hs : BornApprox samp) (keyGen : ProbComp (PK × SK))
    (orc : SK → QueryImpl spec (StateT τ ProbComp)) (t₀ : τ)
    (main : PK → QOC W (unifSpec + spec) α) (check : PK → α → τ → Bool) (ρ₀ : Matrix W W ℂ)
    (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1) :
    Tendsto (fun k => prob (keyGen >>= fun kp =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + orc kp.2)
          (toProbCompWith (samp k) (main kp.1) ρ₀)).run t₀ >>= fun z =>
          pure (check kp.1 z.1 z.2)) (· = true)) atTop
      (𝓝 (qWeight (· = true) (qExpGameC keyGen orc t₀ main check) ρ₀)) := by
  have h1 : ENNReal.ofReal ρ₀.trace.re = 1 := by simp [h₂]
  have key : ∀ kp : PK × SK,
      Tendsto (fun k => (1 : ℝ≥0∞) * prob ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + orc kp.2)
        (toProbCompWith (samp k) (main kp.1) ρ₀)).run t₀ >>= fun z =>
          (pure (check kp.1 z.1 z.2) : ProbComp Bool)) (· = true)) atTop
      (𝓝 (qWeight (· = true) (close
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + orc kp.2)
        (main kp.1) t₀ >>= fun z => (liftU (pure (check kp.1 z.1 z.2)) : Closed W Bool)) ρ₀)) := by
    intro kp
    have hfg : ∀ (z : α × τ) (ρ' : Matrix W W ℂ), ρ'.PosSemidef →
        Tendsto (fun _ : ℕ => ENNReal.ofReal ρ'.trace.re *
          prob (pure (check kp.1 z.1 z.2) : ProbComp Bool) (· = true)) atTop
          (𝓝 (qWeight (· = true) (liftU (pure (check kp.1 z.1 z.2)) : Closed W Bool) ρ')) := by
      intro z ρ' _
      rw [qWeight_liftU]
      exact tendsto_const_nhds
    have := tendsto_close_bind hs
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT τ ProbComp) + orc kp.2)
      (forwardsUnif_ofLift_add _) (· = true)
      (fun z => (liftU (pure (check kp.1 z.1 z.2)) : Closed W Bool))
      (fun _ z => (pure (check kp.1 z.1 z.2) : ProbComp Bool)) hfg (main kp.1) t₀ ρ₀ h₁
    rw [h1] at this
    exact this
  have := tendsto_liftU_bind (· = true) keyGen _ _ 1 ρ₀ key
  simp only [one_mul] at this
  exact this

/-- The signing oracle of the chosen-`addrnd` games, recording the returned pairs. -/
noncomputable abbrev retSign (sk : SecretKeyCore prims.core) :
    QueryImpl (cSignSpec vp prims) (StateT (RetLog vp prims) ProbComp) :=
  retOracle fun q =>
    (pure (GeneralScheme.signInternal vp prims q.1 sk q.2) :
      ProbComp (GeneralScheme.SignatureCore vp prims.core))

variable (pkSeedDist) in
/-- The chosen-`addrnd` experiment with the winning check `check`, quantum forger. -/
noncomputable def qExpC
    (check : PublicKeyCore prims.core →
      List Byte × GeneralScheme.SignatureCore vp prims.core → RetLog vp prims → Bool)
    (Q : QCForger vp prims W) : Closed W Bool :=
  qExpGameC (keyGenC pkSeedDist) retSign [] Q.main check

variable (pkSeedDist) in
/-- **Quantum SUF-CMA advantage with caller-chosen `opt_rand`.** -/
noncomputable def qSufAdvC (Q : QCForger vp prims W) : ℝ≥0∞ :=
  qWeight (· = true) (qExpC pkSeedDist sufC Q) Q.ρ₀

variable (pkSeedDist) in
/-- **Quantum EUF-CMA advantage with caller-chosen `opt_rand`.** -/
noncomputable def qEufAdvC (Q : QCForger vp prims W) : ℝ≥0∞ :=
  qWeight (· = true) (qExpC pkSeedDist eufC Q) Q.ρ₀

theorem tendsto_sufAdvC {samp : ℕ → Sampler W} (hs : BornApprox samp) (Q : QCForger vp prims W) :
    Tendsto (fun k => sufAdvC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qSufAdvC pkSeedDist Q)) := by
  refine (tendsto_qExpGameC hs (keyGenC pkSeedDist) retSign [] Q.main sufC Q.ρ₀ Q.posSemidef
    Q.trace_eq_one).congr fun k => ?_
  simp only [sufAdvC, prTrue, realExpC, keyGenC, runRet, bind_assoc, pure_bind,
    prob_eq_evalDist_true]
  rfl

theorem tendsto_eufAdvC {samp : ℕ → Sampler W} (hs : BornApprox samp) (Q : QCForger vp prims W) :
    Tendsto (fun k => eufAdvC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qEufAdvC pkSeedDist Q)) := by
  refine (tendsto_qExpGameC hs (keyGenC pkSeedDist) retSign [] Q.main eufC Q.ρ₀ Q.posSemidef
    Q.trace_eq_one).congr fun k => ?_
  simp only [eufAdvC, prTrue, realExpEufC, keyGenC, runRet, bind_assoc, pure_bind,
    prob_eq_evalDist_true]
  rfl


/-! ## The forger harnesses -/

section harness

variable {ι : Type} {spec : OracleSpec ι} (Q : QCForger vp prims W)

/-- `runForgerRet` around a quantum forger. -/
noncomputable def qRunForgerRet (pk : PublicKeyCore prims.core)
    (sign : CQuery prims →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    QOC W (unifSpec + spec)
      ((List Byte × GeneralScheme.SignatureCore vp prims.core) × RetLog vp prims) :=
  wrap ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
      (StateT (RetLog vp prims) (OracleComp (unifSpec + spec))) + retOracle sign) (Q.main pk) []

theorem toProbCompWith_qRunForgerRet (s : Sampler W) (pk : PublicKeyCore prims.core)
    (sign : CQuery prims →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    toProbCompWith s (qRunForgerRet Q pk sign) Q.ρ₀ =
      runForgerRet (Q.toClassicalWith s) pk sign :=
  toProbCompWith_wrapL _ _ _ _ _

/-- `runForgerLogC` around a quantum forger. -/
noncomputable def qRunForgerLogC (pk : PublicKeyCore prims.core)
    (randomizer : G2Log prims → List Byte → prims.Y → OracleComp (unifSpec + spec) prims.Y)
    (signR : List Byte → prims.Y →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    QOC W (unifSpec + spec) (G2Out vp prims) :=
  wrap ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
      (StateT (G2Log prims) (OracleComp (unifSpec + spec))) +
    chosenOf (fun o => logSignOracle o pk randomizer signR)) (Q.main pk) []

theorem toProbCompWith_qRunForgerLogC (s : Sampler W) (pk : PublicKeyCore prims.core)
    (randomizer : G2Log prims → List Byte → prims.Y → OracleComp (unifSpec + spec) prims.Y)
    (signR : List Byte → prims.Y →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    toProbCompWith s (qRunForgerLogC Q pk randomizer signR) Q.ρ₀ =
      runForgerLogC (Q.toClassicalWith s) pk randomizer signR :=
  toProbCompWith_wrapL _ _ _ _ _

/-- `g2RunWithC` around a quantum forger. -/
noncomputable def qG2RunWithC (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) :
    Closed W (G2Out vp prims) :=
  close (g2ImplC pk signR) (Q.main pk) []

theorem toProbCompCWith_qG2RunWithC (s : Sampler W) (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) :
    toProbCompCWith s (qG2RunWithC Q pk signR) Q.ρ₀ = g2RunWithC (Q.toClassicalWith s) pk signR :=
  toProbCompCWith_closeL _ _ _ _ _

end harness

/-! ## The machines -/

section machines

attribute [local instance] prfQC probQC

variable (Q : QCForger vp prims W)

variable (pkSeedDist) in
/-- The quantum `PRF` distinguisher "`bPrfC`'s code around `Q`". -/
noncomputable def qbPrfCR : QOC W (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) Bool :=
  liftQ (liftM pkSeedDist :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.PkSeed) >>=
    fun pkSeed =>
  liftQ (monadLift ($ᵗ prims.SkPrf : ProbComp prims.SkPrf) :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.SkPrf) >>=
    fun skPrf =>
  liftQ (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
      (fun a => PRFScheme.functionQuery (pkSeed, a)) pkSeed :
      OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) >>=
    fun root =>
  qRunForgerRet Q ⟨pkSeed, root⟩ (prfSignC ⟨pkSeed, root⟩ skPrf) >>= fun z =>
  liftQ (pure (sufC ⟨pkSeed, root⟩ z.1 z.2))

variable (pkSeedDist) in
/-- The quantum `PRF` distinguisher on the secret-key address domain, "`bPrfCC`'s code around
`Q`". -/
noncomputable def qbPrfCC : QOC W (PRFScheme.PRFOracleSpec (prims.PkSeed × SkAdrs vp) prims.Y) Bool :=
  wrap0 (Restrict.restrictImpl (skRestrict vp prims)) (qbPrfCR pkSeedDist Q)

variable (pkSeedDist) in
/-- The open program of the `PRF_msg` distinguisher around `Q` (`msgOpenC`). -/
noncomputable def qMsgOpenC : QOC W (OSpec prims (msgG prims)) Bool :=
  liftQ (liftM pkSeedDist : OracleComp (OSpec prims (msgG prims)) prims.PkSeed) >>= fun pkSeed =>
  liftQ (openKeygen prims (msgG prims) pkSeed) >>= fun root =>
  qRunForgerRet Q ⟨pkSeed, root⟩ (msgSignOC ⟨pkSeed, root⟩) >>= fun z =>
  liftQ (pure (sufC ⟨pkSeed, root⟩ z.1 z.2))

variable (pkSeedDist) in
/-- The quantum lazy `PRF_msg` distinguisher "`bPrfMsgCL`'s code around `Q`". -/
noncomputable def qbPrfMsgCL : QOC W (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) Bool :=
  qLazyRun (PublicHash.impl prims) (qMsgOpenC pkSeedDist Q)

variable (pkSeedDist) in
/-- The open program of the ITSR adversary around `Q` (`itsrOpenC`). -/
noncomputable def qItsrOpenC : QOC W (OSpec prims (itsrG prims)) (prims.Y × ItsrIn prims) :=
  liftQ (liftM pkSeedDist : OracleComp (OSpec prims (itsrG prims)) prims.PkSeed) >>= fun pkSeed =>
  liftQ (openKeygen prims (itsrG prims) pkSeed) >>= fun root =>
  qRunForgerLogC Q ⟨pkSeed, root⟩ (itsrRandomizerO pkSeed root)
    (fun m R => Lazy.openSign prims (itsrG prims) m pkSeed root R) >>= fun z =>
  liftQ (pure (z.1.2.randomness, (pkSeed, root, z.1.1)))

variable (pkSeedDist) in
/-- The quantum lazy ITSR adversary "`bItsrCL`'s code around `Q`". -/
noncomputable def qbItsrCL :
    QOC W (unifSpec + KeyedHash.ITSRTargetSpec (ItsrIn prims) prims.Y) (prims.Y × ItsrIn prims) :=
  qLazyRun (PublicHash.impl prims) (qItsrOpenC pkSeedDist Q)

/-- The `find` phase of `bOpenPreSC` around `Q`. -/
noncomputable def qOpenPreFindC (tbl : SecretTable vp prims) (pkSeed : prims.PkSeed)
    (ys : List prims.Y) :
    QOC W (unifSpec + SM_DT_OpenPRE_SourceFinalValidity.openSpec prims.Y) (ℕ × prims.Y) :=
  qRunForgerLogC Q (idealPk vp prims tbl pkSeed) lazyRandomizerLift
      (openSign (idealPk vp prims tbl pkSeed) tbl ys) >>= fun z =>
    liftQ (pure (openPreAnswer (idealPk vp prims tbl pkSeed) ys z.2 z.1.1 z.1.2))

/-- The second phase shared by the two FORS adversaries: the `find` phase run against the
simulated opening oracle. -/
noncomputable def qFindRunC (st : SecretTable vp prims × List (prims.AdrsKey × prims.Y) × List prims.Y)
    (pkSeed : prims.PkSeed) : Closed W ((ℕ × prims.Y) × List ℕ) :=
  close (SM_DT_OpenPRE_SourceFinalValidity.findOracles st.2.1)
    (qOpenPreFindC Q st.1 pkSeed st.2.2) []

variable (pkSeedDist) in
/-- The quantum SM-TCR(F) adversary "`toTcr (bOpenPreSC ·)`'s code around `Q`". -/
noncomputable def qToTcrC : QTcrFV_Adversary W (forsTcrProblem vp prims pkSeedDist) :=
  qTcrFVOfClassical (toTcr (bOpenPreSC pkSeedDist (dummyC (vp := vp) (prims := prims))))
    (fun st pk => qFindRunC Q st pk >>= fun r => liftU (pure (r.1.1, r.1.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

variable (pkSeedDist) in
/-- The quantum SM-DSPR(F) adversary "`toDspr (bOpenPreSC ·)`'s code around `Q`". -/
noncomputable def qToDsprC : QDsprFV_Adversary W (forsDsprProblem vp prims pkSeedDist) :=
  qDsprFVOfClassical (toDspr (bOpenPreSC pkSeedDist (dummyC (vp := vp) (prims := prims))))
    (fun st pk => qFindRunC Q st pk >>= fun r =>
      liftU (pure (r.1.1, decide (((st.2.1[r.1.1]?.map Prod.snd).getD default) ≠ r.1.2 ∨
        r.1.1 ∈ r.2))))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The `forge` phase of `bTcrArMC n` around `Q` (`memoForgeC`). -/
noncomputable def qMemoForgeC (n : ℕ)
    (st : SecretTable vp prims × List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    Closed W (ℕ × {xs : List prims.Y // xs.length = n}) :=
  qG2RunWithC Q (idealPk vp prims st.1 pkSeed)
      (fun m R => idealSign vp prims st.1 m (idealPk vp prims st.1 pkSeed) R) >>= fun z =>
    liftU (pure (classOut prims n st.2 ((findCollisionM pkSeed st.2
      (verifyCalls (idealPk vp prims st.1 pkSeed) z.1.1 z.1.2)).getD (0, []))))

variable (pkSeedDist) in
/-- The quantum arity-`n` SM-TCR adversary at the tight cap, "`bTcrArMC n`'s code around `Q`". -/
noncomputable def qbTcrArMC (n : ℕ) :
    QSM_DT_TCR_Adversary W (thashArityProblemT vp prims pkSeedDist n) :=
  qTcrOfClassical (bTcrArMC pkSeedDist n (dummyC (vp := vp) (prims := prims)))
    (fun st pk => qMemoForgeC Q n st pk) Q.ρ₀ Q.posSemidef Q.trace_eq_one

/-- The `forge` phase of `bWotsSC` around `Q`. -/
noncomputable def qWotsForgeC (st : SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y)
    (pkSeed : prims.PkSeed) : Closed W (ℕ × prims.Y × WotsSig vp.params prims.core) :=
  qG2RunWithC Q ⟨pkSeed, st.2.2⟩ (signFromHist st.1 st.2.1 ⟨pkSeed, st.2.2⟩) >>= fun r =>
    liftU (pure (wotsAnswer st.1 st.2.1 ⟨pkSeed, st.2.2⟩ r.1.1 r.1.2))

variable (pkSeedDist) in
/-- The quantum SM-UD(F) adversary "`rUd (bWotsSC ·)`'s code around `Q`". -/
noncomputable def qrUdC : QSM_DT_UD_Adversary W (wotsUdProblem vp prims pkSeedDist) :=
  qUdOfClassical (rUd pkSeedDist (bWotsSC pkSeedDist (dummyC (vp := vp) (prims := prims))))
    (fun st pk => qWotsForgeC Q st.1 pk >>= fun x =>
      liftU (pure (WotsGame.win pk st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

variable (pkSeedDist) in
/-- The quantum SM-PRE(F) adversary "`rPre (bWotsSC ·)`'s code around `Q`". -/
noncomputable def qrPreC : QSM_DT_PRE_Adversary W (wotsPreProblem vp prims pkSeedDist) :=
  qPreOfClassical (rPre pkSeedDist (bWotsSC pkSeedDist (dummyC (vp := vp) (prims := prims))))
    (fun st pk => qWotsForgeC Q st.1 pk >>= fun x =>
      liftU (pure (preAnswer pk st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

variable (pkSeedDist) in
/-- The quantum SM-TCR(F) adversary at the tight chain cap, "`rTcrT (bWotsSC ·)`'s code around
`Q`". -/
noncomputable def qrTcrTC : QSM_DT_TCR_Adversary W (wotsTcrProblemT vp prims pkSeedDist) :=
  qTcrOfClassical (rTcrT pkSeedDist (bWotsSC pkSeedDist (dummyC (vp := vp) (prims := prims))))
    (fun st pk => qWotsForgeC Q st.1 pk >>= fun x =>
      liftU (pure (tcrAnswer pk st.2 x.1 x.2.1 x.2.2)))
    Q.ρ₀ Q.posSemidef Q.trace_eq_one

end machines

/-! ## Program equalities for an arbitrary sampler -/

section programs

attribute [local instance] prfQC probQC

variable (s : Sampler W) (Q : QCForger vp prims W)

theorem toProbCompWith_qbPrfCR :
    toProbCompWith s (qbPrfCR pkSeedDist Q) Q.ρ₀ = bPrfC pkSeedDist (Q.toClassicalWith s) := by
  unfold qbPrfCR
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ, toProbCompWith_qRunForgerRet]
  rfl

theorem toProbCompWith_qbPrfCC :
    toProbCompWith s (qbPrfCC pkSeedDist Q) Q.ρ₀ = bPrfCC pkSeedDist (Q.toClassicalWith s) := by
  rw [qbPrfCC, toProbCompWith_wrap0 _ _ (forwardsUnif0_restrictImpl _), toProbCompWith_qbPrfCR]
  rfl

theorem toProbCompWith_qbPrfMsgCL :
    toProbCompWith s (qbPrfMsgCL pkSeedDist Q) Q.ρ₀ =
      bPrfMsgCL pkSeedDist (Q.toClassicalWith s) := by
  rw [qbPrfMsgCL, toProbCompWith_qLazyRun]
  unfold qMsgOpenC
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ, toProbCompWith_qRunForgerRet]
  rfl

theorem toProbCompWith_qbItsrCL :
    toProbCompWith s (qbItsrCL pkSeedDist Q) Q.ρ₀ =
      (bItsrCL pkSeedDist (Q.toClassicalWith s)).main := by
  rw [qbItsrCL, toProbCompWith_qLazyRun]
  unfold qItsrOpenC
  simp only [toProbCompWith_liftQ_bind, toProbCompWith_bind_liftQ, toProbCompWith_qRunForgerLogC]
  rfl

theorem toProbCompWith_qOpenPreFindC (tbl : SecretTable vp prims) (pkSeed : prims.PkSeed)
    (ys : List prims.Y) :
    toProbCompWith s (qOpenPreFindC Q tbl pkSeed ys) Q.ρ₀ =
      (bOpenPreSC pkSeedDist (Q.toClassicalWith s)).find tbl pkSeed ys := by
  rw [qOpenPreFindC, toProbCompWith_bind_liftQ, toProbCompWith_qRunForgerLogC]
  rfl

theorem toProbCompCWith_qFindRunC
    (st : SecretTable vp prims × List (prims.AdrsKey × prims.Y) × List prims.Y)
    (pkSeed : prims.PkSeed) :
    toProbCompCWith s (qFindRunC Q st pkSeed) Q.ρ₀ =
      (simulateQ (SM_DT_OpenPRE_SourceFinalValidity.findOracles st.2.1)
        ((bOpenPreSC pkSeedDist (Q.toClassicalWith s)).find st.1 pkSeed st.2.2)).run [] := by
  have hf : ForwardsUnif
      (SM_DT_OpenPRE_SourceFinalValidity.findOracles (M := prims.Y) st.2.1) :=
    forwardsUnif_ofLift_add _
  rw [qFindRunC, toProbCompCWith_close _ _ hf, toProbCompWith_qOpenPreFindC]

/-- Generic in the two forgers: no unification problem compares two concrete forgers. -/
theorem toClassicalWith_toTcr_bOpenPreSC (A₁ A₂ : CForger vp prims)
    (qf : SecretTable vp prims × List (prims.AdrsKey × prims.Y) × List prims.Y →
      prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qf st pk) ρ₀ =
      (toTcr (bOpenPreSC pkSeedDist A₂)).forge st pk) :
    (qTcrFVOfClassical (toTcr (bOpenPreSC pkSeedDist A₁)) qf ρ₀ h₁ h₂).toClassicalWith s =
      toTcr (bOpenPreSC pkSeedDist A₂) :=
  toClassicalWith_qTcrFVOfClassical s (toTcr (bOpenPreSC pkSeedDist A₁))
    (toTcr (bOpenPreSC pkSeedDist A₂)) qf ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_toDspr_bOpenPreSC (A₁ A₂ : CForger vp prims)
    (qg : SecretTable vp prims × List (prims.AdrsKey × prims.Y) × List prims.Y →
      prims.PkSeed → Closed W (ℕ × Bool))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qg st pk) ρ₀ =
      (toDspr (bOpenPreSC pkSeedDist A₂)).guess st pk) :
    (qDsprFVOfClassical (toDspr (bOpenPreSC pkSeedDist A₁)) qg ρ₀ h₁ h₂).toClassicalWith s =
      toDspr (bOpenPreSC pkSeedDist A₂) :=
  toClassicalWith_qDsprFVOfClassical s (toDspr (bOpenPreSC pkSeedDist A₁))
    (toDspr (bOpenPreSC pkSeedDist A₂)) qg ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_qToTcrC :
    (qToTcrC pkSeedDist Q).toClassicalWith s = toTcr (bOpenPreSC pkSeedDist (Q.toClassicalWith s)) :=
  toClassicalWith_toTcr_bOpenPreSC s _ _ _ _ _ _ fun st pk => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qFindRunC]
    rfl

theorem toClassicalWith_qToDsprC :
    (qToDsprC pkSeedDist Q).toClassicalWith s =
      toDspr (bOpenPreSC pkSeedDist (Q.toClassicalWith s)) :=
  toClassicalWith_toDspr_bOpenPreSC s _ _ _ _ _ _ fun st pk => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qFindRunC]
    rfl

theorem toProbCompCWith_qMemoForgeC (n : ℕ)
    (st : SecretTable vp prims × List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    toProbCompCWith s (qMemoForgeC Q n st pkSeed) Q.ρ₀ =
      (bTcrArMC pkSeedDist n (Q.toClassicalWith s)).forge st pkSeed := by
  rw [qMemoForgeC, toProbCompCWith_bind_liftU, toProbCompCWith_qG2RunWithC]
  rfl

theorem toClassicalWith_bTcrArMC (n : ℕ) (A₁ A₂ : CForger vp prims)
    (qf : SecretTable vp prims × List (prims.AdrsKey × List prims.Y) → prims.PkSeed →
      Closed W (ℕ × {xs : List prims.Y // xs.length = n}))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qf st pk) ρ₀ = (bTcrArMC pkSeedDist n A₂).forge st pk) :
    (qTcrOfClassical (bTcrArMC pkSeedDist n A₁) qf ρ₀ h₁ h₂).toClassicalWith s =
      bTcrArMC pkSeedDist n A₂ :=
  toClassicalWith_qTcrOfClassical s (bTcrArMC pkSeedDist n A₁) (bTcrArMC pkSeedDist n A₂) qf ρ₀
    h₁ h₂ rfl HEq.rfl (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_qbTcrArMC (n : ℕ) :
    (qbTcrArMC pkSeedDist Q n).toClassicalWith s = bTcrArMC pkSeedDist n (Q.toClassicalWith s) :=
  toClassicalWith_bTcrArMC s n _ _ _ _ _ _ fun st pk => toProbCompCWith_qMemoForgeC s Q n st pk

theorem toProbCompCWith_qWotsForgeC
    (st : SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y) (pkSeed : prims.PkSeed) :
    toProbCompCWith s (qWotsForgeC Q st pkSeed) Q.ρ₀ =
      (bWotsSC pkSeedDist (Q.toClassicalWith s)).forge st pkSeed := by
  rw [qWotsForgeC, toProbCompCWith_bind_liftU, toProbCompCWith_qG2RunWithC]
  rfl

theorem toClassicalWith_rUdC (A₁ A₂ : CForger vp prims)
    (qd : (SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y) ×
      List (WotsGame.Entry prims) → prims.PkSeed → Closed W Bool)
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qd st pk) ρ₀ =
      (rUd pkSeedDist (bWotsSC pkSeedDist A₂)).distinguish st pk) :
    (qUdOfClassical (rUd pkSeedDist (bWotsSC pkSeedDist A₁)) qd ρ₀ h₁ h₂).toClassicalWith s =
      rUd pkSeedDist (bWotsSC pkSeedDist A₂) :=
  toClassicalWith_qUdOfClassical s (rUd pkSeedDist (bWotsSC pkSeedDist A₁))
    (rUd pkSeedDist (bWotsSC pkSeedDist A₂)) qd ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_rPreC (A₁ A₂ : CForger vp prims)
    (qi : (SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y) ×
      List (WotsGame.Entry prims) → prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qi st pk) ρ₀ =
      (rPre pkSeedDist (bWotsSC pkSeedDist A₂)).invert st pk) :
    (qPreOfClassical (rPre pkSeedDist (bWotsSC pkSeedDist A₁)) qi ρ₀ h₁ h₂).toClassicalWith s =
      rPre pkSeedDist (bWotsSC pkSeedDist A₂) :=
  toClassicalWith_qPreOfClassical s (rPre pkSeedDist (bWotsSC pkSeedDist A₁))
    (rPre pkSeedDist (bWotsSC pkSeedDist A₂)) qi ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_rTcrTC (A₁ A₂ : CForger vp prims)
    (qf : (SecretTable vp prims × List (WotsGame.Entry prims) × prims.Y) ×
      List (WotsGame.Entry prims) → prims.PkSeed → Closed W (ℕ × prims.Y))
    (ρ₀ : Matrix W W ℂ) (h₁ : ρ₀.PosSemidef) (h₂ : ρ₀.trace = 1)
    (h : ∀ st pk, toProbCompCWith s (qf st pk) ρ₀ =
      (rTcrT pkSeedDist (bWotsSC pkSeedDist A₂)).forge st pk) :
    (qTcrOfClassical (rTcrT pkSeedDist (bWotsSC pkSeedDist A₁)) qf ρ₀ h₁ h₂).toClassicalWith s =
      rTcrT pkSeedDist (bWotsSC pkSeedDist A₂) :=
  toClassicalWith_qTcrOfClassical s (rTcrT pkSeedDist (bWotsSC pkSeedDist A₁))
    (rTcrT pkSeedDist (bWotsSC pkSeedDist A₂)) qf ρ₀ h₁ h₂ rfl HEq.rfl
    (heq_of_eq (funext fun st => funext fun pk => h st pk))

theorem toClassicalWith_qrUdC :
    (qrUdC pkSeedDist Q).toClassicalWith s =
      rUd pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith s)) :=
  toClassicalWith_rUdC s _ _ _ _ _ _ fun st pk => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeC]
    rfl

theorem toClassicalWith_qrPreC :
    (qrPreC pkSeedDist Q).toClassicalWith s =
      rPre pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith s)) :=
  toClassicalWith_rPreC s _ _ _ _ _ _ fun st pk => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeC]
    rfl

theorem toClassicalWith_qrTcrTC :
    (qrTcrTC pkSeedDist Q).toClassicalWith s =
      rTcrT pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith s)) :=
  toClassicalWith_rTcrTC s _ _ _ _ _ _ fun st pk => by
    rw [toProbCompCWith_bind_liftU, toProbCompCWith_qWotsForgeC]
    rfl

end programs

/-! ## The quantum bounds -/

variable (pkSeedDist) in
/-- **The final chosen-`addrnd` bound against a quantum forger**: `boundFinalLC` with every term
the quantum advantage of the quantum machine around `Q`. -/
noncomputable def qBoundLC (Q : QCForger vp prims W) : ℝ≥0∞ :=
  qPrfAdvantage (skPrfC vp prims) (qbPrfCC pkSeedDist Q) Q.ρ₀ +
    qPrfAdvantage (msgPrf vp prims) (qbPrfMsgCL pkSeedDist Q) Q.ρ₀ +
    qItsrAdvantage (itsrProblem vp prims) (qbItsrCL pkSeedDist Q) Q.ρ₀ +
    (qDsprFV_Advantage (qToDsprC pkSeedDist Q) + 3 * qTcrFV_Advantage (qToTcrC pkSeedDist Q)) +
    (qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q 1) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q 2) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q vp.params.len) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q vp.params.k)) +
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * qSM_DT_UD_Advantage (qrUdC pkSeedDist Q) +
    qSM_DT_PRE_Advantage (qrPreC pkSeedDist Q) +
    qSM_DT_TCR_Advantage (qrTcrTC pkSeedDist Q)

variable (pkSeedDist) in
/-- **Ideal side of the linear chosen-`addrnd` bound, quantum** (`linIdealC`). -/
noncomputable def qLinIdealC (Q : QCForger vp prims W) : ℝ≥0∞ :=
  qPrfIdealPr (qbPrfCC pkSeedDist Q) Q.ρ₀ + qPrfIdealPr (qbPrfMsgCL pkSeedDist Q) Q.ρ₀ +
    qDsprFV_SPProbability (qToDsprC pkSeedDist Q) +
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * qSM_DT_UD_IdealSuccess (qrUdC pkSeedDist Q)

variable (pkSeedDist) in
/-- **Real side of the linear chosen-`addrnd` bound, quantum** (`linRealC`). -/
noncomputable def qLinRealC (Q : QCForger vp prims W) : ℝ≥0∞ :=
  qPrfRealPr (skPrfC vp prims) (qbPrfCC pkSeedDist Q) Q.ρ₀ +
    qPrfRealPr (msgPrf vp prims) (qbPrfMsgCL pkSeedDist Q) Q.ρ₀ +
    qItsrAdvantage (itsrProblem vp prims) (qbItsrCL pkSeedDist Q) Q.ρ₀ +
    (qDsprFV_Success (qToDsprC pkSeedDist Q) + 3 * qTcrFV_Advantage (qToTcrC pkSeedDist Q)) +
    (qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q 1) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q 2) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q vp.params.len) +
      qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q vp.params.k)) +
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * qSM_DT_UD_RealSuccess (qrUdC pkSeedDist Q) +
    qSM_DT_PRE_Advantage (qrPreC pkSeedDist Q) +
    qSM_DT_TCR_Advantage (qrTcrTC pkSeedDist Q)

section limits

variable {samp : ℕ → Sampler W} (hs : BornApprox samp) (Q : QCForger vp prims W)

include hs

theorem tendsto_itsr_bItsrCL :
    Tendsto (fun k ↦ KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist (Q.toClassicalWith (samp k))))
      atTop (𝓝 (qItsrAdvantage (itsrProblem vp prims) (qbItsrCL pkSeedDist Q) Q.ρ₀)) := by
  refine (tendsto_itsrAdvantage hs (itsrProblem vp prims) (qbItsrCL pkSeedDist Q) Q.ρ₀
    Q.posSemidef Q.trace_eq_one).congr fun k ↦ ?_
  rw [toProbCompWith_qbItsrCL]

theorem tendsto_tcr_toTcrC :
    Tendsto (fun k ↦ SM_DT_TCR_SourceFinalValidity.advantage
        (toTcr (bOpenPreSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qTcrFV_Advantage (qToTcrC pkSeedDist Q))) := by
  simp only [← toClassicalWith_qToTcrC]
  exact tendsto_tcrFV_advantage hs _

theorem tendsto_tcr_bTcrArMC (n : ℕ) :
    Tendsto (fun k ↦ SM_DT_TCR_Advantage (bTcrArMC pkSeedDist n (Q.toClassicalWith (samp k))))
      atTop (𝓝 (qSM_DT_TCR_Advantage (qbTcrArMC pkSeedDist Q n))) := by
  simp only [← toClassicalWith_qbTcrArMC]
  exact tendsto_SM_DT_TCR_Advantage hs _

theorem tendsto_pre_rPreC :
    Tendsto (fun k ↦ SM_DT_PRE_Advantage
        (rPre pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qSM_DT_PRE_Advantage (qrPreC pkSeedDist Q))) := by
  simp only [← toClassicalWith_qrPreC]
  exact tendsto_SM_DT_PRE_Advantage hs _

theorem tendsto_tcr_rTcrTC :
    Tendsto (fun k ↦ SM_DT_TCR_Advantage
        (rTcrT pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qSM_DT_TCR_Advantage (qrTcrTC pkSeedDist Q))) := by
  simp only [← toClassicalWith_qrTcrTC]
  exact tendsto_SM_DT_TCR_Advantage hs _

theorem tendsto_boundFinalLC :
    Tendsto (fun k ↦ boundFinalLC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qBoundLC pkSeedDist Q)) := by
  have h₁ : Tendsto (fun k ↦ (skPrfC vp prims).prfAdvantage
      (bPrfCC pkSeedDist (Q.toClassicalWith (samp k)))) atTop
      (𝓝 (qPrfAdvantage (skPrfC vp prims) (qbPrfCC pkSeedDist Q) Q.ρ₀)) := by
    simp only [← toProbCompWith_qbPrfCC]
    exact tendsto_prfAdvantage hs _ _ _ Q.posSemidef Q.trace_eq_one
  have h₂ : Tendsto (fun k ↦ (msgPrf vp prims).prfAdvantage
      (bPrfMsgCL pkSeedDist (Q.toClassicalWith (samp k)))) atTop
      (𝓝 (qPrfAdvantage (msgPrf vp prims) (qbPrfMsgCL pkSeedDist Q) Q.ρ₀)) := by
    simp only [← toProbCompWith_qbPrfMsgCL]
    exact tendsto_prfAdvantage hs _ _ _ Q.posSemidef Q.trace_eq_one
  have hD : Tendsto (fun k ↦ SM_DT_DSPR_SourceFinalValidity.advantage
      (toDspr (bOpenPreSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qDsprFV_Advantage (qToDsprC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qToDsprC]
    exact tendsto_dsprFV_advantage hs _
  have hU : Tendsto (fun k ↦ SM_DT_UD_Advantage
      (rUd pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qSM_DT_UD_Advantage (qrUdC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qrUdC]
    exact tendsto_SM_DT_UD_Advantage hs _
  have hC := (((tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q 1).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q 2)).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q vp.params.len)).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q vp.params.k)
  unfold boundFinalLC boundFinalTight qBoundLC
  exact ((((((h₁.add h₂).add (tendsto_itsr_bItsrCL hs Q)).add
    (hD.add (ENNReal.Tendsto.const_mul (tendsto_tcr_toTcrC hs Q) (Or.inr (by simp))))).add
    hC).add (ENNReal.Tendsto.const_mul hU (Or.inr (ENNReal.natCast_ne_top _)))).add
    (tendsto_pre_rPreC hs Q)).add (tendsto_tcr_rTcrTC hs Q)

theorem tendsto_linIdealC :
    Tendsto (fun k ↦ linIdealC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qLinIdealC pkSeedDist Q)) := by
  have h₁ : Tendsto (fun k ↦ prfIdealPr (bPrfCC pkSeedDist (Q.toClassicalWith (samp k)))) atTop
      (𝓝 (qPrfIdealPr (qbPrfCC pkSeedDist Q) Q.ρ₀)) := by
    simp only [prfIdealPr, ← toProbCompWith_qbPrfCC]
    exact tendsto_qPrfIdealPr hs _ _ Q.posSemidef Q.trace_eq_one
  have h₂ : Tendsto (fun k ↦ msgIdealPr (bPrfMsgCL pkSeedDist (Q.toClassicalWith (samp k))))
      atTop (𝓝 (qPrfIdealPr (qbPrfMsgCL pkSeedDist Q) Q.ρ₀)) := by
    simp only [msgIdealPr, ← toProbCompWith_qbPrfMsgCL]
    exact tendsto_qPrfIdealPr hs _ _ Q.posSemidef Q.trace_eq_one
  have hD : Tendsto (fun k ↦ SM_DT_DSPR_SourceFinalValidity.SPProbability
      (toDspr (bOpenPreSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qDsprFV_SPProbability (qToDsprC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qToDsprC]
    exact tendsto_qDsprFV_SPProbability hs _
  have hU : Tendsto (fun k ↦ SM_DT_UD_IdealSuccess
      (rUd pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qSM_DT_UD_IdealSuccess (qrUdC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qrUdC]
    exact tendsto_qSM_DT_UD_IdealSuccess hs _
  unfold linIdealC linearIdealSide qLinIdealC
  exact ((h₁.add h₂).add hD).add
    (ENNReal.Tendsto.const_mul hU (Or.inr (ENNReal.natCast_ne_top _)))

theorem tendsto_linRealC :
    Tendsto (fun k ↦ linRealC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qLinRealC pkSeedDist Q)) := by
  have h₁ : Tendsto (fun k ↦ prfRealPr (bPrfCC pkSeedDist (Q.toClassicalWith (samp k)))) atTop
      (𝓝 (qPrfRealPr (skPrfC vp prims) (qbPrfCC pkSeedDist Q) Q.ρ₀)) := by
    simp only [prfRealPr, ← toProbCompWith_qbPrfCC]
    exact tendsto_qPrfRealPr hs _ _ _ Q.posSemidef Q.trace_eq_one
  have h₂ : Tendsto (fun k ↦ msgRealPr (bPrfMsgCL pkSeedDist (Q.toClassicalWith (samp k))))
      atTop (𝓝 (qPrfRealPr (msgPrf vp prims) (qbPrfMsgCL pkSeedDist Q) Q.ρ₀)) := by
    simp only [msgRealPr, ← toProbCompWith_qbPrfMsgCL]
    exact tendsto_qPrfRealPr hs _ _ _ Q.posSemidef Q.trace_eq_one
  have hD : Tendsto (fun k ↦ SM_DT_DSPR_SourceFinalValidity.Success
      (toDspr (bOpenPreSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qDsprFV_Success (qToDsprC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qToDsprC]
    exact tendsto_qDsprFV_Success hs _
  have hU : Tendsto (fun k ↦ SM_DT_UD_RealSuccess
      (rUd pkSeedDist (bWotsSC pkSeedDist (Q.toClassicalWith (samp k))))) atTop
      (𝓝 (qSM_DT_UD_RealSuccess (qrUdC pkSeedDist Q))) := by
    simp only [← toClassicalWith_qrUdC]
    exact tendsto_qSM_DT_UD_RealSuccess hs _
  have hC := (((tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q 1).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q 2)).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q vp.params.len)).add
    (tendsto_tcr_bTcrArMC (pkSeedDist := pkSeedDist) hs Q vp.params.k)
  unfold linRealC linearRealSide qLinRealC
  exact ((((((h₁.add h₂).add (tendsto_itsr_bItsrCL hs Q)).add
    (hD.add (ENNReal.Tendsto.const_mul (tendsto_tcr_toTcrC hs Q) (Or.inr (by simp))))).add
    hC).add (ENNReal.Tendsto.const_mul hU (Or.inr (ENNReal.natCast_ne_top _)))).add
    (tendsto_pre_rPreC hs Q)).add (tendsto_tcr_rTcrTC hs Q)

end limits

/-! ## The headlines -/

/-- **SUF-CMA of SLH-DSA with caller-chosen `opt_rand` against every quantum forger.** The
quantum forger picks `addrnd` on every (classical) signing query; freshness ignores `addrnd`.
Its advantage is at most the twelve quantum advantages of `qBoundLC`. -/
theorem slhdsa_suf_cma_chosenRand_quantum (hS : Structural vp prims) (Q : QCForger vp prims W) :
    qSufAdvC pkSeedDist Q ≤ qBoundLC pkSeedDist Q :=
  le_of_forall_classical_of_tendsto (f := sufAdvC pkSeedDist) (g := boundFinalLC pkSeedDist)
    (slhdsa_suf_cma_chosenRand_final_lazy hS) (fun k ↦ Q.toClassicalWith (sampN k))
    (tendsto_sufAdvC bornApprox_sampN Q) (tendsto_boundFinalLC bornApprox_sampN Q)

/-- **EUF-CMA of SLH-DSA with caller-chosen `opt_rand` against every quantum forger.** -/
theorem slhdsa_euf_cma_chosenRand_quantum (hS : Structural vp prims) (Q : QCForger vp prims W) :
    qEufAdvC pkSeedDist Q ≤ qBoundLC pkSeedDist Q :=
  le_of_forall_classical_of_tendsto (f := eufAdvC pkSeedDist) (g := boundFinalLC pkSeedDist)
    (slhdsa_euf_cma_chosenRand_final_lazy hS) (fun k ↦ Q.toClassicalWith (sampN k))
    (tendsto_eufAdvC bornApprox_sampN Q) (tendsto_boundFinalLC bornApprox_sampN Q)

/-- **SUF-CMA with caller-chosen `opt_rand` against every quantum forger, linear form.** It
implies `slhdsa_suf_cma_chosenRand_quantum`, and is tighter: each PRF and UD term contributes its
real-world probability on the right and its ideal-world probability on the left, instead of their
absolute difference. -/
theorem slhdsa_suf_cma_chosenRand_linear_quantum (hS : Structural vp prims)
    (Q : QCForger vp prims W) :
    qSufAdvC pkSeedDist Q + qLinIdealC pkSeedDist Q ≤ qLinRealC pkSeedDist Q :=
  le_of_forall_classical_of_tendsto
    (f := fun B ↦ sufAdvC pkSeedDist B + linIdealC pkSeedDist B) (g := linRealC pkSeedDist)
    (slhdsa_suf_cma_chosenRand_final_linear hS) (fun k ↦ Q.toClassicalWith (sampN k))
    ((tendsto_sufAdvC bornApprox_sampN Q).add (tendsto_linIdealC bornApprox_sampN Q))
    (tendsto_linRealC bornApprox_sampN Q)

/-- **EUF-CMA with caller-chosen `opt_rand` against every quantum forger, linear form.** -/
theorem slhdsa_euf_cma_chosenRand_linear_quantum (hS : Structural vp prims)
    (Q : QCForger vp prims W) :
    qEufAdvC pkSeedDist Q + qLinIdealC pkSeedDist Q ≤ qLinRealC pkSeedDist Q :=
  le_of_forall_classical_of_tendsto
    (f := fun B ↦ eufAdvC pkSeedDist B + linIdealC pkSeedDist B) (g := linRealC pkSeedDist)
    (slhdsa_euf_cma_chosenRand_final_linear hS) (fun k ↦ Q.toClassicalWith (sampN k))
    ((tendsto_eufAdvC bornApprox_sampN Q).add (tendsto_linIdealC bornApprox_sampN Q))
    (tendsto_linRealC bornApprox_sampN Q)

/-! ## The other interfaces

A quantum forger against the external pure interface, or against the byte-level internal or
external pure interface, picks `addrnd` on every (classical) signing query. The classical
translations `toInternalC`, `bytesToTypedC`, `pureBytesToTypedC` are classical code around the
forger; around a quantum forger they give quantum forgers against the typed games. -/

section interfaces

variable (W) in
/-- A quantum forger receiving a public key in `PK`, with uniform sampling and the signing oracle
`spec`, and output in `α`. -/
structure QGForger (PK : Type) {ι : Type} (spec : OracleSpec ι) (α : Type) where
  main : PK → QOC W (unifSpec + spec) α
  ρ₀ : Matrix W W ℂ
  posSemidef : ρ₀.PosSemidef
  trace_eq_one : ρ₀.trace = 1

variable (W vp prims) in
/-- A quantum chosen-`addrnd` forger against the external pure interface (queries
`((M, ctx), addrnd)`). -/
abbrev QEForgerC :=
  QGForger W (PublicKeyCore prims.core) (EQuery prims →ₒ ESig vp prims)
    ((List Byte × List Byte) × ESig vp prims)

variable (W prims) in
/-- A quantum chosen-`addrnd` forger against the byte-level internal interface. -/
abbrev QBytesForgerC := QGForger W (List Byte) (CQuery prims →ₒ List Byte) (List Byte × List Byte)

variable (W prims) in
/-- A quantum chosen-`addrnd` forger against the byte-level external pure interface. -/
abbrev QPureBytesForgerC :=
  QGForger W (List Byte) (EQuery prims →ₒ Option (List Byte))
    ((List Byte × List Byte) × Option (List Byte))

/-- The classical external forger simulating `Q` with the sampler `s`. -/
noncomputable def QEForgerC.toClassicalWith (s : Sampler W) (Q : QEForgerC vp prims W) :
    EForgerC vp prims :=
  ⟨fun pk => toProbCompWith s (Q.main pk) Q.ρ₀⟩

/-- The classical byte-level forger simulating `Q` with the sampler `s`. -/
noncomputable def QBytesForgerC.toClassicalWith (s : Sampler W) (Q : QBytesForgerC prims W) :
    BytesForgerC vp prims :=
  ⟨fun pk => toProbCompWith s (Q.main pk) Q.ρ₀⟩

/-- The classical byte-level external forger simulating `Q` with the sampler `s`. -/
noncomputable def QPureBytesForgerC.toClassicalWith (s : Sampler W)
    (Q : QPureBytesForgerC prims W) : PureBytesForgerC vp prims :=
  ⟨fun pk => toProbCompWith s (Q.main pk) Q.ρ₀⟩

variable {codec : CoreWireCodec vp.params prims.core}

variable (pkSeedDist) in
/-- **Quantum SUF-CMA advantage at the external pure interface, caller-chosen `opt_rand`.** -/
noncomputable def qExtSufAdvC (Q : QEForgerC vp prims W) : ℝ≥0∞ :=
  qWeight (· = true) (qExpGameC (keyGenC pkSeedDist) eOracle [] Q.main extSufC) Q.ρ₀

/-- Byte-level key generation. -/
noncomputable def byteKeyGenC (codec : CoreWireCodec vp.params prims.core)
    (pkSeedDist : ProbComp prims.PkSeed) : ProbComp (List Byte × List Byte) := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  pure (byteKeygen vp prims codec skSeed skPrf pkSeed)

/-- **Quantum SUF-CMA advantage on byte strings (internal interface), caller-chosen
`opt_rand`.** -/
noncomputable def qBytesSufAdvC (codec : CoreWireCodec vp.params prims.core)
    (pkSeedDist : ProbComp prims.PkSeed) (Q : QBytesForgerC prims W) : ℝ≥0∞ :=
  qWeight (· = true)
    (qExpGameC (byteKeyGenC codec pkSeedDist) (bOracle codec) [] Q.main (bytesSufC codec)) Q.ρ₀

/-- **Quantum SUF-CMA advantage on byte strings (external pure interface), caller-chosen
`opt_rand`.** -/
noncomputable def qPureBytesSufAdvC (codec : CoreWireCodec vp.params prims.core)
    (pkSeedDist : ProbComp prims.PkSeed) (Q : QPureBytesForgerC prims W) : ℝ≥0∞ :=
  qWeight (· = true)
    (qExpGameC (byteKeyGenC codec pkSeedDist) (pbOracle codec) [] Q.main (pureBytesSufC codec)) Q.ρ₀

section limits

variable {samp : ℕ → Sampler W} (hs : BornApprox samp)

include hs

theorem tendsto_extSufAdvC (Q : QEForgerC vp prims W) :
    Tendsto (fun k => extSufAdvC pkSeedDist (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qExtSufAdvC pkSeedDist Q)) := by
  refine (tendsto_qExpGameC hs (keyGenC pkSeedDist) eOracle [] Q.main extSufC Q.ρ₀ Q.posSemidef
    Q.trace_eq_one).congr fun k => ?_
  simp only [extSufAdvC, prTrue, extRealExpC, keyGenC, bind_assoc, pure_bind,
    prob_eq_evalDist_true]
  rfl

theorem tendsto_bytesSufAdvC (Q : QBytesForgerC prims W) :
    Tendsto (fun k => bytesSufAdvC codec pkSeedDist
        (QBytesForgerC.toClassicalWith (vp := vp) (samp k) Q)) atTop
      (𝓝 (qBytesSufAdvC codec pkSeedDist Q)) := by
  refine (tendsto_qExpGameC hs (byteKeyGenC codec pkSeedDist) (bOracle codec) [] Q.main
    (bytesSufC codec) Q.ρ₀ Q.posSemidef Q.trace_eq_one).congr fun k => ?_
  simp only [bytesSufAdvC, prTrue, bytesExpC, byteKeyGenC, bind_assoc, pure_bind,
    prob_eq_evalDist_true]
  rfl

theorem tendsto_pureBytesSufAdvC (Q : QPureBytesForgerC prims W) :
    Tendsto (fun k => pureBytesSufAdvC codec pkSeedDist
        (QPureBytesForgerC.toClassicalWith (vp := vp) (samp k) Q)) atTop
      (𝓝 (qPureBytesSufAdvC codec pkSeedDist Q)) := by
  refine (tendsto_qExpGameC hs (byteKeyGenC codec pkSeedDist) (pbOracle codec) [] Q.main
    (pureBytesSufC codec) Q.ρ₀ Q.posSemidef Q.trace_eq_one).congr fun k => ?_
  simp only [pureBytesSufAdvC, prTrue, pureBytesExpC, byteKeyGenC, bind_assoc, pure_bind,
    prob_eq_evalDist_true]
  rfl

end limits

theorem forwardsUnif0_signingImplC : ForwardsUnif0 (signingImplC (vp := vp) (prims := prims)) :=
  fun _ => rfl

theorem forwardsUnif0_bImplC : ForwardsUnif0 (bImplC (vp := vp) (prims := prims) codec) :=
  fun _ => rfl

theorem forwardsUnif0_pbImplC : ForwardsUnif0 (pbImplC (vp := vp) (prims := prims) codec) :=
  fun _ => rfl

/-- `toInternalC` around a quantum forger: the context-string encoding of the signing queries and
of the forgery is classical code around the quantum machine. -/
noncomputable def qToInternalC (Q : QEForgerC vp prims W) : QCForger vp prims W where
  main pk := Guarded.readForgery pureEncode ([], dummySig default) <$>
    wrap0 signingImplC (Q.main pk)
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalWith_qToInternalC (s : Sampler W) (Q : QEForgerC vp prims W) :
    (qToInternalC Q).toClassicalWith s = toInternalC (Q.toClassicalWith s) := by
  unfold QCForger.toClassicalWith toInternalC
  congr 1
  funext pk
  change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
  rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ forwardsUnif0_signingImplC]
  rfl

variable (codec) in
/-- `bytesToTypedC` around a quantum forger: encoding the public key and the answers and parsing
the forgery are classical code around the quantum machine. -/
noncomputable def qBytesToTypedC (Q : QBytesForgerC prims W) : QCForger vp prims W where
  main pk := readB codec <$> wrap0 (bImplC codec) (Q.main (encodePublicKey codec pk))
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalWith_qBytesToTypedC (s : Sampler W) (Q : QBytesForgerC prims W) :
    (qBytesToTypedC codec Q).toClassicalWith s =
      bytesToTypedC codec (QBytesForgerC.toClassicalWith (vp := vp) s Q) := by
  unfold QCForger.toClassicalWith bytesToTypedC
  congr 1
  funext pk
  change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
  rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ forwardsUnif0_bImplC]
  rfl

variable (codec) in
/-- `pureBytesToTypedC` around a quantum forger. -/
noncomputable def qPureBytesToTypedC (Q : QPureBytesForgerC prims W) : QEForgerC vp prims W where
  main pk := readPB codec <$> wrap0 (pbImplC codec) (Q.main (encodePublicKey codec pk))
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem toClassicalWith_qPureBytesToTypedC (s : Sampler W) (Q : QPureBytesForgerC prims W) :
    (qPureBytesToTypedC codec Q).toClassicalWith s =
      pureBytesToTypedC codec (QPureBytesForgerC.toClassicalWith (vp := vp) s Q) := by
  unfold QEForgerC.toClassicalWith pureBytesToTypedC
  congr 1
  funext pk
  change toProbCompWith s (_ <$> wrap0 _ _) Q.ρ₀ = _
  rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ forwardsUnif0_pbImplC]
  rfl

variable (codec) in
/-- The internal quantum forger from one against the byte-level external pure interface. -/
noncomputable def qPureBytesToInternalC (Q : QPureBytesForgerC prims W) : QCForger vp prims W :=
  qToInternalC (qPureBytesToTypedC codec Q)

theorem toClassicalWith_qPureBytesToInternalC (s : Sampler W) (Q : QPureBytesForgerC prims W) :
    (qPureBytesToInternalC codec Q).toClassicalWith s =
      toInternalC (pureBytesToTypedC codec (QPureBytesForgerC.toClassicalWith (vp := vp) s Q)) := by
  rw [qPureBytesToInternalC, toClassicalWith_qToInternalC, toClassicalWith_qPureBytesToTypedC]

/-- The classical linear form at the external pure interface. -/
theorem ext_chosenRand_linear (hS : Structural vp prims) (B : EForgerC vp prims) :
    extSufAdvC pkSeedDist B + linIdealC pkSeedDist (toInternalC B) ≤
      linRealC pkSeedDist (toInternalC B) :=
  le_trans (add_le_add (ext_chosen_advantage_le B) le_rfl)
    (slhdsa_suf_cma_chosenRand_final_linear hS _)

/-- The classical linear form on byte strings (internal interface). -/
theorem bytes_chosenRand_linear (hS : Structural vp prims) (B : BytesForgerC vp prims) :
    bytesSufAdvC codec pkSeedDist B + linIdealC pkSeedDist (bytesToTypedC codec B) ≤
      linRealC pkSeedDist (bytesToTypedC codec B) :=
  le_trans (add_le_add (bytes_chosen_advantage_le B) le_rfl)
    (slhdsa_suf_cma_chosenRand_final_linear hS _)

/-- The classical linear form on byte strings (external pure interface). -/
theorem pure_bytes_chosenRand_linear (hS : Structural vp prims) (B : PureBytesForgerC vp prims) :
    pureBytesSufAdvC codec pkSeedDist B +
        linIdealC pkSeedDist (toInternalC (pureBytesToTypedC codec B)) ≤
      linRealC pkSeedDist (toInternalC (pureBytesToTypedC codec B)) :=
  le_trans (add_le_add
      ((pure_bytes_chosen_advantage_le B).trans (ext_chosen_advantage_le _)) le_rfl)
    (slhdsa_suf_cma_chosenRand_final_linear hS _)

/-- **SUF-CMA of the external pure interface with caller-chosen `opt_rand` against every quantum
forger** (queries `((M, ctx), addrnd)`): at most `qBoundLC` of the internal quantum forger
`qToInternalC Q`. -/
theorem slhdsa_pure_suf_cma_chosenRand_quantum (hS : Structural vp prims)
    (Q : QEForgerC vp prims W) :
    qExtSufAdvC pkSeedDist Q ≤ qBoundLC pkSeedDist (qToInternalC Q) :=
  le_of_forall_classical_of_tendsto (f := extSufAdvC pkSeedDist)
    (g := fun B ↦ boundFinalLC pkSeedDist (toInternalC B))
    (slhdsa_pure_suf_cma_chosenRand_final_lazy hS) (fun k ↦ Q.toClassicalWith (sampN k))
    (tendsto_extSufAdvC bornApprox_sampN Q)
    (by simpa only [toClassicalWith_qToInternalC] using
      tendsto_boundFinalLC bornApprox_sampN (qToInternalC Q))

/-- **The external pure interface, linear form.** -/
theorem slhdsa_pure_suf_cma_chosenRand_linear_quantum (hS : Structural vp prims)
    (Q : QEForgerC vp prims W) :
    qExtSufAdvC pkSeedDist Q + qLinIdealC pkSeedDist (qToInternalC Q) ≤
      qLinRealC pkSeedDist (qToInternalC Q) := by
  have hI : Tendsto (fun k ↦ linIdealC pkSeedDist (toInternalC (Q.toClassicalWith (sampN k))))
      atTop (𝓝 (qLinIdealC pkSeedDist (qToInternalC Q))) :=
    (tendsto_linIdealC bornApprox_sampN (qToInternalC Q)).congr fun k ↦ by
      rw [toClassicalWith_qToInternalC]
  have hR : Tendsto (fun k ↦ linRealC pkSeedDist (toInternalC (Q.toClassicalWith (sampN k))))
      atTop (𝓝 (qLinRealC pkSeedDist (qToInternalC Q))) :=
    (tendsto_linRealC bornApprox_sampN (qToInternalC Q)).congr fun k ↦ by
      rw [toClassicalWith_qToInternalC]
  exact le_of_forall_classical_of_tendsto
    (f := fun B ↦ extSufAdvC pkSeedDist B + linIdealC pkSeedDist (toInternalC B))
    (g := fun B ↦ linRealC pkSeedDist (toInternalC B))
    (ext_chosenRand_linear hS) (fun k ↦ Q.toClassicalWith (sampN k))
    ((tendsto_extSufAdvC bornApprox_sampN Q).add hI) hR

/-- **SUF-CMA of SLH-DSA on byte strings (internal interface, `byteSign` / `byteVerify`) with
caller-chosen `opt_rand` against every quantum forger.** -/
theorem slhdsa_bytes_suf_cma_chosenRand_quantum (hS : Structural vp prims)
    (Q : QBytesForgerC prims W) :
    qBytesSufAdvC codec pkSeedDist Q ≤ qBoundLC pkSeedDist (qBytesToTypedC codec Q) :=
  le_of_forall_classical_of_tendsto (f := bytesSufAdvC codec pkSeedDist)
    (g := fun B ↦ boundFinalLC pkSeedDist (bytesToTypedC codec B))
    (slhdsa_bytes_suf_cma_chosenRand_final_lazy hS)
    (fun k ↦ QBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)
    (tendsto_bytesSufAdvC bornApprox_sampN Q)
    (by simpa only [toClassicalWith_qBytesToTypedC] using
      tendsto_boundFinalLC bornApprox_sampN (qBytesToTypedC codec Q))

/-- **Byte strings (internal interface), linear form.** -/
theorem slhdsa_bytes_suf_cma_chosenRand_linear_quantum (hS : Structural vp prims)
    (Q : QBytesForgerC prims W) :
    qBytesSufAdvC codec pkSeedDist Q + qLinIdealC pkSeedDist (qBytesToTypedC codec Q) ≤
      qLinRealC pkSeedDist (qBytesToTypedC codec Q) := by
  have hI : Tendsto (fun k ↦ linIdealC pkSeedDist
      (bytesToTypedC codec (QBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)))
      atTop (𝓝 (qLinIdealC pkSeedDist (qBytesToTypedC codec Q))) :=
    (tendsto_linIdealC bornApprox_sampN (qBytesToTypedC codec Q)).congr fun k ↦ by
      rw [toClassicalWith_qBytesToTypedC]
  have hR : Tendsto (fun k ↦ linRealC pkSeedDist
      (bytesToTypedC codec (QBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)))
      atTop (𝓝 (qLinRealC pkSeedDist (qBytesToTypedC codec Q))) :=
    (tendsto_linRealC bornApprox_sampN (qBytesToTypedC codec Q)).congr fun k ↦ by
      rw [toClassicalWith_qBytesToTypedC]
  exact le_of_forall_classical_of_tendsto
    (f := fun B ↦ bytesSufAdvC codec pkSeedDist B + linIdealC pkSeedDist (bytesToTypedC codec B))
    (g := fun B ↦ linRealC pkSeedDist (bytesToTypedC codec B))
    (bytes_chosenRand_linear hS) (fun k ↦ QBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)
    ((tendsto_bytesSufAdvC bornApprox_sampN Q).add hI) hR

/-- **SUF-CMA of SLH-DSA on byte strings (external pure interface, `byteSignPure` /
`byteVerifyPure`, the Rust `slh_sign` / `try_sign_with_context(msg, ctx, opt_rand)`) with
caller-chosen `opt_rand` against every quantum forger.** -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand_quantum (hS : Structural vp prims)
    (Q : QPureBytesForgerC prims W) :
    qPureBytesSufAdvC codec pkSeedDist Q ≤ qBoundLC pkSeedDist (qPureBytesToInternalC codec Q) :=
  le_of_forall_classical_of_tendsto (f := pureBytesSufAdvC codec pkSeedDist)
    (g := fun B ↦ boundFinalLC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (slhdsa_pure_bytes_suf_cma_chosenRand_final_lazy hS)
    (fun k ↦ QPureBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)
    (tendsto_pureBytesSufAdvC bornApprox_sampN Q)
    (by simpa only [toClassicalWith_qPureBytesToInternalC] using
      tendsto_boundFinalLC bornApprox_sampN (qPureBytesToInternalC codec Q))

/-- **Byte strings (external pure interface), linear form.** -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand_linear_quantum (hS : Structural vp prims)
    (Q : QPureBytesForgerC prims W) :
    qPureBytesSufAdvC codec pkSeedDist Q + qLinIdealC pkSeedDist (qPureBytesToInternalC codec Q) ≤
      qLinRealC pkSeedDist (qPureBytesToInternalC codec Q) := by
  have hI : Tendsto (fun k ↦ linIdealC pkSeedDist (toInternalC
      (pureBytesToTypedC codec (QPureBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q))))
      atTop (𝓝 (qLinIdealC pkSeedDist (qPureBytesToInternalC codec Q))) :=
    (tendsto_linIdealC bornApprox_sampN (qPureBytesToInternalC codec Q)).congr fun k ↦ by
      rw [toClassicalWith_qPureBytesToInternalC]
  have hR : Tendsto (fun k ↦ linRealC pkSeedDist (toInternalC
      (pureBytesToTypedC codec (QPureBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q))))
      atTop (𝓝 (qLinRealC pkSeedDist (qPureBytesToInternalC codec Q))) :=
    (tendsto_linRealC bornApprox_sampN (qPureBytesToInternalC codec Q)).congr fun k ↦ by
      rw [toClassicalWith_qPureBytesToInternalC]
  exact le_of_forall_classical_of_tendsto
    (f := fun B ↦ pureBytesSufAdvC codec pkSeedDist B +
      linIdealC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (g := fun B ↦ linRealC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (pure_bytes_chosenRand_linear hS)
    (fun k ↦ QPureBytesForgerC.toClassicalWith (vp := vp) (sampN k) Q)
    ((tendsto_pureBytesSufAdvC bornApprox_sampN Q).add hI) hR

end interfaces

end ChosenRand

end Reduction

#print axioms Reduction.ChosenRand.tendsto_sufAdvC
#print axioms Reduction.ChosenRand.toProbCompWith_qbPrfCC
#print axioms Reduction.ChosenRand.toProbCompWith_qbPrfMsgCL
#print axioms Reduction.ChosenRand.toProbCompWith_qbItsrCL
#print axioms Reduction.ChosenRand.toClassicalWith_qToTcrC
#print axioms Reduction.ChosenRand.toClassicalWith_qToDsprC
#print axioms Reduction.ChosenRand.toClassicalWith_qbTcrArMC
#print axioms Reduction.ChosenRand.toClassicalWith_qrUdC
#print axioms Reduction.ChosenRand.toClassicalWith_qrPreC
#print axioms Reduction.ChosenRand.toClassicalWith_qrTcrTC
#print axioms Reduction.ChosenRand.slhdsa_suf_cma_chosenRand_quantum
#print axioms Reduction.ChosenRand.slhdsa_euf_cma_chosenRand_quantum
#print axioms Reduction.ChosenRand.slhdsa_suf_cma_chosenRand_linear_quantum
#print axioms Reduction.ChosenRand.slhdsa_euf_cma_chosenRand_linear_quantum
#print axioms Reduction.ChosenRand.slhdsa_pure_suf_cma_chosenRand_quantum
#print axioms Reduction.ChosenRand.slhdsa_pure_suf_cma_chosenRand_linear_quantum
#print axioms Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_quantum
#print axioms Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_linear_quantum
#print axioms Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_quantum
#print axioms Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_linear_quantum
