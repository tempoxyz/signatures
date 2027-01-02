/-
Full QROM-native signing-query EUF-CMA security reduction for FIPS 204 ML-DSA-44, ML-DSA-65,
and ML-DSA-87, built directly on `VCVio.Quantum.Comp.HistoryEventHybrid`.

Unlike `PQ.PostQuantumEufCma` (which embeds classical ROM adversaries into QROM), this module
models a **genuine quantum adversary** `x : QuantumComp L (qromSignSpec X (CommitHashBytes p) k M Sig) W A`
that makes:
- **arbitrary adaptive quantum superposition queries** (width `k`) to the commitment-hash
  random oracle `H : X → CommitHashBytes p` (port `.inl ()`), interleaved with
- **adaptive classical signing-oracle queries** on messages `m : M` (port `.inr m`),
  returning signatures `σ : Sig` and logging `m` into the classical history `h.signedMsgs`
  while dynamically recording the transcript's commitment-hash reprogramming in `h.programmed`.

The EUF-CMA winning predicate `qromEufCmaAccept` checks both **freshness** (`m* ∉ h.signedMsgs`)
and **verification** (`verify key m* σ*`). Using `QuantumRuntime.rpow_inv_two_historyEventMass_le`
and `QuantumRuntime.rpow_inv_two_meanHistoryEventMass_le`, we prove that replacing the real
quantum random oracle `H` with the dynamically history-reprogrammed oracle `overlayFn H h.programmed`
shifts the root QROM EUF-CMA advantage by at most `qH * √δ` for any `qH`-query quantum adversary
whose per-round mean Kraus disagreement on the reprogrammed signing commitments is at most `δ`.
-/

module

public import VCVio.Quantum.Comp.HistoryEventHybrid
public import VCVio.Quantum.Oracle.ParallelHybrid
public import PQ.QromOracle

public section

namespace MldsaQuantum.PQ

open MeasureTheory Matrix Quantum Quantum.QuantumComp Quantum.QuantumRuntime MLDSA MLDSA.Concrete
open scoped ENNReal ComplexOrder Kronecker

universe u v w

/-! ### 1. QROM + classical signing-oracle specification and history -/

/-- Combined quantum oracle specification for QROM EUF-CMA:
- Port `.inl ()`: width-`k` quantum superposition query to `H : X → Y`.
- Port `.inr m`: classical signing query on message `m : M` returning `σ : Sig`. -/
@[expose]
def qromSignSpec (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (M Sig : Type) : QuantumOracleSpec.{0, 0} where
  Port := Unit ⊕ M
  In := Sum.elim (fun _ => QReg.of (Fin k → X × Y)) (fun _ => QReg.of Unit)
  Out := Sum.elim (fun _ => QReg.of (Fin k → X × Y)) (fun _ => QReg.of Unit)
  Result := Sum.elim (fun _ => Unit) (fun _ => Sig)

/-- Selector identifying quantum hash-oracle ports (`.inl ()`) vs classical signing ports (`.inr m`). -/
@[expose]
def isQromHashPort {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} {M Sig : Type} : (qromSignSpec X Y k M Sig).Port → Bool
  | .inl () => true
  | .inr _ => false

theorem isQromHashPort_eq_true_iff {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} {M Sig : Type} (i : (qromSignSpec X Y k M Sig).Port) :
    isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) i = true ↔ i = .inl () := by
  cases i with
  | inl u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | inr m => simp [isQromHashPort]

/-- Classical history threaded through a QROM EUF-CMA execution: the list of queried messages
`signedMsgs` (for EUF-CMA freshness) and the dynamically reprogrammed oracle table `programmed`
(installed by simulated signing queries). -/
structure QromSignHistory (X Y M : Type) where
  signedMsgs : List M
  programmed : X → Option Y

/-- Empty initial history before any signing query. -/
@[expose]
def QromSignHistory.empty {X Y M : Type} : QromSignHistory X Y M where
  signedMsgs := []
  programmed := fun _ => none

/-- Base oracle `H` overlaid with the dynamically reprogrammed entries `over`. -/
@[expose]
def overlayFn {X Y : Type} (H : X → Y) (over : X → Option Y) (x : X) : Y :=
  (over x).getD (H x)

theorem overlayFn_eq_of_none {X Y : Type} (H : X → Y) (over : X → Option Y) {x : X}
    (hx : over x = none) : overlayFn H over x = H x := by
  simp [overlayFn, hx]

/-- History update on oracle queries: quantum hash queries leave history unchanged; classical
signing queries on `m` returning `σ` record `m` in `signedMsgs` and apply `reprogram m σ`. -/
@[expose]
def qromSignQueryHistory {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} {M Sig : Type}
    (reprogram : M → Sig → (X → Option Y) → (X → Option Y)) :
    ∀ (i : (qromSignSpec X Y k M Sig).Port), (qromSignSpec X Y k M Sig).Result i →
      QromSignHistory X Y M → QromSignHistory X Y M
  | .inl (), (), h => h
  | .inr m, σ, h => { signedMsgs := m :: h.signedMsgs, programmed := reprogram m σ h.programmed }

/-! ### 2. Real vs history-reprogrammed QROM EUF-CMA runtimes -/

section Runtimes

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {k : ℕ} {M Sig : Type}

/-- Combined history-dependent runtime step: on `.inl ()`, runs the parallel quantum oracle for
`oracleFn h`; on `.inr m`, runs the classical signing sub-instrument `signStep h m`. -/
@[expose]
noncomputable def qromSignStep
    (oracleFn : QromSignHistory X Y M → X → Y)
    (signStep : QromSignHistory X Y M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig) :
    QromSignHistory X Y M → ∀ i : (qromSignSpec X Y k M Sig).Port,
      SubInstrument ((qromSignSpec X Y k M Sig).In i × QReg.of Unit)
        ((qromSignSpec X Y k M Sig).Out i × QReg.of Unit)
        ((qromSignSpec X Y k M Sig).Result i)
  | h, .inl () => (parallelOracleQuery (oracleFn h) k).frame (QReg.of Unit)
  | h, .inr m => signStep h m

/-- Kraus operator corresponding to `qromSignStep` on each port and outcome. -/
@[expose]
noncomputable def qromSignKraus
    (oracleFn : QromSignHistory X Y M → X → Y)
    (signKraus : QromSignHistory X Y M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ) :
    QromSignHistory X Y M → ∀ i : (qromSignSpec X Y k M Sig).Port,
      (qromSignSpec X Y k M Sig).Result i →
      Matrix ((qromSignSpec X Y k M Sig).Out i × QReg.of Unit)
        ((qromSignSpec X Y k M Sig).In i × QReg.of Unit) ℂ
  | h, .inl (), () => parallelOracleUnitary (oracleFn h) k ⊗ₖ (1 : Matrix Unit Unit ℂ)
  | h, .inr m, σ => signKraus h m σ

theorem qromSignStep_branch
    (oracleFn : QromSignHistory X Y M → X → Y)
    (signStep : QromSignHistory X Y M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : QromSignHistory X Y M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ h m σ, (signStep h m).branch σ = MatrixMap.conj (signKraus h m σ)) :
    ∀ h i r, (qromSignStep (k := k) oracleFn signStep h i).branch r =
      MatrixMap.conj (qromSignKraus (k := k) oracleFn signKraus h i r) := by
  intro h i r
  cases i with
  | inl u =>
    cases u; cases r
    simp only [qromSignStep, qromSignKraus, DSubInstrument.branch_frame_apply,
      branch_parallelOracleQuery, MatrixMap.amplify_conj]
    rfl
  | inr m => exact hsign h m r

/-! ### 3. QROM-native signing-query EUF-CMA event mass and reduction theorems -/

open scoped Classical in
/-- Terminal EUF-CMA acceptance predicate: the adversary's forged `(m*, σ*)` must be **fresh**
(`m* ∉ h.signedMsgs`) and pass verification (`verify m* σ* = true`). -/
@[expose]
noncomputable def qromEufCmaAccept {W : QReg → Type w} [DecidableEq M]
    (verify : M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (leaf : QromSignHistory X Y M × (Σ B, W B)) : Bool :=
  let (mStar, σStar) := forge leaf.2
  !(leaf.1.signedMsgs.contains mStar) && verify mStar σStar

/-- Exact QROM-native EUF-CMA winning probability of a quantum adversary `x` making adaptive
quantum superposition queries to `oracleFn` interleaved with classical signing queries `signStep`. -/
@[expose]
noncomputable def qromEufCmaMass {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    [DecidableEq M]
    (I : L.Interp)
    (reprogram : M → Sig → (X → Option Y) → (X → Option Y))
    (oracleFn : QromSignHistory X Y M → X → Y)
    (signStep : QromSignHistory X Y M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (verify : M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : QuantumComp L (qromSignSpec X Y k M Sig) W A)
    (ρ : SubState A) : ℝ≥0∞ :=
  historyEventMass
    (fun _ _ h => h)
    (qromSignQueryHistory (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) reprogram)
    (QReg.of Unit)
    (fun o _ => (I o).frame (QReg.of Unit))
    (fun i E e h => (QuantumRuntime.mk (QReg.of Unit) (SubState.basis ())
      (qromSignStep (k := k) oracleFn signStep h)).queryStep i E e)
    (qromEufCmaAccept verify forge)
    x QromSignHistory.empty
    (ρ.matrix ⊗ₖ (SubState.basis ()).matrix)

/-- **Per-key full QROM-native signing-query EUF-CMA reprogramming bound.**
For any quantum adversary `x` making adaptive width-`k` quantum superposition queries to `H`
interleaved with adaptive classical signing queries, the root QROM EUF-CMA advantage under the
real oracle `H` is bounded by the root advantage under the dynamically history-reprogrammed
oracle `overlayFn H h.programmed` plus the sum over all quantum hash-query ranks `n` of the
square-root Kraus disagreement on the reprogrammed signing commitments. -/
theorem qrom_euf_cma_reprogramming_le {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    [DecidableEq M]
    (I : L.Interp)
    (reprogram : M → Sig → (X → Option Y) → (X → Option Y))
    (H : X → Y)
    (signStep : QromSignHistory X Y M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : QromSignHistory X Y M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ h m σ, (signStep h m).branch σ = MatrixMap.conj (signKraus h m σ))
    (verify : M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : QuantumComp L (qromSignSpec X Y k M Sig) W A)
    (ρ : SubState A) :
    (qromEufCmaMass I reprogram (fun _ => H) signStep verify forge x ρ) ^ (2⁻¹ : ℝ) ≤
      (qromEufCmaMass I reprogram (fun h => overlayFn H h.programmed) signStep verify forge x ρ) ^ (2⁻¹ : ℝ) +
      ∑' n, rankKrausWeight I
        (isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig))
        (fun _ _ h => h)
        (qromSignQueryHistory (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) reprogram)
        (SubState.basis ())
        (s₀ := qromSignStep (k := k) (fun h => overlayFn H h.programmed) signStep)
        (fun h i r => qromSignKraus (k := k) (fun h => overlayFn H h.programmed) signKraus h i r -
          qromSignKraus (k := k) (fun _ => H) signKraus h i r)
        x QromSignHistory.empty (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) n ^ (2⁻¹ : ℝ) := by
  have hcommon : ∀ h i r,
      isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) i = false →
      qromSignKraus (k := k) (fun h => overlayFn H h.programmed) signKraus h i r =
        qromSignKraus (k := k) (fun _ => H) signKraus h i r := by
    intro h i r hi
    cases i with
    | inl u => cases u; simp [isQromHashPort] at hi
    | inr m => rfl
  exact rpow_inv_two_historyEventMass_le I
    (isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig))
    (fun _ _ h => h)
    (qromSignQueryHistory (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) reprogram)
    (SubState.basis ())
    (qromSignStep_branch (fun h => overlayFn H h.programmed) signStep signKraus hsign)
    (qromSignStep_branch (fun _ => H) signStep signKraus hsign)
    hcommon
    (qromEufCmaAccept verify forge)
    x QromSignHistory.empty
    (ρ.prod (SubState.basis ())).posSemidef

/-- **Key-averaged `qH`-query full QROM-native signing-query EUF-CMA bound.**
Averaging over all key pairs and random oracles `key : K` with weight `keyWeight key`, for any
adaptive quantum adversary `x key` making at most `qH` width-`k` quantum superposition queries
to `H` (and arbitrary adaptive classical signing queries), if the mean per-round Kraus
disagreement on the dynamically reprogrammed signing-commitment set is at most `δ`, then:
```
(Adv_QROM-EUF-CMA(real))^(1/2) ≤ (Adv_QROM-EUF-CMA(reprogrammed))^(1/2) + qH · δ^(1/2)
```
-/
theorem qrom_euf_cma_mean_bound_le {K : Type*} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    [DecidableEq M]
    (keyWeight : K → ℝ≥0∞)
    (I : L.Interp)
    (reprogram : M → Sig → (X → Option Y) → (X → Option Y))
    (H : K → X → Y)
    (signStep : K → QromSignHistory X Y M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : K → QromSignHistory X Y M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ key h m σ, (signStep key h m).branch σ = MatrixMap.conj (signKraus key h m σ))
    (verify : K → M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : K → QuantumComp L (qromSignSpec X Y k M Sig) W A)
    (ρ : SubState A)
    (qH : ℕ) (hqH : ∀ key, (x key).IsQueryBoundAt (.inl ()) qH)
    (δ : ℝ≥0∞)
    (hδ : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I
        (isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig))
        (fun _ _ h => h)
        (qromSignQueryHistory (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) reprogram)
        (SubState.basis ())
        (s₀ := qromSignStep (k := k) (fun h => overlayFn (H key) h.programmed) (signStep key))
        (fun h i r => qromSignKraus (k := k) (fun h => overlayFn (H key) h.programmed) (signKraus key) h i r -
          qromSignKraus (k := k) (fun _ => H key) (signKraus key) h i r)
        (x key) QromSignHistory.empty (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) n) ≤ δ) :
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun _ => H key) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) ≤
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun h => overlayFn (H key) h.programmed) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) +
    (qH : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) := by
  have hcommon : ∀ key h i r,
      isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) i = false →
      qromSignKraus (k := k) (fun h => overlayFn (H key) h.programmed) (signKraus key) h i r =
        qromSignKraus (k := k) (fun _ => H key) (signKraus key) h i r := by
    intro key h i r hi
    cases i with
    | inl u => cases u; simp [isQromHashPort] at hi
    | inr m => rfl
  exact rpow_inv_two_meanHistoryEventMass_le I
    (isQromHashPort (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig))
    (fun _ _ h => h)
    (qromSignQueryHistory (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig) reprogram)
    (SubState.basis ())
    keyWeight
    (fun key => qromSignStep_branch (fun h => overlayFn (H key) h.programmed) (signStep key) (signKraus key) (hsign key))
    (fun key => qromSignStep_branch (fun _ => H key) (signStep key) (signKraus key) (hsign key))
    hcommon
    (fun key => qromEufCmaAccept (verify key) forge)
    x QromSignHistory.empty
    (ρ.prod (SubState.basis ())).posSemidef
    (.inl ())
    (isQromHashPort_eq_true_iff (X := X) (Y := Y) (k := k) (M := M) (Sig := Sig))
    qH hqH δ hδ

end Runtimes

/-! ### 4. Concrete FIPS 204 ML-DSA-44 / ML-DSA-65 / ML-DSA-87 QROM EUF-CMA instantiations -/

/-- **Full QROM-native signing-query EUF-CMA reprogramming bound for ML-DSA-44** (256-bit `c̃`). -/
theorem qrom_euf_cma_mldsa44 {K X M Sig : Type} [Fintype X] [DecidableEq X] [DecidableEq M]
    {k : ℕ} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (keyWeight : K → ℝ≥0∞) (I : L.Interp)
    (reprogram : M → Sig → (X → Option (CommitHashBytes mldsa44)) → (X → Option (CommitHashBytes mldsa44)))
    (H : K → X → CommitHashBytes mldsa44)
    (signStep : K → QromSignHistory X (CommitHashBytes mldsa44) M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : K → QromSignHistory X (CommitHashBytes mldsa44) M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ key h m σ, (signStep key h m).branch σ = MatrixMap.conj (signKraus key h m σ))
    (verify : K → M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : K → QuantumComp L (qromSignSpec X (CommitHashBytes mldsa44) k M Sig) W A)
    (ρ : SubState A)
    (qH : ℕ) (hqH : ∀ key, (x key).IsQueryBoundAt (.inl ()) qH)
    (δ : ℝ≥0∞)
    (hδ : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I
        (isQromHashPort (X := X) (Y := CommitHashBytes mldsa44) (k := k) (M := M) (Sig := Sig))
        (fun _ _ h => h)
        (qromSignQueryHistory (X := X) (Y := CommitHashBytes mldsa44) (k := k) (M := M) (Sig := Sig) reprogram)
        (SubState.basis ())
        (s₀ := qromSignStep (k := k) (fun h => overlayFn (H key) h.programmed) (signStep key))
        (fun h i r => qromSignKraus (k := k) (fun h => overlayFn (H key) h.programmed) (signKraus key) h i r -
          qromSignKraus (k := k) (fun _ => H key) (signKraus key) h i r)
        (x key) QromSignHistory.empty (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) n) ≤ δ) :
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun _ => H key) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) ≤
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun h => overlayFn (H key) h.programmed) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) +
    (qH : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) :=
  qrom_euf_cma_mean_bound_le keyWeight I reprogram H signStep signKraus hsign verify forge x ρ qH hqH δ hδ

/-- **Full QROM-native signing-query EUF-CMA reprogramming bound for ML-DSA-65** (384-bit `c̃`). -/
theorem qrom_euf_cma_mldsa65 {K X M Sig : Type} [Fintype X] [DecidableEq X] [DecidableEq M]
    {k : ℕ} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (keyWeight : K → ℝ≥0∞) (I : L.Interp)
    (reprogram : M → Sig → (X → Option (CommitHashBytes mldsa65)) → (X → Option (CommitHashBytes mldsa65)))
    (H : K → X → CommitHashBytes mldsa65)
    (signStep : K → QromSignHistory X (CommitHashBytes mldsa65) M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : K → QromSignHistory X (CommitHashBytes mldsa65) M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ key h m σ, (signStep key h m).branch σ = MatrixMap.conj (signKraus key h m σ))
    (verify : K → M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : K → QuantumComp L (qromSignSpec X (CommitHashBytes mldsa65) k M Sig) W A)
    (ρ : SubState A)
    (qH : ℕ) (hqH : ∀ key, (x key).IsQueryBoundAt (.inl ()) qH)
    (δ : ℝ≥0∞)
    (hδ : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I
        (isQromHashPort (X := X) (Y := CommitHashBytes mldsa65) (k := k) (M := M) (Sig := Sig))
        (fun _ _ h => h)
        (qromSignQueryHistory (X := X) (Y := CommitHashBytes mldsa65) (k := k) (M := M) (Sig := Sig) reprogram)
        (SubState.basis ())
        (s₀ := qromSignStep (k := k) (fun h => overlayFn (H key) h.programmed) (signStep key))
        (fun h i r => qromSignKraus (k := k) (fun h => overlayFn (H key) h.programmed) (signKraus key) h i r -
          qromSignKraus (k := k) (fun _ => H key) (signKraus key) h i r)
        (x key) QromSignHistory.empty (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) n) ≤ δ) :
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun _ => H key) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) ≤
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun h => overlayFn (H key) h.programmed) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) +
    (qH : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) :=
  qrom_euf_cma_mean_bound_le keyWeight I reprogram H signStep signKraus hsign verify forge x ρ qH hqH δ hδ

/-- **Full QROM-native signing-query EUF-CMA reprogramming bound for ML-DSA-87** (512-bit `c̃`). -/
theorem qrom_euf_cma_mldsa87 {K X M Sig : Type} [Fintype X] [DecidableEq X] [DecidableEq M]
    {k : ℕ} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    (keyWeight : K → ℝ≥0∞) (I : L.Interp)
    (reprogram : M → Sig → (X → Option (CommitHashBytes mldsa87)) → (X → Option (CommitHashBytes mldsa87)))
    (H : K → X → CommitHashBytes mldsa87)
    (signStep : K → QromSignHistory X (CommitHashBytes mldsa87) M → M →
      SubInstrument (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) Sig)
    (signKraus : K → QromSignHistory X (CommitHashBytes mldsa87) M → M → Sig →
      Matrix (QReg.of Unit × QReg.of Unit) (QReg.of Unit × QReg.of Unit) ℂ)
    (hsign : ∀ key h m σ, (signStep key h m).branch σ = MatrixMap.conj (signKraus key h m σ))
    (verify : K → M → Sig → Bool) (forge : (Σ B, W B) → M × Sig)
    (x : K → QuantumComp L (qromSignSpec X (CommitHashBytes mldsa87) k M Sig) W A)
    (ρ : SubState A)
    (qH : ℕ) (hqH : ∀ key, (x key).IsQueryBoundAt (.inl ()) qH)
    (δ : ℝ≥0∞)
    (hδ : ∀ n, (∑' key, keyWeight key *
      rankKrausWeight I
        (isQromHashPort (X := X) (Y := CommitHashBytes mldsa87) (k := k) (M := M) (Sig := Sig))
        (fun _ _ h => h)
        (qromSignQueryHistory (X := X) (Y := CommitHashBytes mldsa87) (k := k) (M := M) (Sig := Sig) reprogram)
        (SubState.basis ())
        (s₀ := qromSignStep (k := k) (fun h => overlayFn (H key) h.programmed) (signStep key))
        (fun h i r => qromSignKraus (k := k) (fun h => overlayFn (H key) h.programmed) (signKraus key) h i r -
          qromSignKraus (k := k) (fun _ => H key) (signKraus key) h i r)
        (x key) QromSignHistory.empty (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) n) ≤ δ) :
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun _ => H key) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) ≤
    (∑' key, keyWeight key *
      qromEufCmaMass I reprogram (fun h => overlayFn (H key) h.programmed) (signStep key) (verify key) forge (x key) ρ) ^ (2⁻¹ : ℝ) +
    (qH : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) :=
  qrom_euf_cma_mean_bound_le keyWeight I reprogram H signStep signKraus hsign verify forge x ρ qH hqH δ hδ

end MldsaQuantum.PQ
