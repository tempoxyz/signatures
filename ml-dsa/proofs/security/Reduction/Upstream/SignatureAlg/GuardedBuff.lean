/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import Reduction.Upstream.SignatureAlg.Buff
public import Reduction.Upstream.SignatureAlg.Guarded

/-!
# Message binding and exclusive ownership behind a partial message encoding

Message binding (MBS) and both exclusive-ownership properties (S-CEO, S-DEO) transfer from `alg`
to `SignatureAlg.Guarded.scheme alg enc`. S-CEO transfers for every encoding `enc`; MBS and
S-DEO need `enc` to be injective on its domain. An adversary against the wrapped scheme becomes
one against `alg` that decodes its output and, for exclusive ownership, answers signing queries
as `SignatureAlg.Guarded.signingImpl` does.

## Main definitions

* `SignatureAlg.Guarded.reduceMB`, `SignatureAlg.Guarded.reduceEO`: the adversaries against `alg`.

## Main statements

* `SignatureAlg.Guarded.prEvent_messageBindingExperiment_le`,
  `SignatureAlg.Guarded.messageBindingAdvantage_le`: message binding, under every stateful
  interpretation of the ambient oracles and in the random-oracle runtime.
* `SignatureAlg.Guarded.prEvent_conservativeExclusiveOwnershipExperiment_le`,
  `SignatureAlg.Guarded.conservativeExclusiveOwnershipAdvantage_le`: S-CEO, likewise.
* `SignatureAlg.Guarded.prEvent_destructiveExclusiveOwnershipExperiment_le`,
  `SignatureAlg.Guarded.destructiveExclusiveOwnershipAdvantage_le`: S-DEO, likewise.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SignatureAlg

namespace Guarded

variable {ι : Type} {spec : OracleSpec ι} {E M PK SK S ε : Type}

/-- The two encoded messages with the signature if all three are well-formed, `fallback`
otherwise. -/
def readBinding (enc : E → Except ε M) (fallback : PK × M × M × S)
    (out : PK × E × E × Except ε S) : PK × M × M × S :=
  match enc out.2.1, enc out.2.2.1, out.2.2.2 with
  | .ok m, .ok m', .ok σ => (out.1, m, m', σ)
  | _, _, _ => fallback

/-- **The message-binding adversary against `alg`**: run the adversary, decode its output. -/
def reduceMB (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (fallback : PK × M × M × S) (adv : MessageBindingAdversary (scheme alg enc)) :
    MessageBindingAdversary alg where
  main := readBinding enc fallback <$> adv.main

open scoped Classical in
/-- **Message binding transfers** under every stateful interpretation of the ambient oracles. -/
theorem prEvent_messageBindingExperiment_le (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : PK × M × M × S) (adv : MessageBindingAdversary (scheme alg enc))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (messageBindingExperiment adv)).run state}[z.1 = true] ≤
      Pr{let z ← (simulateQ so (messageBindingExperiment
        (reduceMB alg enc fallback adv))).run state}[z.1 = true] := by
  classical
  simp only [messageBindingExperiment, reduceMB, bind_map_left, simulateQ_bind, StateT.run_bind]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨pk, e, e', s⟩, st⟩
  cases he : enc e with
  | error x => simp [scheme, he, StateT.run_pure]
  | ok m =>
    cases s with
    | error x => simp [scheme, he, StateT.run_pure]
    | ok σ' =>
      cases he' : enc e' with
      | error x => simp [scheme, he, he', StateT.run_pure]
      | ok m' =>
        simp only [scheme, readBinding, he, he']
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨b, st''⟩
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨b', st'''⟩
        have hne : e ≠ e' → m ≠ m' := fun hne hm => hne (hinj e e' m he (hm ▸ he'))
        by_cases hee : e = e'
        · simp [hee]
        · simp [hee, hne hee]

/-- **Message binding transfers** in the random-oracle runtime. -/
theorem messageBindingAdvantage_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : PK × M × M × S) (adv : MessageBindingAdversary (scheme alg enc)) :
    messageBindingAdvantage (ProbCompRuntime.rom hs) adv ≤
      messageBindingAdvantage (ProbCompRuntime.rom hs) (reduceMB alg enc fallback adv) :=
  ProbCompRuntime.rom_evalDist_true_le _ _
    (prEvent_messageBindingExperiment_le alg enc hinj fallback adv (romImpl hs) ∅)

/-- The adversary's public key with the encoded message and the signature if both are
well-formed, and the public key with `fallback` otherwise. -/
def readOwnership (enc : E → Except ε M) (fallback : M × S) (out : PK × E × Except ε S) :
    PK × M × S :=
  (out.1, readForgery enc fallback out.2)

/-- **The exclusive-ownership adversary against `alg`**: run the adversary under `signingImpl`,
decode its output. -/
def reduceEO (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (fallback : M × S) (adv : ExclusiveOwnershipAdversary (scheme alg enc)) :
    ExclusiveOwnershipAdversary alg where
  main pk := readOwnership enc fallback <$> simulateQ (signingImpl enc) (adv.main pk)

/-- An entry `(e, .ok σ)` of the forger's log, with `enc e = .ok m`, gives the entry `(m, σ)` of
the reduction's log. -/
theorem mem_decodeLog (enc : E → Except ε M) (log : QueryLog (E →ₒ Except ε S)) (e : E) (m : M)
    (σ : S) (he : enc e = .ok m) (hmem : (⟨e, Except.ok σ⟩ : (_ : E) × Except ε S) ∈ log) :
    (⟨m, σ⟩ : (_ : M) × S) ∈ decodeLog enc log :=
  List.mem_filterMap.mpr ⟨_, hmem, by simp [he]⟩

open scoped Classical in
/-- **S-CEO transfers** under every stateful interpretation of the ambient oracles. -/
theorem prEvent_conservativeExclusiveOwnershipExperiment_le
    (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (fallback : M × S) (adv : ExclusiveOwnershipAdversary (scheme alg enc))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (conservativeExclusiveOwnershipExperiment adv)).run state}[
        z.1 = true] ≤
      Pr{let z ← (simulateQ so (conservativeExclusiveOwnershipExperiment
        (reduceEO alg enc fallback adv))).run state}[z.1 = true] := by
  classical
  simp only [conservativeExclusiveOwnershipExperiment, reduceEO, runWithSigningOracle_map,
    bind_map_left, runWithSigningOracle_signingImpl alg enc]
  simp only [simulateQ_bind, StateT.run_bind]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨pk, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨⟨pk', e, s⟩, log⟩, st'⟩
  cases he : enc e with
  | error x => simp [scheme, he, StateT.run_pure]
  | ok m =>
    cases s with
    | error x => simp [scheme, he, StateT.run_pure]
    | ok σ' =>
      simp only [scheme, readOwnership, readForgery, he, Prod.map]
      apply prEvent_bind_mono_of_forall_le
      rintro ⟨verified, st''⟩
      simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
      by_cases hf : (⟨e, Except.ok σ'⟩ : (_ : E) × Except ε S) ∈ log
      · have ht := mem_decodeLog enc log e m σ' he hf
        simp [signingLogContains, ht, hf]
      · simp [signingLogContains, hf]

/-- **S-CEO transfers** in the random-oracle runtime. -/
theorem conservativeExclusiveOwnershipAdvantage_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (enc : E → Except ε M)
    (fallback : M × S) (adv : ExclusiveOwnershipAdversary (scheme alg enc)) :
    conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (reduceEO alg enc fallback adv) :=
  ProbCompRuntime.rom_evalDist_true_le _ _
    (prEvent_conservativeExclusiveOwnershipExperiment_le alg enc fallback adv (romImpl hs) ∅)

open scoped Classical in
/-- **S-DEO transfers** under every stateful interpretation of the ambient oracles. A logged
answer `.ok σ` on `e₀` means `enc e₀ = .ok m₀`, and `m₀` differs from the forgery's message by
injectivity. -/
theorem prEvent_destructiveExclusiveOwnershipExperiment_le
    (alg : SignatureAlg (OracleComp spec) M PK SK S) (enc : E → Except ε M)
    (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : M × S) (adv : ExclusiveOwnershipAdversary (scheme alg enc))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (destructiveExclusiveOwnershipExperiment adv)).run state}[
        z.1 = true] ≤
      Pr{let z ← (simulateQ so (destructiveExclusiveOwnershipExperiment
        (reduceEO alg enc fallback adv))).run state}[z.1 = true] := by
  classical
  simp only [destructiveExclusiveOwnershipExperiment, reduceEO, runWithSigningOracle_map,
    bind_map_left, runWithSigningOracle_signingImpl alg enc]
  simp only [simulateQ_bind, StateT.run_bind]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨pk, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le_of_support
  rintro ⟨⟨⟨pk', e, s⟩, log⟩, st'⟩ hrun
  have hz := mem_support_of_mem_support_simulateQ_run so _ st hrun
  cases he : enc e with
  | error x => simp [scheme, he, StateT.run_pure]
  | ok m =>
    cases s with
    | error x => simp [scheme, he, StateT.run_pure]
    | ok σ' =>
      have key : (∃ e₀, (⟨e₀, Except.ok σ'⟩ : (_ : E) × Except ε S) ∈ log ∧ ¬e₀ = e) →
          ∃ m₀, (⟨m₀, σ'⟩ : (_ : M) × S) ∈ decodeLog enc log ∧ ¬m₀ = m := by
        rintro ⟨e₀, hmem, hne⟩
        have hsupp := mem_support_sign_of_mem_log _ _ _ _ hz hmem
        cases he₀ : enc e₀ with
        | error x => simp [scheme, he₀] at hsupp
        | ok m₀ =>
          exact ⟨m₀, mem_decodeLog enc log e₀ m₀ σ' he₀ hmem,
            fun h => hne (hinj e₀ e m₀ he₀ (by rw [he, h]))⟩
      simp only [scheme, readOwnership, readForgery, he, Prod.map]
      apply prEvent_bind_mono_of_forall_le
      rintro ⟨verified, st''⟩
      simp
      split_ifs with h1 h2 h2 <;>
        first
        | exact le_rfl
        | exact bot_le
        | exact absurd ⟨⟨h1.1.1, key h1.1.2⟩, h1.2⟩ h2

/-- **S-DEO transfers** in the random-oracle runtime. -/
theorem destructiveExclusiveOwnershipAdvantage_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (enc : E → Except ε M)
    (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (fallback : M × S) (adv : ExclusiveOwnershipAdversary (scheme alg enc)) :
    destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (reduceEO alg enc fallback adv) :=
  ProbCompRuntime.rom_evalDist_true_le _ _
    (prEvent_destructiveExclusiveOwnershipExperiment_le alg enc hinj fallback adv (romImpl hs) ∅)

end Guarded

end SignatureAlg
