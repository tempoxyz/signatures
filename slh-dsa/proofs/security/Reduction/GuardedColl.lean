import Reduction.ExternalSuf

/-!
# Strong unforgeability through a message encoding that may collide

`Reduction.Guarded.strongUnforgeableAdvantage_le` (`Reduction/ExternalSuf.lean`) transfers SUF-CMA
from a scheme `alg` to `Guarded.scheme alg enc` when the partial message encoding `enc` is
injective.  An encoding that hashes part of its input (HashSLH-DSA's `PH(M)`, FIPS 205 Alg. 23) is
not injective: two requests with the same digest encode to the same internal message.  This file
proves the transfer for an arbitrary encoding, with one extra term:

* `Guarded.collisionExperiment adv` — run key generation and the forger against the signing
  oracle of `scheme alg enc`, and report whether the forger's output request `e` encodes to the
  same internal message as some *different* request `e'` it sent to the signing oracle.  This is an
  explicit program (no choice): it is the collision finder that reads a collision of `enc` off the
  forger's transcript;
* `Guarded.strongUnforgeableAdvantage_le_add_collision` — for every forger,
  `Adv_SUF(scheme alg enc, adv) ≤ Adv_SUF(alg, reduceS adv) + Pr[collisionExperiment adv]`.

With an injective encoding the collision term is `0` (`collisionExperiment_eq_zero_of_injective`),
which recovers `Guarded.strongUnforgeableAdvantage_le`.

The reduction `reduceS` is the existing one (`Reduction/ExternalSuf.lean`): one run of the forger,
every signing request forwarded once through `enc`, so its signing-query budget is the forger's
(`Guarded.reduceS_queryBound`).
-/

open OracleComp OracleSpec ENNReal

namespace Reduction

namespace Guarded

variable {E M PK SK S ε : Type}

/-- The forger's output request collides with a request in its signing log: some logged request
`e'` other than `e` encodes to the same internal message as `e`. -/
def Collides (enc : E → Except ε M) (log : QueryLog (E →ₒ Except ε S)) (e : E) : Prop :=
  ∃ entry ∈ log, entry.1 ≠ e ∧ ∃ m, enc entry.1 = .ok m ∧ enc e = .ok m

open scoped Classical in
/-- **The collision finder.**  Key generation, one run of the forger against the signing oracle of
`scheme alg enc`, then report whether the output request collides with a logged one
(`Collides`).  A run that returns `true` exhibits two different requests with the same internal
message, both known to this program. -/
noncomputable def collisionExperiment (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (adv : SignatureAlg.StrongUnforgeableAdversary (scheme alg enc)) :
    ProbComp Bool := do
  let (pk, sk) ← alg.keygen
  let (out, log) ← (scheme alg enc).runWithSigningOracle pk sk (adv.main pk)
  return decide (Collides enc log out.1)

/-- If the pair `(e, .ok σ)` is fresh for the forger but `(m, σ)` is in the reduction's log, the
forger's log holds a different request with the same encoding. -/
theorem collides_of_pairFresh_of_mem (enc : E → Except ε M) (log : QueryLog (E →ₒ Except ε S))
    (e : E) (m : M) (σ : S) (he : enc e = .ok m)
    (hfresh : (⟨e, Except.ok σ⟩ : (_ : E) × Except ε S) ∉ log)
    (hmem : (⟨m, σ⟩ : (_ : M) × S) ∈ decodeLog enc log) : Collides enc log e := by
  obtain ⟨⟨e', s⟩, hw, hdec⟩ := List.mem_filterMap.mp hmem
  cases he' : enc e' with
  | error x => simp [he'] at hdec
  | ok m'' =>
    cases s with
    | error x => simp [he'] at hdec
    | ok σ' =>
      simp only [he', Option.some.injEq, Sigma.mk.injEq] at hdec
      obtain ⟨rfl, hσ⟩ := hdec
      have hσ' : σ' = σ := eq_of_heq hσ
      subst hσ'
      refine ⟨⟨e', Except.ok σ'⟩, hw, ?_, m'', he', he⟩
      rintro rfl
      exact hfresh hw

/-- Without collisions of `enc` on its domain the collision finder never succeeds. -/
theorem not_collides_of_injective (enc : E → Except ε M)
    (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (log : QueryLog (E →ₒ Except ε S)) (e : E) : ¬ Collides enc log e := by
  rintro ⟨entry, -, hne, m, h1, h2⟩
  exact hne (hinj _ _ m h1 h2)

set_option linter.style.longLine false in
open scoped Classical in
/-- **SUF-CMA transfer through an encoding that may collide.**  For any encoding `enc` and any
strong forger `adv` against `scheme alg enc`, its advantage is at most the advantage of
`reduceS alg enc fallback adv` against `alg` plus the probability that the collision finder
`collisionExperiment alg enc adv` succeeds. -/
theorem strongUnforgeableAdvantage_le_add_collision (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (fallback : M × S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (scheme alg enc)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (reduceS alg enc fallback adv) +
        Pr{let b ← collisionExperiment alg enc adv}[b = true] := by
  -- One run of the forger, recording the reduction's verdict and whether the output collides.
  let combined : ProbComp (Bool × Bool) := do
    let (pk, sk) ← alg.keygen
    let (out, log) ← (scheme alg enc).runWithSigningOracle pk sk (adv.main pk)
    let verified ← alg.verify pk (readForgery enc fallback out).1 (readForgery enc fallback out).2
    return (!SignatureAlg.signingLogContains (decodeLog enc log)
        (readForgery enc fallback out).1 (readForgery enc fallback out).2 && verified,
      decide (Collides enc log out.1))
  -- The forger's win implies the reduction's win or a collision, run by run.
  have hwin : Pr{let b ← SignatureAlg.strongUnforgeableExperiment adv}[b = true] ≤
      Pr{let z ← combined}[z.1 = true ∨ z.2 = true] := by
    simp only [SignatureAlg.strongUnforgeableExperiment, combined]
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨pk, sk⟩
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨⟨e, s⟩, log⟩
    cases he : enc e with
    | error x => simp [scheme, he]
    | ok m =>
      cases s with
      | error x => simp [scheme, he]
      | ok σ =>
        simp only [scheme, readForgery, he]
        apply prEvent_bind_mono_of_forall_le
        intro verified
        by_cases hf : (⟨e, Except.ok σ⟩ : (_ : E) × Except ε S) ∈ log
        · simp [SignatureAlg.signingLogContains, hf]
        · by_cases hm : (⟨m, σ⟩ : (_ : M) × S) ∈ decodeLog enc log
          · have hc := collides_of_pairFresh_of_mem enc log e m σ he hf hm
            simp [SignatureAlg.signingLogContains, hf, hc]
            split_ifs <;> simp
          · simp [SignatureAlg.signingLogContains, hf, hm]
            split_ifs <;> simp_all
  -- The first component is the reduction's experiment.
  have hred : Pr{let z ← combined}[z.1 = true] ≤
      Pr{let b ← SignatureAlg.strongUnforgeableExperiment (reduceS alg enc fallback adv)}[
        b = true] := by
    rw [strongUnforgeableExperiment_reduceS]
    simp only [combined]
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨pk, sk⟩
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨out, log⟩
    apply prEvent_bind_mono_of_forall_le
    intro verified
    simp
  -- The second component is the collision finder (the verification draw only loses mass).
  have hcol : Pr{let z ← combined}[z.2 = true] ≤
      Pr{let b ← collisionExperiment alg enc adv}[b = true] := by
    simp only [combined, collisionExperiment]
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨pk, sk⟩
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨out, log⟩
    apply prEvent_bind_le_of_forall_le
    intro verified
    simp
  have key := (hwin.trans (prEvent_or_le _ _ _)).trans (add_le_add hred hcol)
  simpa only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

open scoped Classical in
/-- With an injective encoding the collision finder never succeeds. -/
theorem collisionExperiment_eq_zero_of_injective (alg : SignatureAlg ProbComp M PK SK S)
    (enc : E → Except ε M) (hinj : ∀ e e' m, enc e = .ok m → enc e' = .ok m → e = e')
    (adv : SignatureAlg.StrongUnforgeableAdversary (scheme alg enc)) :
    Pr{let b ← collisionExperiment alg enc adv}[b = true] = 0 := by
  have h : Pr{let b ← collisionExperiment alg enc adv}[b = true] ≤ 0 := by
    simp only [collisionExperiment]
    apply prEvent_bind_le_of_forall_le
    rintro ⟨pk, sk⟩
    apply prEvent_bind_le_of_forall_le
    rintro ⟨out, log⟩
    simp [not_collides_of_injective enc hinj log out.1]
  exact le_antisymm h bot_le

end Guarded

end Reduction

#print axioms Reduction.Guarded.strongUnforgeableAdvantage_le_add_collision
#print axioms Reduction.Guarded.collisionExperiment_eq_zero_of_injective
