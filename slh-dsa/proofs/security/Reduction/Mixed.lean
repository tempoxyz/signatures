import Reduction.GuardedColl
import Reduction.HeadlineSplit
import HashSig.SLHDSA.Concrete.Prehash

/-!
# One key, pure and pre-hash signing: SUF-CMA of the mixed interface

FIPS 205 lets one key sign in pure mode (Alg. 22/24, `M' = 0x00 ‖ |ctx| ‖ ctx ‖ M`) and in
HashSLH-DSA mode (Alg. 23/25, `M' = 0x01 ‖ |ctx| ‖ ctx ‖ OID ‖ PH(M)`).  `Reduction.External` and
`HeadlineSplit` prove SUF-CMA of the pure interface alone.  This file proves it for the interface a
library actually exposes on one key: a signing oracle that accepts **both** kinds of request, and a
forgery that counts in either mode.

* `Mixed.Request D` — a pure request `(M, ctx)` or a pre-hash request `(ph, M, ctx)` with a
  pre-hash function `ph : D` named by a descriptor `desc ph` (OID, width, digest);
* `Mixed.encode desc` — the FIPS 205 message input `M'` of a request;
* `Mixed.mixedAlg` — `Guarded.scheme (internalAlg …) (encode desc)`: every request is signed by the
  internal algorithm on its `M'`, and verified the same way;
* `Mixed.prehashCollision_of_encode_eq` — two different requests with the same `M'` are both pre-hash
  requests with the same pre-hash function and context, different messages and equal digests (a
  collision of that pre-hash function).  Pure and pre-hash requests never share an `M'` (domain
  byte), nor do pre-hash requests with different OIDs (`OidsSeparate`);
* `Mixed.mixed_suf_cma_final_split` — for every strong forger against the mixed interface:
  `Adv ≤ boundFinalSplit (…) + Pr[collision finder]`, where `boundFinalSplit` is the twelve-term
  internal bound of `slhdsa_suf_cma_final_split`, at the explicit internal forger `reduceS adv`
  (same number of signing queries, `Guarded.reduceS_queryBound`), and the collision finder runs the
  forger once and reads a pre-hash collision off its transcript.

Scope: the internal signing function is **not** a request kind.  `Reduction/MixedInternal.lean`
shows why: with an internal-signing oracle on the same key there is a forger whose advantage is the
scheme's correctness probability.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace Mixed

/-- A request to the external interface of one key: pure (FIPS 205 Alg. 22/24) or pre-hash
(Alg. 23/25) with pre-hash function `ph`. -/
inductive Request (D : Type) where
  | pure (message context : List Byte)
  | prehash (ph : D) (message context : List Byte)
  deriving DecidableEq

variable {D : Type} (desc : D → External.PrehashDescriptor)

/-- The FIPS 205 message input `M'` of a request (an error for a context longer than 255 bytes or
a failing digest). -/
def encode : Request D → Except External.Error (List Byte)
  | .pure m c => External.encodePureMessage c m
  | .prehash ph m c => External.encodePrehashMessageWithDescriptor (desc ph) c m

/-- Pre-hash functions are told apart by their OIDs inside `M'`: all OIDs have one length, and
equal OIDs name the same function. -/
structure OidsSeparate : Prop where
  length_eq : ∀ d d', (desc d).oidDer.length = (desc d').oidDer.length
  injective : ∀ d d', (desc d).oidDer = (desc d').oidDer → d = d'

/-- A collision of a pre-hash function between two requests: the same function and context,
different messages, equal digests. -/
def PrehashCollision (r r' : Request D) : Prop :=
  ∃ ph m m' c, r = .prehash ph m c ∧ r' = .prehash ph m' c ∧ m ≠ m' ∧
    (desc ph).digest m = (desc ph).digest m'

theorem encodePrehash_ok_iff (P : External.PrehashDescriptor) (c m x : List Byte) :
    External.encodePrehashMessageWithDescriptor P c m = .ok x ↔
      c.length ≤ 255 ∧ ∃ dg, P.digest m = .ok dg ∧
        x = [1, UInt8.ofNat c.length] ++ c ++ (P.oidDer ++ dg.toList) := by
  by_cases h : c.length ≤ 255
  · cases hd : P.digest m with
    | error e =>
      unfold External.encodePrehashMessageWithDescriptor
      rw [External.requireContext_eq_ok c h, hd]
      simp only [h, true_and, reduceCtorEq, false_and, exists_false, iff_false]
      intro hc; cases hc
    | ok dg =>
      rw [External.encodePrehashMessageWithDescriptor_eq_ok P c m h hd]
      simp [h, eq_comm]
  · unfold External.encodePrehashMessageWithDescriptor
    rw [External.requireContext_eq_error c (by omega)]
    simp only [h, false_and, iff_false]
    intro hc; cases hc

/-- The length byte of `M'` determines the context length (contexts have at most 255 bytes). -/
private theorem len_eq_of_ofNat_eq {c c' : List Byte} (hc : c.length ≤ 255) (hc' : c'.length ≤ 255)
    (h : UInt8.ofNat c.length = UInt8.ofNat c'.length) : c.length = c'.length := by
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  omega

/-- **Two different requests with the same `M'` are a pre-hash collision.** -/
theorem prehashCollision_of_encode_eq (hsep : OidsSeparate desc) (r r' : Request D)
    (x : List Byte) (h : encode desc r = .ok x) (h' : encode desc r' = .ok x) (hne : r ≠ r') :
    PrehashCollision desc r r' := by
  cases r with
  | pure m c =>
    cases r' with
    | pure m' c' =>
      obtain ⟨h1, h2⟩ := encodePureMessage_injective c c' m m' x h h'
      exact absurd (by rw [h1, h2]) hne
    | prehash ph' m' c' =>
      obtain ⟨-, rfl⟩ := (encodePureMessage_ok_iff c m x).1 h
      obtain ⟨-, dg, -, hx⟩ := (encodePrehash_ok_iff _ c' m' _).1 h'
      simp at hx
  | prehash ph m c =>
    cases r' with
    | pure m' c' =>
      obtain ⟨-, rfl⟩ := (encodePureMessage_ok_iff c' m' x).1 h'
      obtain ⟨-, dg, -, hx⟩ := (encodePrehash_ok_iff _ c m _).1 h
      simp at hx
    | prehash ph' m' c' =>
      obtain ⟨hl, dg, hd, rfl⟩ := (encodePrehash_ok_iff _ c m _).1 h
      obtain ⟨hl', dg', hd', hx⟩ := (encodePrehash_ok_iff _ c' m' _).1 h'
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hx
      obtain ⟨hlen, hrest⟩ := hx
      have hcl := len_eq_of_ofNat_eq hl hl' hlen
      have h1 := List.append_inj hrest hcl
      obtain ⟨hcc, hrest2⟩ := h1
      subst hcc
      have h2 := List.append_inj hrest2 (hsep.length_eq ph ph')
      obtain ⟨hoid, hdg⟩ := h2
      have hph := hsep.injective ph ph' hoid
      subst hph
      have hdg' : dg = dg' := Vector.toList_inj.mp hdg
      subst hdg'
      refine ⟨ph, m, m', c, rfl, rfl, ?_, by rw [hd, hd']⟩
      rintro rfl
      exact hne rfl

/-- A run on which the collision finder of the mixed interface succeeds exhibits a pre-hash
collision between the forgery's request and a logged request. -/
theorem prehashCollision_of_collides (hsep : OidsSeparate desc) {S : Type}
    (log : QueryLog (Request D →ₒ Except External.Error S)) (e : Request D)
    (h : Guarded.Collides (encode desc) log e) :
    ∃ entry ∈ log, PrehashCollision desc entry.1 e := by
  obtain ⟨entry, hw, hne, x, h1, h2⟩ := h
  exact ⟨entry, hw, prehashCollision_of_encode_eq desc hsep _ _ x h1 h2 hne⟩


/-! ## The mixed scheme and its SUF-CMA bound -/

section Scheme

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Fintype prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

set_option linter.style.longLine false

variable (vp prims optRand pkSeedDist) in
/-- **One key, pure and pre-hash requests.**  Signing a request runs the internal algorithm
(FIPS 205 Alg. 19) on its `M'`; an encoding error (over-long context, failing digest) is returned
as the signature value and never verifies. -/
noncomputable def mixedAlg :
    SignatureAlg ProbComp (Request D) (PublicKeyCore prims.core) (SecretKeyCore prims.core)
      (Except External.Error (GeneralScheme.SignatureCore vp prims.core)) :=
  Guarded.scheme (internalAlg vp prims optRand pkSeedDist) (encode desc)

/-- The internal forger built from a mixed forger: one run, every request forwarded once as its
`M'` (`Guarded.reduceS`). -/
noncomputable def toInternalMixed
    (A : SignatureAlg.StrongUnforgeableAdversary (mixedAlg desc vp prims optRand pkSeedDist)) :
    SignatureAlg.StrongUnforgeableAdversary (internalAlg vp prims optRand pkSeedDist) :=
  Guarded.reduceS (internalAlg vp prims optRand pkSeedDist) (encode desc) ([], constSig default) A

/-- **SUF-CMA of the mixed interface, generic in the parameter set.**  The advantage of every
strong forger against one key that signs both pure and pre-hash requests is at most the
twelve-term internal bound (`slhdsa_suf_cma_final_split`) at `toInternalMixed A`, plus the
probability that the collision finder reads a collision of `enc` off `A`'s transcript. -/
theorem mixed_suf_cma_final_split (hS : Structural vp prims)
    (A : SignatureAlg.StrongUnforgeableAdversary (mixedAlg desc vp prims optRand pkSeedDist)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      boundFinalSplit pkSeedDist (bPrfWC sufCheck (toInternalMixed desc A).toUnforgeableAdversary)
          (Lazy.bPrfMsgWL sufCheck (toInternalMixed desc A).toUnforgeableAdversary)
          (Lazy.bItsrL (toInternalMixed desc A).toUnforgeableAdversary)
          (toDspr (Lazy.bOpenPreS (toInternalMixed desc A).toUnforgeableAdversary))
          (toTcr (Lazy.bOpenPreS (toInternalMixed desc A).toUnforgeableAdversary))
          (bTcrArS 1 (toInternalMixed desc A).toUnforgeableAdversary)
          (bTcrArS 2 (toInternalMixed desc A).toUnforgeableAdversary)
          (bTcrArS vp.params.len (toInternalMixed desc A).toUnforgeableAdversary)
          (bTcrArS vp.params.k (toInternalMixed desc A).toUnforgeableAdversary)
          (rUd pkSeedDist (Lazy.bWotsS (toInternalMixed desc A).toUnforgeableAdversary))
          (rPre pkSeedDist (Lazy.bWotsS (toInternalMixed desc A).toUnforgeableAdversary))
          (rTcr pkSeedDist (Lazy.bWotsS (toInternalMixed desc A).toUnforgeableAdversary)) +
        Pr{let b ← Guarded.collisionExperiment (internalAlg vp prims optRand pkSeedDist) (encode desc) A}[b = true] :=
  (Guarded.strongUnforgeableAdvantage_le_add_collision _ (encode desc) _ A).trans
    (add_le_add (slhdsa_suf_cma_final_split hS (toInternalMixed desc A)) le_rfl)

/-- **Signing-query budget**: the internal forger makes at most as many signing queries as `A`. -/
theorem toInternalMixed_queryBound
    (A : SignatureAlg.StrongUnforgeableAdversary (mixedAlg desc vp prims optRand pkSeedDist))
    (qs : ℕ) (pk : PublicKeyCore prims.core)
    (h : IsQueryBoundP (A.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP ((toInternalMixed desc A).main pk) (fun i => i.isRight = true) qs :=
  Guarded.reduceS_queryBound _ _ _ A qs pk h

end Scheme

/-! ## The FIPS 205 pre-hash registry -/

/-- The approved pre-hash functions (VCVio's ACVP registry, twelve entries) are separated by
their OIDs: all are 11-byte DER encodings, pairwise different. -/
theorem oidsSeparate_registry :
    OidsSeparate (fun a : SLHDSA.Concrete.Prehash.Algorithm => a.descriptor) where
  length_eq d d' := by cases d <;> cases d' <;> rfl
  injective d d' h := by
    cases d <;> cases d' <;> first | rfl | (simp [SLHDSA.Concrete.Prehash.Algorithm.descriptor,
      SLHDSA.Concrete.Prehash.Algorithm.oidDer] at h)

end Mixed

end Reduction

#print axioms Reduction.Mixed.prehashCollision_of_encode_eq
#print axioms Reduction.Mixed.prehashCollision_of_collides
#print axioms Reduction.Mixed.mixed_suf_cma_final_split
#print axioms Reduction.Mixed.toInternalMixed_queryBound
#print axioms Reduction.Mixed.oidsSeparate_registry
