import Reduction.Bytes
import Reduction.MessageBinding

/-!
# BUFF message binding at the byte level

`messageBinding_extract` is stated for the typed verifier `GeneralScheme.verifyInternal`. This file
states it for the byte-level verifiers `byteVerify` (FIPS 205 Alg. 20 on bytes) and
`byteVerifyPure` (Alg. 24 on bytes), which the Rust functions `slh_verify_internal` and
`slh_verify` are proved equal to (`ME2E/Sha2_*.lean`, `ME2E/ShakeRust.lean`). `ME2E/Buff.lean`
instantiates these lemmas at every parameter set.

If one signature `sig` verifies under one public key `pk` for two inputs, then `sig` and `pk`
decode to typed values `s`, `k`, and the three-way disjunction of `messageBinding_extract` holds
for `s`, `k` and the two messages verification hashes. For `byteVerifyPure` these are the
encodings `0x00 ‖ |ctx| ‖ ctx ‖ m`, and distinct `(m, ctx)` pairs have distinct encodings, so an
`H_msg` collision in the first disjunct is between distinct `H_msg` inputs.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security

namespace Reduction

variable {vp : ValidatedParams} {prims : Primitives vp.params} [DecidableEq prims.Y]
variable {codec : CoreWireCodec vp.params prims.core}

/-- The conclusion of `messageBinding_extract` for one decoded key and signature. -/
def MbOutcome (k : PublicKeyCore prims.core) (s : GeneralScheme.SignatureCore vp prims.core)
    (M M' : List Byte) : Prop :=
  mb_hmsgColl (digestParts k s.randomness M) (digestParts k s.randomness M') ∨
    mb_Coll k.pkSeed (verifyCalls k M s) (verifyCalls k M' s) ∨
    ∃ j : Fin vp.params.d, mb_chainCycle k.pkSeed
      (layerWotsAdrs (digestParts k s.randomness M) j) (s.hypertree[j.val]).wots

theorem byteVerify_ok {m sig pk : List Byte}
    (hv : byteVerify vp prims codec m sig pk = true) :
    ∃ s k, decodeSignature vp codec sig = .ok s ∧ decodePublicKey codec pk = .ok k ∧
      GeneralScheme.verifyInternal vp prims m s k = true := by
  unfold byteVerify at hv
  split at hv
  · exact ⟨_, _, ‹_›, ‹_›, hv⟩
  · exact absurd hv (by simp)

theorem byteVerifyPure_ok {m sig ctx pk : List Byte}
    (hv : byteVerifyPure vp prims codec m sig ctx pk = true) :
    ∃ s k M, decodeSignature vp codec sig = .ok s ∧ decodePublicKey codec pk = .ok k ∧
      External.encodePureMessage ctx m = .ok M ∧
      GeneralScheme.verifyInternal vp prims M s k = true := by
  unfold byteVerifyPure at hv
  split at hv
  · rename_i s k _ _
    unfold External.verifyPure at hv
    split at hv
    · exact absurd hv (by simp)
    · exact ⟨s, k, _, ‹_›, ‹_›, ‹_›, hv⟩
  · exact absurd hv (by simp)

/-- **Message binding for `byteVerify`** (internal interface, adversarial key): if `sig` verifies
under `pk` for `m` and for `m'`, then `sig` and `pk` decode, and `H_msg` collides on the bits
verification reads, or `Thash` collides between the two verifications, or a WOTS+ chain of `sig`
has a cycle. -/
theorem byteVerify_messageBinding (hS : Structural vp prims) {m m' sig pk : List Byte}
    (hv : byteVerify vp prims codec m sig pk = true)
    (hv' : byteVerify vp prims codec m' sig pk = true) :
    ∃ s k, decodeSignature vp codec sig = .ok s ∧ decodePublicKey codec pk = .ok k ∧
      MbOutcome k s m m' := by
  obtain ⟨s, k, hs, hk, h1⟩ := byteVerify_ok hv
  obtain ⟨s', k', hs', hk', h2⟩ := byteVerify_ok hv'
  rw [hs] at hs'; rw [hk] at hk'
  cases hs'; cases hk'
  exact ⟨s, k, hs, hk, messageBinding_extract hS k m m' s h1 h2⟩

/-- **Message binding for `byteVerifyPure`** (pure interface with contexts, adversarial key): if
`sig` verifies under `pk` for `(m, ctx)` and for `(m', ctx')`, then `sig` and `pk` decode, both
contexts encode to `M`, `M'`, distinct pairs give distinct `M ≠ M'`, and the outcome of
`messageBinding_extract` holds at `M`, `M'`. -/
theorem byteVerifyPure_messageBinding (hS : Structural vp prims) {m m' sig ctx ctx' pk : List Byte}
    (hv : byteVerifyPure vp prims codec m sig ctx pk = true)
    (hv' : byteVerifyPure vp prims codec m' sig ctx' pk = true) :
    ∃ s k M M', decodeSignature vp codec sig = .ok s ∧ decodePublicKey codec pk = .ok k ∧
      External.encodePureMessage ctx m = .ok M ∧ External.encodePureMessage ctx' m' = .ok M' ∧
      ((m, ctx) ≠ (m', ctx') → M ≠ M') ∧ MbOutcome k s M M' := by
  obtain ⟨s, k, M, hs, hk, hM, h1⟩ := byteVerifyPure_ok hv
  obtain ⟨s', k', M', hs', hk', hM', h2⟩ := byteVerifyPure_ok hv'
  rw [hs] at hs'; rw [hk] at hk'
  cases hs'; cases hk'
  refine ⟨s, k, M, M', hs, hk, hM, hM', ?_, messageBinding_extract hS k M M' s h1 h2⟩
  rintro hne rfl
  obtain ⟨hc, hm⟩ := encodePureMessage_injective _ _ _ _ _ hM hM'
  exact hne (by rw [hc, hm])

end Reduction

#print axioms Reduction.byteVerify_messageBinding
#print axioms Reduction.byteVerifyPure_messageBinding
