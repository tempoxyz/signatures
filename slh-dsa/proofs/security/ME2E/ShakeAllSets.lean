import ME2E.ShakeFips205
import HashSig.SLHDSA.Security.ByteBound

/-! # The Rust SHAKE functions inherit VCVio's byte bounds at all six parameter sets

VCVio bounds the strong and existential forging advantage against `shakeRomScheme` (SLH-DSA
over one SHAKE256 random oracle on byte strings) at every FIPS 205 parameter set, for any
signing randomness (`shakeStrongAdvantage_le_securityBound_validatedParams`) and with hedged
signing (`…_hedged_validatedParams`). With the oracle answered by SHAKE256 the scheme is FIPS 205's
SHAKE internal key generation, signing and verification (`keygen_realize`, `sign_realize`,
`verify_realize`), and the extracted Rust functions compute those at every set (`rust_keygen`,
`rust_signInternal`, `rust_verifyInternal`). No proof is replayed: the Rust refinement's
SHAKE primitive bundle is VCVio's (`ShakeSecurity.primitives_eq`). -/

namespace ShakeSecurity.AllSets
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec Reduction
open Aeneas Aeneas.Std Result MLink slhdsa ME2E ShakeSecurity.Rust ShakeSecurity.Fips205

variable (S : Sha2Set)

theorem byteSign_transport (vp : ValidatedParams) (m sk : List SLHDSA.Byte) (r : Bytes vp.params.n) :
    byteSign vp (ShakeSecurity.primitives vp.params) (ShakeSecurity.wireCodec vp.params) m sk r =
      byteSign vp (shakePrimitives vp.params) (shakeWireCodec vp.params) m sk r := by
  show byteSign vp (ShakeSecurity.ours _).prims (ShakeSecurity.ours _).codec m sk r =
    byteSign vp (ShakeSecurity.theirs _).prims (ShakeSecurity.theirs _).codec m sk r
  rw [ShakeSecurity.ours_eq]

theorem byteVerify_transport (vp : ValidatedParams) (m sig pk : List SLHDSA.Byte) :
    byteVerify vp (ShakeSecurity.primitives vp.params) (ShakeSecurity.wireCodec vp.params) m sig pk =
      byteVerify vp (shakePrimitives vp.params) (shakeWireCodec vp.params) m sig pk := by
  show byteVerify vp (ShakeSecurity.ours _).prims (ShakeSecurity.ours _).codec m sig pk =
    byteVerify vp (ShakeSecurity.theirs _).prims (ShakeSecurity.theirs _).codec m sig pk
  rw [ShakeSecurity.ours_eq]

/-- `shakeRomScheme`'s random oracle answered by SHAKE256; uniform sampling passes through. -/
noncomputable def realize {α : Type} (oa : OracleComp (unifSpec + shakeSpec S.vp) α) : ProbComp α :=
  simulateQ (unifFwdAnswerImpl (shakeAnswer S.vp)) oa

variable (optRand : PublicKeyCore (shakeCore S.vp) → ProbComp (shakeCore S.vp).Y)
  (pkSeedDist : ProbComp (shakeCore S.vp).PkSeed)

theorem keygen_realize : realize S (shakeRomScheme S.vp optRand pkSeedDist).keygen = (do
    let pkSeed ← pkSeedDist
    let skSeed ← $ᵗ (shakePrimitives S.vp.params).SkSeed
    let skPrf ← $ᵗ (shakePrimitives S.vp.params).SkPrf
    pure (GeneralScheme.keygenInternal S.vp (shakePrimitives _) skSeed skPrf pkSeed)) :=
  congrArg (fun A => A.keygen) (shakeRomScheme_map_shakeAnswer_validatedParams S.fips optRand pkSeedDist)

theorem sign_realize (pk : PublicKeyCore (shakeCore S.vp)) (sk : SecretKeyCore (shakeCore S.vp))
    (m : List SLHDSA.Byte) :
    realize S ((shakeRomScheme S.vp optRand pkSeedDist).sign pk sk m) =
      (fun r => GeneralScheme.signInternal S.vp (shakePrimitives _) m sk r) <$> optRand pk := by
  have h := congrArg (fun A => A.sign pk sk m)
    (shakeRomScheme_map_shakeAnswer_validatedParams S.fips optRand pkSeedDist)
  simp only [SignatureAlg.map] at h
  rw [realize, h]
  simp [internalAlg]

theorem verify_realize (pk : PublicKeyCore (shakeCore S.vp)) (m : List SLHDSA.Byte)
    (sig : GeneralScheme.SignatureCore S.vp (shakeCore S.vp)) :
    realize S ((shakeRomScheme S.vp optRand pkSeedDist).verify pk m sig) =
      pure (GeneralScheme.verifyInternal S.vp (shakePrimitives _) m sig pk) :=
  congrArg (fun A => A.verify pk m sig)
    (shakeRomScheme_map_shakeAnswer_validatedParams S.fips optRand pkSeedDist)

/-- **Rust key generation is FIPS 205's SHAKE key generation on the same seeds.** -/
theorem rust_keygen (skSeed skPrf pkSeed : Array U8 (width S)) (sk pk : Slice U8)
    (hs : sk.length = 4 * (width S).val) (hp : pk.length = 2 * (width S).val) :
    shake.slh.slh_keygen_internal (rustParams S) skSeed skPrf pkSeed sk pk ⦃ r =>
      let keys := GeneralScheme.keygenInternal S.vp (shakePrimitives _)
        (node S skSeed) (node S skPrf) (node S pkSeed)
      (wire r.2.val, wire r.1.val) =
        (encodePublicKey (shakeWireCodec _) keys.1, encodeSecretKey (shakeWireCodec _) keys.2) ⦄ := by
  apply WP.spec_mono (keygen S skSeed skPrf pkSeed sk pk hs hp)
  intro r h
  rw [h, byteKeygen_transport]
  rfl

/-- **Rust internal signing is FIPS 205's SHAKE internal signing with the same randomness**, on a
secret key that encodes `k`, for every `opt_rand`: deterministic and hedged signing alike. -/
theorem rust_signInternal (m sk : Slice U8) (rand : Array U8 (width S))
    (k : SecretKeyCore (shakeCore S.vp)) (hk : wire sk.val = encodeSecretKey (shakeWireCodec _) k)
    (hs : sk.length = 4 * (width S).val) :
    shake.slh.slh_sign_internal (rustParams S) m sk rand ⦃ r =>
      wire r.val = encodeSignature S.vp (shakeWireCodec _)
        (GeneralScheme.signInternal S.vp (shakePrimitives _) (wire m.val) k (node S rand)) ⦄ := by
  apply WP.spec_mono (signInternal S m sk rand hs)
  intro r h
  rw [h, byteSign_transport, hk]
  simp only [byteSign, decodeSecretKey_encode]

/-- **Rust internal verification is FIPS 205's SHAKE internal verification**, on every
signature and public-key byte string: strings that do not decode are rejected. -/
theorem rust_verifyInternal (m sig pk : Slice U8) (hp : pk.length = 2 * (width S).val) :
    shake.slh.slh_verify_internal (width S) (rustParams S) m sig pk ⦃ b =>
      b = match decodeSignature S.vp (shakeWireCodec _) (wire sig.val),
          decodePublicKey (shakeWireCodec _) (wire pk.val) with
        | .ok s, .ok k => GeneralScheme.verifyInternal S.vp (shakePrimitives _) (wire m.val) s k
        | _, _ => false ⦄ := by
  apply WP.spec_mono (verifyInternal S m sig pk hp)
  intro b h
  rw [h, byteVerify_transport]
  simp only [byteVerify]
  cases SLHDSA.decodeSignature S.vp (shakeWireCodec S.vp.params) (wire sig.val) <;>
    cases decodePublicKey (shakeWireCodec S.vp.params) (wire pk.val) <;> rfl

/-- **SLH-DSA-SHAKE in Rust at every approved parameter set: VCVio's byte bounds.** For each of
128s, 128f, 192s, 192f, 256s, 256f: every strong-unforgeability adversary of `shakeRomScheme` making
at most `qh` oracle and `qs` signing queries has advantage at most VCVio's byte bound, for any
signing randomness `optRand` and, with the hedged bound, for uniform `opt_rand`; with the oracle
answered by SHAKE256 the scheme's key generation, signing and verification are FIPS 205's SHAKE
internal algorithms; and the extracted Rust key generation, internal signing (with the randomness
it is given) and internal verification compute those. -/
theorem rust_shake_sufCma :
    (∀ {optRand : PublicKeyCore (shakeCore S.vp) → ProbComp (shakeCore S.vp).Y}
      (adv : SignatureAlg.StrongUnforgeableAdversary
        (shakeRomScheme S.vp optRand ($ᵗ (shakeCore S.vp).PkSeed))) {qh qs : ℕ},
      adv.RomQueryBound qh qs →
      shakeStrongAdvantage S.vp adv ≤ byteBound S.vp qh qs +
        honestAdrsCount S.vp / 2 ^ 256 * weakSeedFactor S.vp (everySeedBound S.vp qh qs)) ∧
    (∀ (adv : SignatureAlg.StrongUnforgeableAdversary
        (shakeRomScheme S.vp (fun _ ↦ $ᵗ (shakeCore S.vp).Y) ($ᵗ (shakeCore S.vp).PkSeed))) {qh qs : ℕ},
      adv.RomQueryBound qh qs →
      shakeStrongAdvantage S.vp adv ≤ byteBoundHedged S.vp qh qs +
        honestAdrsCount S.vp / 2 ^ 256 * weakSeedFactor S.vp (everySeedBoundHedged S.vp qh qs)) ∧
    (∀ (optRand : PublicKeyCore (shakeCore S.vp) → ProbComp (shakeCore S.vp).Y)
      (pkSeedDist : ProbComp (shakeCore S.vp).PkSeed),
      realize S (shakeRomScheme S.vp optRand pkSeedDist).keygen = (do
        let pkSeed ← pkSeedDist
        let skSeed ← $ᵗ (shakePrimitives S.vp.params).SkSeed
        let skPrf ← $ᵗ (shakePrimitives S.vp.params).SkPrf
        pure (GeneralScheme.keygenInternal S.vp (shakePrimitives _) skSeed skPrf pkSeed)) ∧
      (∀ pk sk m, realize S ((shakeRomScheme S.vp optRand pkSeedDist).sign pk sk m) =
        (fun r => GeneralScheme.signInternal S.vp (shakePrimitives _) m sk r) <$> optRand pk) ∧
      (∀ pk m sig, realize S ((shakeRomScheme S.vp optRand pkSeedDist).verify pk m sig) =
        pure (GeneralScheme.verifyInternal S.vp (shakePrimitives _) m sig pk))) ∧
    (∀ (skSeed skPrf pkSeed : Array U8 (width S)) (sk pk : Slice U8),
      sk.length = 4 * (width S).val → pk.length = 2 * (width S).val →
      shake.slh.slh_keygen_internal (rustParams S) skSeed skPrf pkSeed sk pk ⦃ r =>
        let keys := GeneralScheme.keygenInternal S.vp (shakePrimitives _)
          (node S skSeed) (node S skPrf) (node S pkSeed)
        (wire r.2.val, wire r.1.val) =
          (encodePublicKey (shakeWireCodec _) keys.1, encodeSecretKey (shakeWireCodec _) keys.2) ⦄) ∧
    (∀ (m sk : Slice U8) (rand : Array U8 (width S)) (k : SecretKeyCore (shakeCore S.vp)),
      wire sk.val = encodeSecretKey (shakeWireCodec _) k → sk.length = 4 * (width S).val →
      shake.slh.slh_sign_internal (rustParams S) m sk rand ⦃ r =>
        wire r.val = encodeSignature S.vp (shakeWireCodec _)
          (GeneralScheme.signInternal S.vp (shakePrimitives _) (wire m.val) k (node S rand)) ⦄) ∧
    (∀ (m sig pk : Slice U8), pk.length = 2 * (width S).val →
      shake.slh.slh_verify_internal (width S) (rustParams S) m sig pk ⦃ b =>
        b = match decodeSignature S.vp (shakeWireCodec _) (wire sig.val),
            decodePublicKey (shakeWireCodec _) (wire pk.val) with
          | .ok s, .ok k => GeneralScheme.verifyInternal S.vp (shakePrimitives _) (wire m.val) s k
          | _, _ => false ⦄) :=
  ⟨fun adv _ _ h => shakeStrongAdvantage_le_securityBound_validatedParams S.fips adv h,
    fun adv _ _ h => shakeStrongAdvantage_le_securityBound_hedged_validatedParams S.fips adv h,
    fun optRand pkSeedDist => ⟨keygen_realize S optRand pkSeedDist, sign_realize S optRand pkSeedDist,
      verify_realize S optRand pkSeedDist⟩,
    rust_keygen S, rust_signInternal S, rust_verifyInternal S⟩

end ShakeSecurity.AllSets
