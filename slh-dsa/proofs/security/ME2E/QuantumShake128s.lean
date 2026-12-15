import ME2E.ShakeFips205
import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeability

/-! # The Rust SHAKE-128s functions and the quantum bound of VCVio #1400

VCVio pull request #1400 proves `slhDsa_qrom_sufCma_27`: in the quantum random-oracle model
(coherent access to one random oracle with 30-byte answers, classical signing requests, each with
its own context), every adversary against deterministic pure-mode SLH-DSA-SHAKE-128s that makes
at most `2^48` direct hash calls and `2^64` signing requests wins the strong-unforgeability game
with probability below `2^-27`. The game is `QuantumGame.experiment FIPS205.scheme`.

`ME2E.ShakeFips205` shows that with its oracle answered by SHAKE256, `FIPS205.scheme`'s key
generation, signing and verification are the extracted Rust functions (`keygen_realize`,
`rust_keygen`, `rust_sign`, `rust_verify`). `rust_shake128s_qrom_sufCma_27` states the quantum
bound and those identities together, as `rust_shake128s_sufCma_127` does for the classical bound.
As there, the bound is about the scheme with an ideal oracle and the identities are about the
scheme with SHAKE256; the step from one to the other is the random-oracle heuristic. -/

namespace ShakeSecurity.Fips205
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec Reduction
open SLHDSA.SHAKE128s Quantum
open scoped ENNReal

section Rust
open Aeneas Aeneas.Std Result MLink slhdsa ME2E ShakeSecurity.Rust

/-- **SLH-DSA-SHAKE-128s in Rust: below `2^-27` in the quantum random-oracle model.** VCVio's
`FIPS205.scheme` has every quantum strong-unforgeability adversary within `2^48` direct hash calls
and `2^64` signing requests at advantage below `2^-27` (VCVio #1400); with its oracle answered by
SHAKE256 its key generation draws the three seeds uniformly and runs `keygenInternal`, which is
what the extracted key generation returns on those seeds; and the extracted pure signing (with
`opt_rand = PK.seed`) and verification return what the scheme's signer and verifier return. -/
theorem rust_shake128s_qrom_sufCma_27 :
    (∀ {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (PublicKeyCore FIPS205.core)) {q s : ℕ},
      (∀ pk, (a.main pk).Within q s) → q ≤ 2 ^ 48 → s ≤ 2 ^ 64 →
      QuantumGame.advantage a < (1 : ℝ≥0∞) / 2 ^ 27) ∧
    realize FIPS205.scheme.keygen = (do
      let pkSeed ← $ᵗ FIPS205.core.PkSeed
      let skSeed ← $ᵗ (shakePrimitives FIPS205.params.params).SkSeed
      let skPrf ← $ᵗ (shakePrimitives FIPS205.params.params).SkPrf
      let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _) skSeed skPrf pkSeed
      pure (keys.2, keys.1)) ∧
    (∀ (skSeed skPrf pkSeed : Array U8 (width .s128s)) (sk pk : Slice U8),
      sk.length = 4 * (width .s128s).val → pk.length = 2 * (width .s128s).val →
      shake.slh.slh_keygen_internal (rustParams .s128s) skSeed skPrf pkSeed sk pk ⦃ r =>
        let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _)
          (node .s128s skSeed) (node .s128s skPrf) (node .s128s pkSeed)
        (wire r.2.val, wire r.1.val) =
          (encodePublicKey (shakeWireCodec _) keys.1, encodeSecretKey (shakeWireCodec _) keys.2) ⦄) ∧
    (∀ (m ctx sk : Slice U8) (rand : Array U8 (width .s128s)) (k : SecretKeyCore FIPS205.core),
      wire sk.val = encodeSecretKey (shakeWireCodec _) k → node .s128s rand = k.pkSeed →
      sk.length = 4 * (width .s128s).val → Room m.length (msgSlack (width .s128s).val + 257) →
      shake.slh.slh_sign (rustParams .s128s) m ctx sk rand ⦃ r =>
        realize (FIPS205.scheme.sign k { message := wire m.val, context := wire ctx.val }) =
          pure (r.map fun v => wire v.val) ⦄) ∧
    (∀ (m sig ctx pk : Slice U8) (k : PublicKeyCore FIPS205.core),
      wire pk.val = encodePublicKey (shakeWireCodec _) k → pk.length = 2 * (width .s128s).val →
      Room m.length (msgSlack (width .s128s).val + 257) →
      shake.slh.slh_verify (width .s128s) (rustParams .s128s) m sig ctx pk ⦃ b =>
        realize (FIPS205.scheme.verify k { message := wire m.val, context := wire ctx.val }
          (wire sig.val)) = pure b ⦄) :=
  ⟨fun a => slhDsa_qrom_sufCma_27 a, keygen_realize, rust_keygen, rust_sign, rust_verify⟩

end Rust

end ShakeSecurity.Fips205
