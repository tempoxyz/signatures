import ME2E.ChosenRand
import ME2E.ShakeRust
import Reduction.SufChosenRandFinal

/-!
# Caller-chosen `opt_rand`: the final bound on the Rust functions (SHA-2 and SHAKE)

`ME2E/ChosenRand.lean` attaches the chosen-`addrnd` games to the Rust functions of the six SHA-2
sets with the phase-1 bound (`bytesBoundC`, eight terms).  This file states the same with the
final twelve-term bound `boundFinalTight` of `Reduction/SufChosenRandFinal.lean`
(`bytesBoundFinalC`, `pureBytesBoundFinalC`), and adds the six SHAKE sets.

* SHA-2 (namespaces `ME2E.sha2_*`): `rust_security_chosenRand_final` (`slh_keygen_internal`,
  `slh_sign_internal(m, sk, addrnd)`, `slh_verify_internal`) and
  `rust_pure_security_chosenRand_final` (`slh_sign(m, ctx, sk, addrnd)`, `slh_verify`), under
  the `Room` message-length bounds of the set files.
* SHAKE (namespace `ShakeSecurity.Rust`, one theorem per interface for all six SHAKE rows `S`):
  `rust_security_chosenRand_final S`, `rust_pure_security_chosenRand_final S`.  The Rust facts
  are the Hoare triples `ShakeSecurity.Rust.keygen`, `signInternal`, `verifyInternal`,
  `signPure`, `verifyPure` of `ME2E/ShakeRust.lean` (internal functions at every message length,
  pure interface under the machine-length bound `Room`); the primitives are `ShakeSecurity.prims
  S` (executable SHAKE256, full 32-byte address), `Structural` by `ShakeSecurity.structural`.

The games are the chosen-`addrnd` games of `Reduction/SufChosenRandBytes.lean`; the reduction
adversaries are the eager phase-1 programs (`Reduction/SufChosenRandFinal.lean`, header).
-/

open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Security
open slhdsa (Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (byteKeygen byteSign byteVerify byteSignPure byteVerifyPure)
open Reduction.ChosenRand (BytesForgerC PureBytesForgerC bytesSufAdvC pureBytesSufAdvC
  bytesBoundFinalC pureBytesBoundFinalC)

namespace ME2E.sha2_128s

/-- **Rust `sha2_128s` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (node Sha2Set.s128s sk_seed)
              (node Sha2Set.s128s sk_prf) (node Sha2Set.s128s pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 152 →
        ∃ sig, slhdsa.sets.sha2_128s.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sk.val)
              (node Sha2Set.s128s addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 32#usize), Room m.length 152 →
        slhdsa.sets.sha2_128s.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s128s.vp Sha2Set.s128s.prims,
      bytesSufAdvC (codec Sha2Set.s128s) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s128s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s128s) B⟩

/-- **Rust `sha2_128s` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (node Sha2Set.s128s sk_seed)
              (node Sha2Set.s128s sk_prf) (node Sha2Set.s128s pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 409 →
        ∃ r, slhdsa.sets.sha2_128s.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s128s addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 32#usize), Room m.length 409 →
        slhdsa.sets.sha2_128s.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s128s.vp Sha2Set.s128s.prims,
      pureBytesSufAdvC (codec Sha2Set.s128s) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s128s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s128s) B⟩

end ME2E.sha2_128s

namespace ME2E.sha2_128f

/-- **Rust `sha2_128f` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s128f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (node Sha2Set.s128f sk_seed)
              (node Sha2Set.s128f sk_prf) (node Sha2Set.s128f pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 152 →
        ∃ sig, slhdsa.sets.sha2_128f.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (wire m.val) (wire sk.val)
              (node Sha2Set.s128f addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 32#usize), Room m.length 152 →
        slhdsa.sets.sha2_128f.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s128f.vp Sha2Set.s128f.prims,
      bytesSufAdvC (codec Sha2Set.s128f) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s128f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s128f) B⟩

/-- **Rust `sha2_128f` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s128f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (node Sha2Set.s128f sk_seed)
              (node Sha2Set.s128f sk_prf) (node Sha2Set.s128f pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 409 →
        ∃ r, slhdsa.sets.sha2_128f.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s128f addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 32#usize), Room m.length 409 →
        slhdsa.sets.sha2_128f.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s128f.vp Sha2Set.s128f.prims (codec Sha2Set.s128f) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s128f.vp Sha2Set.s128f.prims,
      pureBytesSufAdvC (codec Sha2Set.s128f) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s128f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s128f) B⟩

end ME2E.sha2_128f

namespace ME2E.sha2_192s

/-- **Rust `sha2_192s` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s192s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 24#usize,
        ∃ sk pk, slhdsa.sets.sha2_192s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (node Sha2Set.s192s sk_seed)
              (node Sha2Set.s192s sk_prf) (node Sha2Set.s192s pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 96#usize) (addrnd : Array U8 24#usize),
        Room m.length 304 →
        ∃ sig, slhdsa.sets.sha2_192s.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (wire m.val) (wire sk.val)
              (node Sha2Set.s192s addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 48#usize), Room m.length 304 →
        slhdsa.sets.sha2_192s.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s192s.vp Sha2Set.s192s.prims,
      bytesSufAdvC (codec Sha2Set.s192s) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s192s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s192s) B⟩

/-- **Rust `sha2_192s` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s192s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 24#usize,
        ∃ sk pk, slhdsa.sets.sha2_192s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (node Sha2Set.s192s sk_seed)
              (node Sha2Set.s192s sk_prf) (node Sha2Set.s192s pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 96#usize) (addrnd : Array U8 24#usize),
        Room m.length 561 →
        ∃ r, slhdsa.sets.sha2_192s.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s192s addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 48#usize), Room m.length 561 →
        slhdsa.sets.sha2_192s.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s192s.vp Sha2Set.s192s.prims (codec Sha2Set.s192s) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s192s.vp Sha2Set.s192s.prims,
      pureBytesSufAdvC (codec Sha2Set.s192s) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s192s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s192s) B⟩

end ME2E.sha2_192s

namespace ME2E.sha2_192f

/-- **Rust `sha2_192f` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s192f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 24#usize,
        ∃ sk pk, slhdsa.sets.sha2_192f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (node Sha2Set.s192f sk_seed)
              (node Sha2Set.s192f sk_prf) (node Sha2Set.s192f pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 96#usize) (addrnd : Array U8 24#usize),
        Room m.length 304 →
        ∃ sig, slhdsa.sets.sha2_192f.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (wire m.val) (wire sk.val)
              (node Sha2Set.s192f addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 48#usize), Room m.length 304 →
        slhdsa.sets.sha2_192f.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s192f.vp Sha2Set.s192f.prims,
      bytesSufAdvC (codec Sha2Set.s192f) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s192f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s192f) B⟩

/-- **Rust `sha2_192f` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s192f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 24#usize,
        ∃ sk pk, slhdsa.sets.sha2_192f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (node Sha2Set.s192f sk_seed)
              (node Sha2Set.s192f sk_prf) (node Sha2Set.s192f pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 96#usize) (addrnd : Array U8 24#usize),
        Room m.length 561 →
        ∃ r, slhdsa.sets.sha2_192f.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s192f addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 48#usize), Room m.length 561 →
        slhdsa.sets.sha2_192f.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s192f.vp Sha2Set.s192f.prims (codec Sha2Set.s192f) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s192f.vp Sha2Set.s192f.prims,
      pureBytesSufAdvC (codec Sha2Set.s192f) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s192f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s192f) B⟩

end ME2E.sha2_192f

namespace ME2E.sha2_256s

/-- **Rust `sha2_256s` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s256s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 32#usize,
        ∃ sk pk, slhdsa.sets.sha2_256s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (node Sha2Set.s256s sk_seed)
              (node Sha2Set.s256s sk_prf) (node Sha2Set.s256s pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 128#usize) (addrnd : Array U8 32#usize),
        Room m.length 304 →
        ∃ sig, slhdsa.sets.sha2_256s.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (wire m.val) (wire sk.val)
              (node Sha2Set.s256s addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 64#usize), Room m.length 304 →
        slhdsa.sets.sha2_256s.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s256s.vp Sha2Set.s256s.prims,
      bytesSufAdvC (codec Sha2Set.s256s) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s256s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s256s) B⟩

/-- **Rust `sha2_256s` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s256s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 32#usize,
        ∃ sk pk, slhdsa.sets.sha2_256s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (node Sha2Set.s256s sk_seed)
              (node Sha2Set.s256s sk_prf) (node Sha2Set.s256s pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 128#usize) (addrnd : Array U8 32#usize),
        Room m.length 561 →
        ∃ r, slhdsa.sets.sha2_256s.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s256s addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 64#usize), Room m.length 561 →
        slhdsa.sets.sha2_256s.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s256s.vp Sha2Set.s256s.prims (codec Sha2Set.s256s) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s256s.vp Sha2Set.s256s.prims,
      pureBytesSufAdvC (codec Sha2Set.s256s) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s256s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s256s) B⟩

end ME2E.sha2_256s

namespace ME2E.sha2_256f

/-- **Rust `sha2_256f` internal functions with caller-chosen `addrnd`, final bound**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundFinalC` (the twelve final terms). -/
theorem rust_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s256f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 32#usize,
        ∃ sk pk, slhdsa.sets.sha2_256f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (node Sha2Set.s256f sk_seed)
              (node Sha2Set.s256f sk_prf) (node Sha2Set.s256f pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 128#usize) (addrnd : Array U8 32#usize),
        Room m.length 304 →
        ∃ sig, slhdsa.sets.sha2_256f.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val =
            byteSign Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (wire m.val) (wire sk.val)
              (node Sha2Set.s256f addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 64#usize), Room m.length 304 →
        slhdsa.sets.sha2_256f.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (wire m.val) (wire sig.val)
            (wire pk.val)))) ∧
    ∀ B : BytesForgerC Sha2Set.s256f.vp Sha2Set.s256f.prims,
      bytesSufAdvC (codec Sha2Set.s256f) pkSeedDist B ≤ bytesBoundFinalC (codec Sha2Set.s256f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s256f) B⟩

/-- **Rust `sha2_256f` public API with caller-chosen `addrnd`, final bound**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (pkSeedDist : ProbComp Sha2Set.s256f.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 32#usize,
        ∃ sk pk, slhdsa.sets.sha2_256f.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (node Sha2Set.s256f sk_seed)
              (node Sha2Set.s256f sk_prf) (node Sha2Set.s256f pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 128#usize) (addrnd : Array U8 32#usize),
        Room m.length 561 →
        ∃ r, slhdsa.sets.sha2_256f.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (wire m.val) (wire ctx.val)
              (wire sk.val) (node Sha2Set.s256f addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 64#usize), Room m.length 561 →
        slhdsa.sets.sha2_256f.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s256f.vp Sha2Set.s256f.prims (codec Sha2Set.s256f) (wire m.val) (wire sig.val)
            (wire ctx.val) (wire pk.val)))) ∧
    ∀ B : PureBytesForgerC Sha2Set.s256f.vp Sha2Set.s256f.prims,
      pureBytesSufAdvC (codec Sha2Set.s256f) pkSeedDist B ≤ pureBytesBoundFinalC (codec Sha2Set.s256f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final
      (MReduction.structural Sha2Set.s256f) B⟩

end ME2E.sha2_256f

namespace ShakeSecurity.Rust

open MLink slhdsa ME2E

/-- **Rust SHAKE internal functions with caller-chosen `addrnd`, final bound.**  For each of the
six SHAKE rows `S`: the extracted `slh_keygen_internal`, `slh_sign_internal(m, sk, addrnd)` and
`slh_verify_internal` compute the byte cores `byteKeygen`, `byteSign`, `byteVerify` of the game
`bytesExpC` (keys of the specified lengths, every message length), and every forger that picks
`addrnd` on each signing query has SUF-CMA advantage at most `bytesBoundFinalC`. -/
theorem rust_security_chosenRand_final (S : Sha2Set) (pkSeedDist : ProbComp (prims S).PkSeed) :
    ((∀ (skSeed skPrf pkSeed : Array U8 (width S)) (sk pk : Slice U8),
        sk.length = 4 * (width S).val → pk.length = 2 * (width S).val →
        shake.slh.slh_keygen_internal (rustParams S) skSeed skPrf pkSeed sk pk ⦃ r =>
          (wire r.2.val, wire r.1.val) = byteKeygen S.vp (prims S) (wireCodec S.vp.params)
            (node S skSeed) (node S skPrf) (node S pkSeed) ⦄) ∧
      (∀ (m sk : Slice U8) (rand : Array U8 (width S)), sk.length = 4 * (width S).val →
        shake.slh.slh_sign_internal (rustParams S) m sk rand ⦃ r =>
          wire r.val = byteSign S.vp (prims S) (wireCodec S.vp.params)
            (wire m.val) (wire sk.val) (node S rand) ⦄) ∧
      (∀ (m sig pk : Slice U8), pk.length = 2 * (width S).val →
        shake.slh.slh_verify_internal (width S) (rustParams S) m sig pk ⦃ b =>
          b = byteVerify S.vp (prims S) (wireCodec S.vp.params)
            (wire m.val) (wire sig.val) (wire pk.val) ⦄)) ∧
    ∀ B : BytesForgerC S.vp (prims S),
      bytesSufAdvC (wireCodec S.vp.params) pkSeedDist B ≤
        bytesBoundFinalC (wireCodec S.vp.params) pkSeedDist B :=
  ⟨⟨keygen S, signInternal S, verifyInternal S⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand_final (structural S) B⟩

/-- **Rust SHAKE pure interface with caller-chosen `addrnd`, final bound.**  For each of the six
SHAKE rows `S`: the extracted `slh_keygen_internal`, `slh_sign(m, ctx, sk, addrnd)` and
`slh_verify` compute the byte cores of the game `pureBytesExpC` (under the machine-length bound
for the context-prefixed message), and every forger that picks `((M, ctx), addrnd)` on each
signing query has SUF-CMA advantage at most `pureBytesBoundFinalC`. -/
theorem rust_pure_security_chosenRand_final (S : Sha2Set)
    (pkSeedDist : ProbComp (prims S).PkSeed) :
    ((∀ (skSeed skPrf pkSeed : Array U8 (width S)) (sk pk : Slice U8),
        sk.length = 4 * (width S).val → pk.length = 2 * (width S).val →
        shake.slh.slh_keygen_internal (rustParams S) skSeed skPrf pkSeed sk pk ⦃ r =>
          (wire r.2.val, wire r.1.val) = byteKeygen S.vp (prims S) (wireCodec S.vp.params)
            (node S skSeed) (node S skPrf) (node S pkSeed) ⦄) ∧
      (∀ (m ctx sk : Slice U8) (rand : Array U8 (width S)), sk.length = 4 * (width S).val →
        Room m.length (msgSlack (width S).val + 257) →
        shake.slh.slh_sign (rustParams S) m ctx sk rand ⦃ r =>
          r.map (fun v => wire v.val) = byteSignPure S.vp (prims S) (wireCodec S.vp.params)
            (wire m.val) (wire ctx.val) (wire sk.val) (node S rand) ⦄) ∧
      (∀ (m sig ctx pk : Slice U8), pk.length = 2 * (width S).val →
        Room m.length (msgSlack (width S).val + 257) →
        shake.slh.slh_verify (width S) (rustParams S) m sig ctx pk ⦃ b =>
          b = byteVerifyPure S.vp (prims S) (wireCodec S.vp.params)
            (wire m.val) (wire sig.val) (wire ctx.val) (wire pk.val) ⦄)) ∧
    ∀ B : PureBytesForgerC S.vp (prims S),
      pureBytesSufAdvC (wireCodec S.vp.params) pkSeedDist B ≤
        pureBytesBoundFinalC (wireCodec S.vp.params) pkSeedDist B :=
  ⟨⟨keygen S, signPure S, verifyPure S⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand_final (structural S) B⟩

end ShakeSecurity.Rust
