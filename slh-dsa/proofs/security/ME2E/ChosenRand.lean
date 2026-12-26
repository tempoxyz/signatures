import ME2E.Sha2_128s
import ME2E.Sha2_128f
import ME2E.Sha2_192s
import ME2E.Sha2_192f
import ME2E.Sha2_256s
import ME2E.Sha2_256f
import Reduction.SufChosenRandBytes

/-!
# Caller-chosen `opt_rand`: the Rust functions

For each SHA-2 parameter set, the byte-level chosen-`addrnd` games of
`Reduction.SufChosenRandBytes` are games on the Rust functions:

* `rust_security_chosenRand`: the oracle of `bytesExpC` is `byteSign`, which is the Rust
  `slh_sign_internal(m, sk, addrnd)` with the forger's `addrnd`; its verifier `byteVerify` is
  `slh_verify_internal`; keys are `byteKeygen`, which is `slh_keygen_internal`.  The SUF-CMA
  advantage of every forger is at most `bytesBoundC` (eight terms, `PRF` on the secret-key
  address domain).
* `rust_pure_security_chosenRand`: the same for `slh_sign(m, ctx, sk, addrnd)` /
  `slh_verify` (the compat `try_sign_with_context(msg, ctx, opt_rand)`), with
  `pureBytesBoundC`.

The Rust facts are the pointwise refinements `rust_keygen_bytes`, `rust_sign_internal_bytes`,
`rust_verify_internal_bytes`, `rust_sign_bytes`, `rust_verify_bytes` of each set file (under
the `Room` message-length bounds); the bounds are `Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand`
and `slhdsa_pure_bytes_suf_cma_chosenRand` at `MReduction.structural`.  The games are the
phase-1 games (eager secret table, no running-time statement).  SHAKE sets are not covered here.
-/

open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Security
open slhdsa (Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (byteKeygen byteSign byteVerify byteSignPure byteVerifyPure)
open Reduction.ChosenRand (BytesForgerC PureBytesForgerC bytesSufAdvC pureBytesSufAdvC
  bytesBoundC pureBytesBoundC)

namespace ME2E.sha2_128s

/-- **Rust `sha2_128s` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s128s) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s128s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s128s) B⟩

/-- **Rust `sha2_128s` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s128s) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s128s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s128s) B⟩

end ME2E.sha2_128s

namespace ME2E.sha2_128f

/-- **Rust `sha2_128f` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s128f.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s128f) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s128f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s128f) B⟩

/-- **Rust `sha2_128f` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s128f.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s128f) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s128f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s128f) B⟩

end ME2E.sha2_128f

namespace ME2E.sha2_192s

/-- **Rust `sha2_192s` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s192s.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s192s) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s192s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s192s) B⟩

/-- **Rust `sha2_192s` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s192s.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s192s) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s192s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s192s) B⟩

end ME2E.sha2_192s

namespace ME2E.sha2_192f

/-- **Rust `sha2_192f` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s192f.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s192f) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s192f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s192f) B⟩

/-- **Rust `sha2_192f` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s192f.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s192f) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s192f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s192f) B⟩

end ME2E.sha2_192f

namespace ME2E.sha2_256s

/-- **Rust `sha2_256s` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s256s.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s256s) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s256s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s256s) B⟩

/-- **Rust `sha2_256s` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s256s.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s256s) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s256s) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s256s) B⟩

end ME2E.sha2_256s

namespace ME2E.sha2_256f

/-- **Rust `sha2_256f` internal functions with caller-chosen `addrnd`**: the Rust
`slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal` are the cores of the game
`bytesExpC`, and every forger that picks `addrnd` on each signing query has SUF-CMA advantage at
most `bytesBoundC`. -/
theorem rust_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s256f.prims.PkSeed) :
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
      bytesSufAdvC (codec Sha2Set.s256f) pkSeedDist B ≤ bytesBoundC (codec Sha2Set.s256f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_internal_bytes, rust_verify_internal_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s256f) B⟩

/-- **Rust `sha2_256f` public API with caller-chosen `addrnd`**: the Rust `slh_keygen_internal`,
`slh_sign`, `slh_verify` are the cores of the game `pureBytesExpC`, and every forger that picks
`((M, ctx), addrnd)` on each signing query has SUF-CMA advantage at most `pureBytesBoundC`. -/
theorem rust_pure_security_chosenRand (pkSeedDist : ProbComp Sha2Set.s256f.prims.PkSeed) :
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
      pureBytesSufAdvC (codec Sha2Set.s256f) pkSeedDist B ≤ pureBytesBoundC (codec Sha2Set.s256f) pkSeedDist B :=
  ⟨⟨rust_keygen_bytes, rust_sign_bytes, rust_verify_bytes⟩,
    fun B => Reduction.ChosenRand.slhdsa_pure_bytes_suf_cma_chosenRand
      (MReduction.structural Sha2Set.s256f) B⟩

end ME2E.sha2_256f
