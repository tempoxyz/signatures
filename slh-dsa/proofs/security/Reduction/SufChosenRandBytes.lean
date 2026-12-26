import Reduction.SufChosenRandExternal
import Reduction.Bytes
import Reduction.SufPrfV2

/-!
# Caller-chosen `opt_rand` on byte strings

`Reduction.SufChosenRand` and `Reduction.SufChosenRandExternal` prove SUF-CMA with
caller-chosen `opt_rand` for games on *typed* keys and signatures.  This file moves both games to
byte strings, with the byte-level cores of `Reduction.Bytes` (FIPS 205 Alg. 18–20, 22, 24):

* **internal** (`bytesExpC`): the forger receives `PK.seed ‖ PK.root`, asks for
  `byteSign M sk addrnd` on pairs `(M, addrnd)`, and wins with `(M*, raw*)` if
  `byteVerify M* raw* pk` holds and that exact pair was never returned;
* **external pure** (`pureBytesExpC`): queries `((M, ctx), addrnd)` are answered with
  `byteSignPure M ctx sk addrnd : Option (List Byte)` (the Rust `slh_sign` /
  `try_sign_with_context`), and the forger wins with `((M*, ctx*), some raw*)` if
  `byteVerifyPure M* raw* ctx* pk` holds and that exact pair was never returned.

**Transfer.**  The game's `Coded.View` transfer is stated for `SignatureAlg` games; these games
are custom, so the transfer is redone here (`bytes_chosen_advantage_le`,
`pure_bytes_chosen_advantage_le`).  The typed forger encodes the public key, encodes every
answer, and parses the forged signature (fallback: a value that never verifies).  Freshness
transfers since the parser accepts only canonical encodings (`decodeSignature_eq_ok_iff`).

**PRF domain.** The `PRF` term of `bound` is in the game `skPrf`, which is false at SHA2-128s
(`skPrf_broken_128s`).  `bPrfCC B` moves `bPrfC B` to the game `skPrfC` on the secret-key
address domain with the same advantage (`prfAdvantageC_bPrfCC`); `boundC` is `bound` with that
term; `slhdsa_suf_cma_chosenRandC` is the typed theorem with `boundC`.

**Results.** `slhdsa_bytes_suf_cma_chosenRand`, `slhdsa_pure_bytes_suf_cma_chosenRand`: `boundC`
at the composite adversaries; `…_128s` at SLH-DSA-SHA2-128s with `codec128s`.

**Resources.** `toInternalC_queryBound`, `bytesToTypedC_queryBound`,
`pureBytesToTypedC_queryBound`: every reduction makes at most as many signing queries as its
forger (one per query; `toInternalC` none for an over-long context).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {codec : CoreWireCodec vp.params prims.core}
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## Resources of `toInternalC` -/

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] in
/-- `toInternalC B` makes at most as many signing queries as `B`. -/
theorem toInternalC_queryBound (B : EForgerC vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    ∀ pk, IsQueryBoundP ((toInternalC B).main pk) (fun i => i.isRight = true) qs := by
  intro pk
  simp only [toInternalC, isQueryBoundP_map_iff]
  apply (hB pk).simulateQ_of_step
  · rintro (t | e) ht
    · simp at ht
    · simp only [signingImplC]
      cases pureEncode e.1 <;> simp
  · rintro (t | e) ht
    · simp [signingImplC]
    · simp at ht

/-! ## The internal game on byte strings -/

/-- The oracle interface of a byte-level chosen-`addrnd` forger (internal interface). -/
abbrev bSpec (prims : Primitives vp.params) :=
  unifSpec + (CQuery prims →ₒ List Byte)

variable (vp prims) in
/-- A strong forger against the byte-level internal interface that picks `addrnd` on every
query: it receives the public-key bytes and outputs a message and signature bytes. -/
structure BytesForgerC where
  /-- The forger's program. -/
  main : List Byte → OracleComp (bSpec prims) (List Byte × List Byte)

/-- The returned `(message, signature bytes)` pairs. -/
abbrev BLog : Type := List (List Byte × List Byte)

variable (codec) in
/-- The byte-level signing oracle at secret-key bytes `sk`: `(M, addrnd) ↦ byteSign M sk addrnd`,
recording `(M, bytes)`. -/
def bOracle (sk : List Byte) : QueryImpl (CQuery prims →ₒ List Byte) (StateT BLog ProbComp) where
  toFun q := do
    let s := byteSign vp prims codec q.1 sk q.2
    modify (· ++ [(q.1, s)])
    return s

variable (codec) in
open scoped Classical in
/-- The winning check: `byteVerify` accepts, and the pair was never returned. -/
noncomputable def bytesSufC (pk : List Byte) (f : List Byte × List Byte) (log : BLog) : Bool :=
  decide (f ∉ log) && byteVerify vp prims codec f.1 f.2 pk

variable (codec pkSeedDist) in
/-- **The byte-level SUF-CMA experiment with caller-chosen `opt_rand` (internal interface).** -/
noncomputable def bytesExpC (B : BytesForgerC vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  let kp := byteKeygen vp prims codec skSeed skPrf pkSeed
  let z ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT BLog ProbComp) +
    bOracle codec kp.2) (B.main kp.1)).run []
  return bytesSufC codec kp.1 z.1 z.2

variable (codec pkSeedDist) in
/-- Advantage of a byte-level chosen-`addrnd` strong forger (internal interface). -/
noncomputable def bytesSufAdvC (B : BytesForgerC vp prims) : ℝ≥0∞ :=
  prTrue (bytesExpC codec pkSeedDist B)

variable (codec) in
/-- How `bytesToTypedC` answers the byte forger: forward sampling; answer `(M, addrnd)` by one
typed query `(M, addrnd)` and encode the answer. -/
def bImplC : QueryImpl (bSpec prims) (OracleComp (cSpec vp prims)) where
  toFun
  | .inl t => (query (spec := cSpec vp prims) (.inl t) : OracleComp _ (unifSpec.Range t))
  | .inr q => encodeSignature vp codec <$>
      (query (spec := cSpec vp prims) (.inr q) :
        OracleComp _ (GeneralScheme.SignatureCore vp prims.core))

variable (codec) in
/-- Parse a byte forgery (fallback `dummySig default`, used only when the bytes do not parse). -/
def readB (out : List Byte × List Byte) : List Byte × GeneralScheme.SignatureCore vp prims.core :=
  (out.1, ((decodeSignature vp codec out.2).toOption).getD (dummySig default))

variable (codec) in
/-- **The typed chosen-`addrnd` forger built from a byte-level one.** -/
def bytesToTypedC (B : BytesForgerC vp prims) : CForger vp prims where
  main pk := readB codec <$> simulateQ (bImplC codec) (B.main (encodePublicKey codec pk))

variable (codec) in
/-- The encoded log. -/
def encLog (log : RetLog vp prims) : BLog :=
  log.map fun e => (e.1, encodeSignature vp codec e.2)

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y] in
theorem run_bImplC (sk : SecretKeyCore prims.core) {α : Type}
    (oa : OracleComp (bSpec prims) α) (s : RetLog vp prims) :
    (fun z => (z.1, encLog codec z.2)) <$>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (RetLog vp prims) ProbComp) +
          retOracle (fun q => (pure (GeneralScheme.signInternal vp prims q.1 sk q.2) :
            ProbComp (GeneralScheme.SignatureCore vp prims.core))))
          (simulateQ (bImplC codec) oa) : StateT (RetLog vp prims) ProbComp α).run s =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT BLog ProbComp) +
          bOracle codec (encodeSecretKey codec sk)) oa).run (encLog codec s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      simp [bImplC]
      refine bind_congr fun a => ?_
      exact ih a s
    | inr q =>
      have hd : encLog codec (s ++ [(q.1, GeneralScheme.signInternal vp prims q.1 sk q.2)]) =
          encLog codec s ++
            [(q.1, encodeSignature vp codec (GeneralScheme.signInternal vp prims q.1 sk q.2))] := by
        simp [encLog]
      have hstep : bImplC codec (.inr q) = encodeSignature vp codec <$>
          (query (spec := cSpec vp prims) (.inr q) :
            OracleComp _ (GeneralScheme.SignatureCore vp prims.core)) := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, hstep]
      simp [bOracle, retOracle, byteSign_encode]
      rw [← hd]
      simpa [bOracle, retOracle, byteSign_encode] using ih _ _

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] in
/-- A winning byte output gives a winning typed output. -/
theorem sufC_of_bytesSufC (pk : PublicKeyCore prims.core) (f : List Byte × List Byte)
    (log : RetLog vp prims)
    (h : bytesSufC codec (encodePublicKey codec pk) f (encLog codec log) = true) :
    sufC pk (readB codec f) log = true := by
  classical
  obtain ⟨m, raw⟩ := f
  unfold bytesSufC at h
  rw [Bool.and_eq_true, decide_eq_true_eq, byteVerify_encode] at h
  obtain ⟨hfresh, hv⟩ := h
  cases hd : decodeSignature vp codec raw with
  | error e => rw [hd] at hv; cases hv
  | ok σ =>
    rw [hd] at hv
    have hraw : raw = encodeSignature vp codec σ := (decodeSignature_eq_ok_iff vp codec raw σ).1 hd
    have hr : readB codec (m, raw) = (m, σ) := by simp [readB, hd, Except.toOption]
    rw [hr]
    unfold sufC
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun hm => hfresh ?_, hv⟩
    rw [hraw]
    exact List.mem_map.mpr ⟨(m, σ), hm, rfl⟩

/-- **The byte-level advantage is at most the typed one** (internal interface, chosen
`addrnd`). -/
theorem bytes_chosen_advantage_le (B : BytesForgerC vp prims) :
    bytesSufAdvC codec pkSeedDist B ≤ sufAdvC pkSeedDist (bytesToTypedC codec B) := by
  unfold bytesSufAdvC sufAdvC bytesExpC realExpC
  refine prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono _ _ _ fun skSeed _ =>
    prTrue_bind_mono _ _ _ fun skPrf _ => ?_
  have hrun := run_bImplC (codec := codec)
    (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2
    (B.main (encodePublicKey codec (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1))
    []
  have hR : (fun z => (z.1, encLog codec z.2)) <$>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (RetLog vp prims) ProbComp) +
          retOracle (fun q => (pure (GeneralScheme.signInternal vp prims q.1
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2 q.2) :
            ProbComp (GeneralScheme.SignatureCore vp prims.core))))
          (simulateQ (bImplC codec) (B.main (encodePublicKey codec
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)))).run [] =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT BLog ProbComp) +
          bOracle codec (byteKeygen vp prims codec skSeed skPrf pkSeed).2)
          (B.main (byteKeygen vp prims codec skSeed skPrf pkSeed).1)).run [] := hrun
  have hT : runRet (bytesToTypedC codec B)
      (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1
      (fun q => pure (GeneralScheme.signInternal vp prims q.1
        (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2 q.2)) =
      (fun z => (readB codec z.1, z.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (RetLog vp prims) ProbComp) +
          retOracle (fun q => (pure (GeneralScheme.signInternal vp prims q.1
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2 q.2) :
            ProbComp (GeneralScheme.SignatureCore vp prims.core))))
          (simulateQ (bImplC codec) (B.main (encodePublicKey codec
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)))).run [] := by
    unfold runRet bytesToTypedC
    simp only [simulateQ_map, StateT.run_map]
  dsimp only
  rw [hT, ← hR]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  cases ha : bytesSufC codec (byteKeygen vp prims codec skSeed skPrf pkSeed).1 z.1
      (encLog codec z.2)
  · simp [prTrue]
  · rw [sufC_of_bytesSufC _ _ _ ha]

/-- **Resources of `bytesToTypedC`**: at most as many signing queries as the byte forger. -/
theorem bytesToTypedC_queryBound (B : BytesForgerC vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    ∀ pk, IsQueryBoundP ((bytesToTypedC codec B).main pk) (fun i => i.isRight = true) qs := by
  intro pk
  simp only [bytesToTypedC, isQueryBoundP_map_iff]
  apply (hB _).simulateQ_of_step
  · rintro (t | e) ht
    · simp at ht
    · simp [bImplC]
  · rintro (t | e) ht
    · simp [bImplC]
    · simp at ht

/-! ## The external pure game on byte strings -/

/-- An external signing query with caller-chosen randomness, on bytes: `((M, ctx), addrnd)`. -/
abbrev pbSpec (prims : Primitives vp.params) :=
  unifSpec + (EQuery prims →ₒ Option (List Byte))

variable (vp prims) in
/-- A strong forger against the byte-level external pure interface that picks `addrnd` on every
query (the Rust `slh_sign` / `try_sign_with_context(msg, ctx, opt_rand)` as its oracle). -/
structure PureBytesForgerC where
  /-- The forger's program. -/
  main : List Byte →
    OracleComp (pbSpec prims) ((List Byte × List Byte) × Option (List Byte))

/-- The returned `((M, ctx), result)` pairs. -/
abbrev PBLog : Type := List ((List Byte × List Byte) × Option (List Byte))

variable (codec) in
/-- The byte-level external signing oracle: `((M, ctx), addrnd) ↦ byteSignPure M ctx sk addrnd`,
recording `((M, ctx), result)`. -/
def pbOracle (sk : List Byte) :
    QueryImpl (EQuery prims →ₒ Option (List Byte)) (StateT PBLog ProbComp) where
  toFun q := do
    let s := byteSignPure vp prims codec q.1.1 q.1.2 sk q.2
    modify (· ++ [(q.1, s)])
    return s

variable (codec) in
/-- Byte-level external verification of a signature value (`none` is rejected). -/
def pbVerify (pk : List Byte) (e : List Byte × List Byte) : Option (List Byte) → Bool
  | some raw => byteVerifyPure vp prims codec e.1 raw e.2 pk
  | none => false

variable (codec) in
open scoped Classical in
/-- The winning check: `byteVerifyPure` accepts, and the pair was never returned. -/
noncomputable def pureBytesSufC (pk : List Byte)
    (f : (List Byte × List Byte) × Option (List Byte)) (log : PBLog) : Bool :=
  decide (f ∉ log) && pbVerify codec pk f.1 f.2

variable (codec pkSeedDist) in
/-- **The byte-level SUF-CMA experiment of the external pure interface with caller-chosen
`opt_rand`.** -/
noncomputable def pureBytesExpC (B : PureBytesForgerC vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  let kp := byteKeygen vp prims codec skSeed skPrf pkSeed
  let z ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PBLog ProbComp) +
    pbOracle codec kp.2) (B.main kp.1)).run []
  return pureBytesSufC codec kp.1 z.1 z.2

variable (codec pkSeedDist) in
/-- Advantage of a byte-level external chosen-`addrnd` strong forger. -/
noncomputable def pureBytesSufAdvC (B : PureBytesForgerC vp prims) : ℝ≥0∞ :=
  prTrue (pureBytesExpC codec pkSeedDist B)

variable (codec) in
/-- How `pureBytesToTypedC` answers the byte forger: forward sampling; answer
`((M, ctx), addrnd)` by one typed query and encode the answer (`encodePureSig`). -/
def pbImplC : QueryImpl (pbSpec prims) (OracleComp (eSpec vp prims)) where
  toFun
  | .inl t => (query (spec := eSpec vp prims) (.inl t) : OracleComp _ (unifSpec.Range t))
  | .inr q => encodePureSig vp prims codec <$>
      (query (spec := eSpec vp prims) (.inr q) : OracleComp _ (ESig vp prims))

variable (codec) in
/-- Parse a byte-level external forgery (fallback: an error value, which never verifies). -/
def readPB (out : (List Byte × List Byte) × Option (List Byte)) :
    (List Byte × List Byte) × ESig vp prims :=
  (out.1, (decodePureSig vp prims codec out.2).getD (.error (.contextTooLong 0)))

variable (codec) in
/-- **The typed external chosen-`addrnd` forger built from a byte-level one.** -/
def pureBytesToTypedC (B : PureBytesForgerC vp prims) : EForgerC vp prims where
  main pk := readPB codec <$> simulateQ (pbImplC codec) (B.main (encodePublicKey codec pk))

variable (codec) in
/-- The encoded external log. -/
def encELog (log : ELog vp prims) : PBLog :=
  log.map fun e => (e.1, encodePureSig vp prims codec e.2)

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y] in
theorem run_pbImplC (sk : SecretKeyCore prims.core) {α : Type}
    (oa : OracleComp (pbSpec prims) α) (s : ELog vp prims) :
    (fun z => (z.1, encELog codec z.2)) <$>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) + eOracle sk)
          (simulateQ (pbImplC codec) oa) : StateT (ELog vp prims) ProbComp α).run s =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PBLog ProbComp) +
          pbOracle codec (encodeSecretKey codec sk)) oa).run (encELog codec s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      simp [pbImplC]
      refine bind_congr fun a => ?_
      exact ih a s
    | inr q =>
      have hd : encELog codec
            (s ++ [(q.1, External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2)]) =
          encELog codec s ++ [(q.1, encodePureSig vp prims codec
            (External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2))] := by
        simp [encELog]
      have hstep : pbImplC codec (.inr q) = encodePureSig vp prims codec <$>
          (query (spec := eSpec vp prims) (.inr q) : OracleComp _ (ESig vp prims)) := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, hstep]
      simp [pbOracle, eOracle, byteSignPure_encode]
      rw [show (External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2).toOption.map
          (encodeSignature vp codec) = encodePureSig vp prims codec
            (External.signPureWithRandomizer vp prims q.1.1 q.1.2 sk q.2) from rfl, ← hd]
      simpa [pbOracle, eOracle, byteSignPure_encode] using ih _ _

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] in
/-- A winning byte-level external output gives a winning typed external output. -/
theorem extSufC_of_pureBytesSufC (pk : PublicKeyCore prims.core)
    (f : (List Byte × List Byte) × Option (List Byte)) (log : ELog vp prims)
    (h : pureBytesSufC codec (encodePublicKey codec pk) f (encELog codec log) = true) :
    extSufC pk (readPB codec f) log = true := by
  classical
  obtain ⟨e, sb⟩ := f
  unfold pureBytesSufC at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hfresh, hv⟩ := h
  cases sb with
  | none => simp [pbVerify] at hv
  | some raw =>
    simp only [pbVerify, byteVerifyPure_encode] at hv
    cases hd : decodeSignature vp codec raw with
    | error x => rw [hd] at hv; cases hv
    | ok σ =>
      rw [hd] at hv
      have hraw : raw = encodeSignature vp codec σ :=
        (decodeSignature_eq_ok_iff vp codec raw σ).1 hd
      have hr : readPB codec (e, some raw) = (e, .ok σ) := by
        simp [readPB, decodePureSig, hd, Except.toOption]
      rw [hr]
      unfold extSufC
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun hm => hfresh ?_, hv⟩
      rw [hraw]
      exact List.mem_map.mpr ⟨(e, .ok σ), hm, rfl⟩

/-- **The byte-level external advantage is at most the typed external one** (chosen
`addrnd`). -/
theorem pure_bytes_chosen_advantage_le (B : PureBytesForgerC vp prims) :
    pureBytesSufAdvC codec pkSeedDist B ≤ extSufAdvC pkSeedDist (pureBytesToTypedC codec B) := by
  unfold pureBytesSufAdvC extSufAdvC pureBytesExpC extRealExpC
  refine prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono _ _ _ fun skSeed _ =>
    prTrue_bind_mono _ _ _ fun skPrf _ => ?_
  have hR : (fun z => (z.1, encELog codec z.2)) <$>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) +
          eOracle (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2)
          (simulateQ (pbImplC codec) (B.main (encodePublicKey codec
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)))).run [] =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PBLog ProbComp) +
          pbOracle codec (byteKeygen vp prims codec skSeed skPrf pkSeed).2)
          (B.main (byteKeygen vp prims codec skSeed skPrf pkSeed).1)).run [] :=
    run_pbImplC (codec := codec) (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2
      (B.main (encodePublicKey codec (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1))
      []
  have hT : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) +
          eOracle (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2)
          ((pureBytesToTypedC codec B).main
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)).run [] =
      (fun z => (readPB codec z.1, z.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (ELog vp prims) ProbComp) +
          eOracle (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2)
          (simulateQ (pbImplC codec) (B.main (encodePublicKey codec
            (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1)))).run [] := by
    unfold pureBytesToTypedC
    simp only [simulateQ_map, StateT.run_map]
  dsimp only
  rw [hT, ← hR]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  cases ha : pureBytesSufC codec (byteKeygen vp prims codec skSeed skPrf pkSeed).1 z.1
      (encELog codec z.2)
  · simp [prTrue]
  · rw [extSufC_of_pureBytesSufC _ _ _ ha]

/-- **Resources of `pureBytesToTypedC`**: at most as many signing queries as the byte forger. -/
theorem pureBytesToTypedC_queryBound (B : PureBytesForgerC vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    ∀ pk, IsQueryBoundP ((pureBytesToTypedC codec B).main pk) (fun i => i.isRight = true) qs := by
  intro pk
  simp only [pureBytesToTypedC, isQueryBoundP_map_iff]
  apply (hB _).simulateQ_of_step
  · rintro (t | e) ht
    · simp at ht
    · simp [pbImplC]
  · rintro (t | e) ht
    · simp [pbImplC]
    · simp at ht

/-! ## The PRF term on the secret-key address domain

The `PRF` term of `bound` is in the game `skPrf`, whose domain is all of `Adrs` and which is
false at SHA2-128s (`skPrf_broken_128s`).  As `Reduction.SufPrfV2` does for `bPrfW`, the
distinguisher `bPrfC B` is moved to the game `skPrfC` on `SkAdrs vp` without changing its
advantage (`prfAdvantageC_bPrfCC`), and `boundC` is `bound` with that term. -/

section PrfDom

attribute [local instance] prfQC

/-- The function queries of `bRestC B pkSeed` are at `pkSeed` and secret-key addresses. -/
theorem queriesIn_bRestC_skDom (hb : CanonicalAddressBounds vp.params) (B : CForger vp prims)
    (pkSeed : prims.PkSeed) :
    Tables.QueriesIn {d : prims.PkSeed × Adrs | d.1 = pkSeed ∧ SkDom vp d.2}
      (bRestC B pkSeed) := by
  set S : Set (prims.PkSeed × Adrs) := {d | d.1 = pkSeed ∧ SkDom vp d.2} with hSdef
  have hsecret : ∀ a b, b ∈ constructionAddresses vp → .inl a ∈ childAdrs vp b →
      Tables.QueriesIn S (PRFScheme.functionQuery (pkSeed, a) :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) :=
    fun a b hmem hab =>
      Tables.queriesIn_functionQuery ⟨rfl, skDom_of_secretChild hb hmem hab⟩
  unfold bRestC
  refine Tables.queriesIn_bind (Tables.queriesIn_liftM S _) fun skPrf => ?_
  refine Tables.queriesIn_bind ?_ fun root => ?_
  · exact keygenInternalWithSecretM_pred_of_ledger
      (m := OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y))
      (fun {α} oa => Tables.QueriesIn S oa) (fun x => Tables.queriesIn_pure S x)
      (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core hsecret pkSeed
      (fun a _ xs => Tables.queriesIn_pure S _)
  refine Tables.queriesIn_bind ?_ fun z => Tables.queriesIn_pure S _
  unfold runForgerRet
  refine AllQueriesSatisfy.simulateQ_run (P := fun _ => True)
    (allQueriesSatisfy_of_forall (fun _ => trivial) _) (fun t _ s => ?_) []
  cases t with
  | inl n =>
    simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
    exact Tables.queriesIn_bind (Tables.queriesIn_liftM S (liftM (unifSpec.query n)))
      fun x => Tables.queriesIn_pure S _
  | inr q =>
    simp [retOracle, prfSignC]
    exact signInternalWithSecretRandomizerM_pred_of_ledger
      (m := OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y))
      (fun {α} oa => Tables.QueriesIn S oa) (fun x => Tables.queriesIn_pure S x)
      (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core hsecret q.1 pkSeed root _
      (fun a _ xs => Tables.queriesIn_pure S _) (Tables.queriesIn_pure S _)

end PrfDom

variable (pkSeedDist) in
/-- The `PRF` distinguisher of the chosen-`addrnd` proof on the secret-key address domain:
`bPrfC B` behind the forwarding wrapper. -/
noncomputable def bPrfCC (B : CForger vp prims) :
    PRFScheme.PRFAdversary (prims.PkSeed × SkAdrs vp) prims.Y :=
  simulateQ (Restrict.restrictImpl (skRestrict vp prims)) (bPrfC pkSeedDist B)

/-- `bPrfCC B` has in `skPrfC` exactly the advantage of `bPrfC B` in `skPrf`. -/
theorem prfAdvantageC_bPrfCC (hb : CanonicalAddressBounds vp.params) (B : CForger vp prims) :
    (skPrfC vp prims).prfAdvantage (bPrfCC pkSeedDist B) =
      (skPrf vp prims).prfAdvantage (bPrfC pkSeedDist B) :=
  prfAdvantageC_eq_of pkSeedDist (bRestC B) (queriesIn_bRestC_skDom hb B)

variable (pkSeedDist) in
/-- `bound` with the `PRF` term in the game `skPrfC` on the secret-key address domain. -/
noncomputable def boundC
    (B₁ : PRFScheme.PRFAdversary (prims.PkSeed × SkAdrs vp) prims.Y) (B₂ : MsgPrfAdv prims)
    (B₃ : KeyedHash.ITSRAdversary (itsrProblem vp prims))
    (B₄ : TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Adversary
      (forsOpenPreProblem vp prims pkSeedDist))
    (B₅ : TweakableHash.SM_DT_TCR_Adversary (tcrProblem vp prims pkSeedDist))
    (B₆ : TweakableHash.SM_DT_UD_Adversary (wotsUdProblem vp prims pkSeedDist))
    (B₇ : TweakableHash.SM_DT_PRE_Adversary (wotsPreProblem vp prims pkSeedDist))
    (B₈ : TweakableHash.SM_DT_TCR_Adversary (wotsTcrProblem vp prims pkSeedDist)) : ℝ≥0∞ :=
  (skPrfC vp prims).prfAdvantage B₁ + (msgPrf vp prims).prfAdvantage B₂ +
    KeyedHash.ITSRAdvantage B₃ +
    TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage B₄ +
    TweakableHash.SM_DT_TCR_Advantage B₅ +
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * TweakableHash.SM_DT_UD_Advantage B₆ +
    TweakableHash.SM_DT_PRE_Advantage B₇ +
    TweakableHash.SM_DT_TCR_Advantage B₈

/-- **SUF-CMA with caller-chosen `opt_rand`, `PRF` term on the secret-key address domain.** -/
theorem slhdsa_suf_cma_chosenRandC (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤
      boundC pkSeedDist (bPrfCC pkSeedDist B) (bPrfMsgC pkSeedDist B) (bItsrC pkSeedDist B)
        (bOpenPreC pkSeedDist B) (bTcrC pkSeedDist B)
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) := by
  have h := slhdsa_suf_cma_chosenRand (pkSeedDist := pkSeedDist) hS B
  unfold bound at h
  unfold boundC
  rw [prfAdvantageC_bPrfCC hS.bounds B]
  exact h

/-! ## Byte-level theorems -/

/-- **SUF-CMA on byte strings with caller-chosen `opt_rand` (internal interface, FIPS 205
Alg. 18–20)**: the eight terms of `slhdsa_suf_cma_chosenRand` at the adversaries built from
`bytesToTypedC codec B`. -/
theorem slhdsa_bytes_suf_cma_chosenRand (hS : Structural vp prims) (B : BytesForgerC vp prims) :
    bytesSufAdvC codec pkSeedDist B ≤
      boundC pkSeedDist (bPrfCC pkSeedDist (bytesToTypedC codec B))
        (bPrfMsgC pkSeedDist (bytesToTypedC codec B))
        (bItsrC pkSeedDist (bytesToTypedC codec B)) (bOpenPreC pkSeedDist (bytesToTypedC codec B))
        (bTcrC pkSeedDist (bytesToTypedC codec B))
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B)))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B)))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B))) :=
  (bytes_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRandC hS _)

/-- **SUF-CMA on byte strings with caller-chosen `opt_rand` (external pure interface, FIPS 205
Alg. 22/24)**: the eight terms at the adversaries built from
`toInternalC (pureBytesToTypedC codec B)`. -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand (hS : Structural vp prims)
    (B : PureBytesForgerC vp prims) :
    pureBytesSufAdvC codec pkSeedDist B ≤
      boundC pkSeedDist (bPrfCC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
        (bPrfMsgC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
        (bItsrC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
        (bOpenPreC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
        (bTcrC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B))))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B))))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B)))) :=
  ((pure_bytes_chosen_advantage_le B).trans (ext_chosen_advantage_le _)).trans
    (slhdsa_suf_cma_chosenRandC hS _)

variable (codec pkSeedDist) in
/-- The bound of `slhdsa_bytes_suf_cma_chosenRand` (`boundC` at the adversaries of
`bytesToTypedC codec B`), as one name for the Rust attachments. -/
noncomputable abbrev bytesBoundC (B : BytesForgerC vp prims) : ℝ≥0∞ :=
  boundC pkSeedDist (bPrfCC pkSeedDist (bytesToTypedC codec B))
    (bPrfMsgC pkSeedDist (bytesToTypedC codec B))
    (bItsrC pkSeedDist (bytesToTypedC codec B)) (bOpenPreC pkSeedDist (bytesToTypedC codec B))
    (bTcrC pkSeedDist (bytesToTypedC codec B))
    (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B)))
    (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B)))
    (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec B)))

variable (codec pkSeedDist) in
/-- The bound of `slhdsa_pure_bytes_suf_cma_chosenRand` (`boundC` at the adversaries of
`toInternalC (pureBytesToTypedC codec B)`), as one name for the Rust attachments. -/
noncomputable abbrev pureBytesBoundC (B : PureBytesForgerC vp prims) : ℝ≥0∞ :=
  boundC pkSeedDist (bPrfCC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (bPrfMsgC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (bItsrC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (bOpenPreC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (bTcrC pkSeedDist (toInternalC (pureBytesToTypedC codec B)))
    (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B))))
    (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B))))
    (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec B))))

/-! ## SLH-DSA-SHA2-128s -/

/-- **SUF-CMA of SLH-DSA-SHA2-128s on byte strings with caller-chosen `opt_rand` (internal).** -/
theorem slhdsa_bytes_suf_cma_chosenRand_128s (pkSeedDist : ProbComp Link.prims.PkSeed)
    (B : BytesForgerC Link.vp Link.prims) :
    bytesSufAdvC codec128s pkSeedDist B ≤
      boundC pkSeedDist (bPrfCC pkSeedDist (bytesToTypedC codec128s B))
        (bPrfMsgC pkSeedDist (bytesToTypedC codec128s B))
        (bItsrC pkSeedDist (bytesToTypedC codec128s B))
        (bOpenPreC pkSeedDist (bytesToTypedC codec128s B))
        (bTcrC pkSeedDist (bytesToTypedC codec128s B))
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec128s B)))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec128s B)))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (bytesToTypedC codec128s B))) :=
  slhdsa_bytes_suf_cma_chosenRand structural_128s B

/-- **SUF-CMA of the external pure interface of SLH-DSA-SHA2-128s on byte strings with
caller-chosen `opt_rand`.** -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand_128s (pkSeedDist : ProbComp Link.prims.PkSeed)
    (B : PureBytesForgerC Link.vp Link.prims) :
    pureBytesSufAdvC codec128s pkSeedDist B ≤
      boundC pkSeedDist (bPrfCC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)))
        (bPrfMsgC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)))
        (bItsrC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)))
        (bOpenPreC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)))
        (bTcrC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)))
        (rUd pkSeedDist
          (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec128s B))))
        (rPre pkSeedDist
          (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec128s B))))
        (rTcr pkSeedDist
          (bWotsC (pkSeedDist := pkSeedDist) (toInternalC (pureBytesToTypedC codec128s B)))) :=
  slhdsa_pure_bytes_suf_cma_chosenRand structural_128s B

end ChosenRand

end Reduction
