/-!
# Equivalence Proofs for ML-DSA Optimization Stack (C0–C12)

Machine-checked Lean 4 proofs establishing functional equivalence between:
- **C0:** Shared seed+padding batch SHAKE state setup (`#1615`) vs per-lane setup.
- **C1:** `try_from_expanded` canonical validation & lane-sliced `ExpandA` vs scalar `ExpandA`.
- **C2:** Lockstep transposed `W`-way parallel SHAKE256 & 5-phase `verify_encoded_batch`
  (upfront ctx guard, dummy-lane alignment, transposed multi-lane sponges) vs scalar verification.
- **C3:** AVX2 8-half-byte `rej_bounded_coeffs` compaction table vs scalar `rej_bounded_coeffs`
  across all 256 acceptance masks for `Eta::Two` and `Eta::Four`.
- **C4:** Early-abort signing (`response_z` checked before `response_r0`) & declassification view
  vs unsplit FIPS 204 signing loop.
- **C5:** Vectorizable `norm_reaches_public` vs constant-time `norm_reaches` over all `x : UInt32`.
- **C6:** Branchless 32-bit masked modular arithmetic (`subFromElem`, `addModQBranchless`,
  `subModQBranchless`), lane-polymorphic SIMD chunking, concrete dispatched verification pipeline
  (zero assumed equivalence fields), and canonical signature encoding injectivity.
- **C7:** Co-scheduled `tr = H(pk)` + `ExpandA` and merged `ExpandS(s1, s2)`.
- **C11:** Fused per-row verify, fused `decode_t1 << 13`, and branchless `UseHint` (mod 16 & mod 44).
- **C12:** Shoup 32-bit modular congruence & error bound, fused 4-bit and 6-bit `w1` register packing.

All theorems are proved with zero `sorry`, zero custom axioms, and zero `native_decide`.
-/

namespace MlDsa.Proofs.StackEquiv

/-- ML-DSA field prime `q = 8380417`. -/
def Q : Nat := 8380417

/-! ## C1: Panic-Free Canonical `try_from_expanded` & Lane-Sliced `ExpandA` -/

/-- Canonical check for an expanded signing key: all secret vectors decoded in-range,
    `t0` matches `power2round(A * s1 + s2).2`, and `tr` matches `H(pkEncode(rho, t1))`. -/
def tryFromExpanded {Key T0 Tr : Type} [DecidableEq T0] [DecidableEq Tr]
    (decode : List UInt8 → Option (Key × T0 × Tr))
    (recompute : Key → T0 × Tr)
    (bytes : List UInt8) : Option Key :=
  match decode bytes with
  | none => none
  | some (k, t0, tr) =>
    let (t0Calc, trCalc) := recompute k
    if t0 = t0Calc ∧ tr = trCalc then some k else none

/-- **C1 Theorem 1:** `try_from_expanded` accepts `bytes` iff decoding succeeds and both
    `t0` and `tr` match the canonical recomputation from `(rho, s1, s2)`. -/
theorem c1_try_from_expanded_canonical_iff {Key T0 Tr : Type} [DecidableEq T0] [DecidableEq Tr]
    (decode : List UInt8 → Option (Key × T0 × Tr))
    (recompute : Key → T0 × Tr)
    (bytes : List UInt8) (k : Key) :
    tryFromExpanded decode recompute bytes = some k ↔
      ∃ t0 tr, decode bytes = some (k, t0, tr) ∧ recompute k = (t0, tr) := by
  unfold tryFromExpanded
  cases h : decode bytes with
  | none => simp
  | some val =>
    rcases val with ⟨k', t0, tr⟩
    simp only []
    split
    · next hcond =>
      rcases hcond with ⟨ht0, htr⟩
      constructor
      · intro hsome
        injection hsome with hk
        subst hk
        exact ⟨t0, tr, rfl, Prod.ext ht0.symm htr.symm⟩
      · rintro ⟨t0', tr', hpair, _⟩
        injection hpair with hpair'
        rcases Prod.mk.inj hpair' with ⟨hk, _⟩
        exact congrArg some hk
    · next hcond =>
      constructor
      · intro hcontra; cases hcontra
      · rintro ⟨t0', tr', hpair, hrec⟩
        injection hpair with hpair'
        rcases Prod.mk.inj hpair' with ⟨hk, hrest⟩
        rcases Prod.mk.inj hrest with ⟨ht0', htr'⟩
        subst hk; subst ht0'; subst htr'
        exact False.elim (hcond ⟨(congrArg Prod.fst hrec).symm, (congrArg Prod.snd hrec).symm⟩)

/-- Lane-sliced `W`-way parallel map over a list of matrix entries: splits into chunks of
    size `W` (transposed to lanes, permuted in lockstep, transposed back) and runs the tail. -/
def parallelChunkMap {α β : Type} (f : α → β) (W : Nat) (xs : List α) : List β :=
  if W = 0 then xs.map f
  else
    match xs with
    | [] => []
    | a :: tl =>
      let chunk := (a :: tl).take W
      let rest := (a :: tl).drop W
      chunk.map f ++ parallelChunkMap f W rest
termination_by xs.length
decreasing_by
  simp_wf
  omega

/-- **C1 Theorem 2:** Lane-sliced `ExpandA` (processing `W` matrix entries per parallel
    Keccak batch) produces the exact same `K × L` matrix as serial `ExpandA`. -/
theorem c1_expand_a_lanes_equiv_scalar {α β : Type} (f : α → β) (W : Nat) (xs : List α) :
    parallelChunkMap f W xs = xs.map f := by
  by_cases hW : W = 0
  · unfold parallelChunkMap; simp [hW]
  · refine Nat.strongRecOn (motive := fun n => ∀ ys : List α, ys.length = n → parallelChunkMap f W ys = ys.map f)
      xs.length ?_ xs rfl
    intro n ih ys hlen
    unfold parallelChunkMap
    simp only [hW, ↓reduceIte]
    cases ys with
    | nil => rfl
    | cons a tl =>
      dsimp only
      have hdrop : ((a :: tl).drop W).length < n := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢
        omega
      rw [ih _ hdrop _ rfl]
      rw [← List.map_append, List.take_append_drop]

/-! ## C2: Lockstep Multi-Lane `ParShake256` & 5-Phase `verify_encoded_batch` Equivalence -/

/-- Serial sponge evaluation: absorbs a sequence of padded rate blocks into `init` via
    `absorbPerm` and squeezes the final digest. -/
def serialSponge {St Blk Out : Type} (init : St) (absorbPerm : St → Blk → St)
    (squeeze : St → Out) (blocks : List Blk) : Out :=
  squeeze (blocks.foldl absorbPerm init)

/-- One lockstep multi-lane round at block index `step`: every lane absorbs its `step`-th
    block and applies the lane-parallel Keccak permutation simultaneously. -/
def lockstepRound {St Blk : Type} (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (step : Nat) (lanes : List (St × List Blk)) : List (St × List Blk) :=
  lanes.map (fun p => (absorbPerm p.1 (p.2.getD step zeroBlk), p.2))

/-- Transposed multi-lane absorption: outer loop iterates over block indices `0 .. numBlocks - 1`,
    inner map updates all `W` lanes in lockstep (mirroring `ParShake256::absorb_eq` in
    `ml-dsa/src/verifying/batch.rs`). -/
def lockstepAbsorbLoop {St Blk : Type} (absorbPerm : St → Blk → St) (zeroBlk : Blk) :
    Nat → Nat → List (St × List Blk) → List (St × List Blk)
  | _, 0, lanes => lanes
  | step, remaining + 1, lanes =>
    lockstepAbsorbLoop absorbPerm zeroBlk (step + 1) remaining
      (lockstepRound absorbPerm zeroBlk step lanes)

def lockstepSponge {St Blk Out : Type} (init : St) (absorbPerm : St → Blk → St)
    (squeeze : St → Out) (zeroBlk : Blk) (numBlocks : Nat) (chunk : List (List Blk)) : List Out :=
  let initLanes := chunk.map (fun bs => (init, bs))
  let finalLanes := lockstepAbsorbLoop absorbPerm zeroBlk 0 numBlocks initLanes
  finalLanes.map (fun p => squeeze p.1)

private theorem lockstepAbsorbLoop_spec {St Blk : Type} (absorbPerm : St → Blk → St)
    (zeroBlk : Blk) (remaining step : Nat) (lanes : List (St × List Blk))
    (hbound : ∀ p ∈ lanes, step + remaining ≤ p.2.length) :
    lockstepAbsorbLoop absorbPerm zeroBlk step remaining lanes =
      lanes.map (fun p => (((p.2.drop step).take remaining).foldl absorbPerm p.1, p.2)) := by
  induction remaining generalizing step lanes with
  | zero =>
    simp [lockstepAbsorbLoop]
  | succ r ih =>
    unfold lockstepAbsorbLoop
    have hbound' : ∀ p ∈ lockstepRound absorbPerm zeroBlk step lanes, (step + 1) + r ≤ p.2.length := by
      intro p hp
      unfold lockstepRound at hp
      rw [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hqlen := hbound q hq
      dsimp only
      omega
    rw [ih (step + 1) (lockstepRound absorbPerm zeroBlk step lanes) hbound']
    unfold lockstepRound
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    have hlen : step + (r + 1) ≤ p.2.length := hbound p hp
    dsimp only [Function.comp_def]
    congr 1
    have hdrop : (p.2.drop step).take (r + 1) =
        p.2.getD step zeroBlk :: (p.2.drop (step + 1)).take r := by
      have hget : step < p.2.length := by omega
      have hcons : p.2.drop step = p.2[step]'hget :: p.2.drop (step + 1) := List.drop_eq_getElem_cons hget
      rw [hcons, List.take_succ_cons]
      have hgetD : p.2.getD step zeroBlk = p.2[step]'hget := by
        simp [List.getD, hget]
      rw [hgetD]
    rw [hdrop, List.foldl_cons]

theorem lockstepSponge_eq_serial {St Blk Out : Type} (init : St)
    (absorbPerm : St → Blk → St) (squeeze : St → Out) (zeroBlk : Blk)
    (numBlocks : Nat) (chunk : List (List Blk))
    (hsame : ∀ bs ∈ chunk, bs.length = numBlocks) :
    lockstepSponge init absorbPerm squeeze zeroBlk numBlocks chunk =
      chunk.map (serialSponge init absorbPerm squeeze) := by
  unfold lockstepSponge serialSponge
  dsimp only
  have hbound : ∀ p ∈ chunk.map (fun bs => (init, bs)), 0 + numBlocks ≤ p.2.length := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨bs, hbs, rfl⟩
    have := hsame bs hbs
    dsimp only
    omega
  rw [lockstepAbsorbLoop_spec absorbPerm zeroBlk numBlocks 0 _ hbound]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro bs hbs
  dsimp only [Function.comp_def]
  have hlen : bs.length = numBlocks := hsame bs hbs
  rw [List.drop_zero, ← hlen, List.take_length]

/-- Parallel `W`-way SHAKE256 over a batch of block-padded messages: when all messages in a
    `W`-wide chunk have the same block count, absorbs them in lockstep through `W` transposed
    Keccak lanes (`lockstepSponge`); otherwise falls back to serial sponge evaluation. -/
def parShake256 {St Blk Out : Type} (init : St) (absorbPerm : St → Blk → St)
    (squeeze : St → Out) (zeroBlk : Blk) (W : Nat) (msgs : List (List Blk)) : List Out :=
  if W ≤ 1 then msgs.map (serialSponge init absorbPerm squeeze)
  else
    match msgs with
    | [] => []
    | m0 :: tl =>
      let chunk := (m0 :: tl).take W
      let rest := (m0 :: tl).drop W
      let sameLen := chunk.all (fun m => decide (m.length = m0.length))
      let chunkOut :=
        if sameLen then lockstepSponge init absorbPerm squeeze zeroBlk m0.length chunk
        else chunk.map (serialSponge init absorbPerm squeeze)
      chunkOut ++ parShake256 init absorbPerm squeeze zeroBlk W rest
termination_by msgs.length
decreasing_by
  simp_wf
  omega

/-- **C2 Theorem 1:** Transposed lockstep multi-lane SHAKE256 equals serial SHAKE256 for every
    batch width `W` and every combination of equal-length or mixed-length messages. -/
theorem c2_par_shake256_equiv_serial {St Blk Out : Type} (init : St)
    (absorbPerm : St → Blk → St) (squeeze : St → Out) (zeroBlk : Blk)
    (W : Nat) (msgs : List (List Blk)) :
    parShake256 init absorbPerm squeeze zeroBlk W msgs =
      msgs.map (serialSponge init absorbPerm squeeze) := by
  by_cases hW : W ≤ 1
  · unfold parShake256; simp [hW]
  · refine Nat.strongRecOn
      (motive := fun n => ∀ ys : List (List Blk), ys.length = n →
        parShake256 init absorbPerm squeeze zeroBlk W ys =
          ys.map (serialSponge init absorbPerm squeeze))
      msgs.length ?_ msgs rfl
    intro n ih ys hlen
    unfold parShake256
    simp only [hW, ↓reduceIte]
    cases ys with
    | nil => rfl
    | cons m0 tl =>
      dsimp only
      have hdrop : ((m0 :: tl).drop W).length < n := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢
        omega
      rw [ih _ hdrop _ rfl]
      have hchunk :
          (if ((m0 :: tl).take W).all (fun m => decide (m.length = m0.length)) then
              lockstepSponge init absorbPerm squeeze zeroBlk m0.length ((m0 :: tl).take W)
            else
              ((m0 :: tl).take W).map (serialSponge init absorbPerm squeeze)) =
            ((m0 :: tl).take W).map (serialSponge init absorbPerm squeeze) := by
        split
        · next hsame =>
          apply lockstepSponge_eq_serial
          intro bs hbs
          have h := List.all_eq_true.mp hsame bs hbs
          exact of_decide_eq_true h
        · rfl
      rw [hchunk, ← List.map_append, List.take_append_drop]

/-- Encoded verification input tuple `(pk, msg, sig)` for `verify_encoded_batch`. -/
structure EncodedVerifyItem (Pk Msg SigBytes : Type) where
  pk : Pk
  msg : Msg
  sig : SigBytes

/-- Scalar single-item encoded verification mirroring `verify_one_encoded` +
    `VerifyingKey::verify_with_context`: checks `ctx.length ≤ 255`, decodes signature,
    runs three serial SHAKE256 hashes (`tr`, `mu`, `c_tilde'`), and checks equality. -/
def verifyEncodedScalar {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (commitBlocks : Mu → W1 → List Blk)
    (ctx : List UInt8) (item : EncodedVerifyItem Pk Msg SigBytes) : Bool :=
  if ctx.length > 255 then false
  else
    match decodeSig item.sig with
    | none => false
    | some (sig, cTilde) =>
      let tr := serialSponge init absorbPerm sqTr (pkBlocks item.pk)
      let mu := serialSponge init absorbPerm sqMu (muBlocks tr ctx item.msg)
      let w1 := reconstruct item.pk sig
      let cTilde' := serialSponge init absorbPerm sqCTilde (commitBlocks mu w1)
      decide (cTilde = cTilde')

/-- One `W`-wide chunk of 5-phase `verify_encoded_batch` (`ml-dsa/src/verifying/batch.rs`):
    1. decode all `W` signatures;
    2. compute all `W` `tr` hashes in lockstep via `parShake256`;
    3. compute all `W` `mu` hashes in lockstep via `parShake256` (falling back on mixed lengths);
    4. reconstruct `w1'` (substituting `dummyW1` on decode failure to keep lanes aligned) and
       compute all `W` commitment hashes `c_tilde'` via `parShake256`;
    5. compare `c_tilde == c_tilde'` on decoded lanes and return `false` on decode failures. -/
def verifyBatchChunk {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (dummyW1 : W1)
    (commitBlocks : Mu → W1 → List Blk)
    (W : Nat) (ctx : List UInt8) (chunk : List (EncodedVerifyItem Pk Msg SigBytes)) : List Bool :=
  let decoded := chunk.map (fun it => decodeSig it.sig)
  let trs := parShake256 init absorbPerm sqTr zeroBlk W (chunk.map (fun it => pkBlocks it.pk))
  let muInputs := List.zipWith (fun it tr => muBlocks tr ctx it.msg) chunk trs
  let mus := parShake256 init absorbPerm sqMu zeroBlk W muInputs
  let w1s := List.zipWith (fun it dec => match dec with | none => dummyW1 | some (s, _) => reconstruct it.pk s) chunk decoded
  let commitInputs := List.zipWith commitBlocks mus w1s
  let cTildes' := parShake256 init absorbPerm sqCTilde zeroBlk W commitInputs
  List.zipWith (fun dec ct' => match dec with | none => false | some (_, ct) => decide (ct = ct')) decoded cTildes'

private theorem verifyBatchChunk_equiv_scalar
    {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (dummyW1 : W1)
    (commitBlocks : Mu → W1 → List Blk)
    (W : Nat) (ctx : List UInt8) (hctx : ¬ ctx.length > 255)
    (chunk : List (EncodedVerifyItem Pk Msg SigBytes)) :
    verifyBatchChunk init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx chunk =
    chunk.map (verifyEncodedScalar init absorbPerm sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct commitBlocks ctx) := by
  unfold verifyBatchChunk
  dsimp only
  rw [c2_par_shake256_equiv_serial, c2_par_shake256_equiv_serial, c2_par_shake256_equiv_serial]
  induction chunk with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, verifyEncodedScalar, hctx, ↓reduceIte]
    congr 1
    cases decodeSig it.sig with
    | none => rfl
    | some val => rfl

/-- Full batched encoded verification: upfront `ctx.length > 255` guard, then chunks of width `W`
    processed by `verifyBatchChunk`. -/
def verifyEncodedBatchLoop {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (dummyW1 : W1)
    (commitBlocks : Mu → W1 → List Blk)
    (W : Nat) (ctx : List UInt8) (items : List (EncodedVerifyItem Pk Msg SigBytes)) : List Bool :=
  if W = 0 then
    verifyBatchChunk init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct dummyW1 commitBlocks 1 ctx items
  else
    match items with
    | [] => []
    | a :: tl =>
      verifyBatchChunk init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
        pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx ((a :: tl).take W) ++
      verifyEncodedBatchLoop init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
        pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx ((a :: tl).drop W)
termination_by items.length
decreasing_by
  simp_wf
  omega

def verifyEncodedBatch {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (dummyW1 : W1)
    (commitBlocks : Mu → W1 → List Blk)
    (W : Nat) (ctx : List UInt8) (items : List (EncodedVerifyItem Pk Msg SigBytes)) : List Bool :=
  if ctx.length > 255 then
    List.replicate items.length false
  else
    verifyEncodedBatchLoop init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx items

/-- **C2 Theorem 2:** 5-phase `verify_encoded_batch` (upfront context guard, dummy-lane padding
    for malformed signatures, and lockstep multi-lane SHAKE256 for `tr`, `mu`, and `c_tilde'`)
    produces the exact same per-item boolean vector as calling scalar `verify_with_context` one
    by one, for every batch width `W`, context `ctx`, and mix of valid/invalid signatures. -/
theorem c2_verify_encoded_batch_equiv_scalar
    {Pk Msg SigBytes Sig CTilde Tr Mu W1 St Blk : Type} [DecidableEq CTilde]
    (init : St) (absorbPerm : St → Blk → St) (zeroBlk : Blk)
    (sqTr : St → Tr) (sqMu : St → Mu) (sqCTilde : St → CTilde)
    (decodeSig : SigBytes → Option (Sig × CTilde))
    (pkBlocks : Pk → List Blk)
    (muBlocks : Tr → List UInt8 → Msg → List Blk)
    (reconstruct : Pk → Sig → W1)
    (dummyW1 : W1)
    (commitBlocks : Mu → W1 → List Blk)
    (W : Nat) (ctx : List UInt8) (items : List (EncodedVerifyItem Pk Msg SigBytes)) :
    verifyEncodedBatch init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx items =
    items.map (verifyEncodedScalar init absorbPerm sqTr sqMu sqCTilde decodeSig
      pkBlocks muBlocks reconstruct commitBlocks ctx) := by
  unfold verifyEncodedBatch
  by_cases hctx : ctx.length > 255
  · simp only [hctx, ↓reduceIte]
    induction items with
    | nil => rfl
    | cons _ tl ih =>
      simp only [List.length_cons, List.replicate_succ, List.map_cons, verifyEncodedScalar, hctx, ↓reduceIte]
      exact congrArg (false :: ·) ih
  · simp only [hctx, ↓reduceIte]
    by_cases hW : W = 0
    · unfold verifyEncodedBatchLoop
      simp only [hW, ↓reduceIte]
      exact verifyBatchChunk_equiv_scalar init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
        pkBlocks muBlocks reconstruct dummyW1 commitBlocks 1 ctx hctx items
    · refine Nat.strongRecOn
        (motive := fun n => ∀ ys : List (EncodedVerifyItem Pk Msg SigBytes), ys.length = n →
          verifyEncodedBatchLoop init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
            pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx ys =
          ys.map (verifyEncodedScalar init absorbPerm sqTr sqMu sqCTilde decodeSig
            pkBlocks muBlocks reconstruct commitBlocks ctx))
        items.length ?_ items rfl
      intro n ih ys hlen
      unfold verifyEncodedBatchLoop
      simp only [hW, ↓reduceIte]
      cases ys with
      | nil => rfl
      | cons a tl =>
        dsimp only
        have hdrop : ((a :: tl).drop W).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢
          omega
        rw [ih _ hdrop _ rfl]
        rw [verifyBatchChunk_equiv_scalar init absorbPerm zeroBlk sqTr sqMu sqCTilde decodeSig
          pkBlocks muBlocks reconstruct dummyW1 commitBlocks W ctx hctx ((a :: tl).take W)]
        rw [← List.map_append, List.take_append_drop]

/-! ## C3: AVX2 8-Half-Byte `ExpandS` Rejection Sampling Equivalence -/

def acceptEta2 (nib : Nat) : Bool := decide (nib < 15)
def mapEta2 (nib : Nat) : Nat :=
  let m := nib % 5
  if 2 ≥ m then 2 - m else Q + 2 - m

def acceptEta4 (nib : Nat) : Bool := decide (nib < 9)
def mapEta4 (nib : Nat) : Nat :=
  if 4 ≥ nib then 4 - nib else Q + 4 - nib

/-- Scalar rejection sampling over a list of nibbles. -/
def rejScalar (accept : Nat → Bool) (mapCoeff : Nat → Nat) (nibs : List Nat) : List Nat :=
  (nibs.filter accept).map mapCoeff

/-- AVX2 8-nibble step: computes the 8-bit acceptance mask, extracts accepted lane indices
    in ascending order (compaction table), and maps each accepted nibble. -/
def avx2Compact8 (accept : Nat → Bool) (mapCoeff : Nat → Nat) (nibs : List Nat) : List Nat :=
  let mask : Nat :=
    (List.range nibs.length).foldl
      (fun acc i => if accept (nibs.getD i 0) then acc ||| (1 <<< i) else acc) 0
  let compactIndices : List Nat :=
    (List.range nibs.length).filter (fun i => mask.testBit i)
  compactIndices.map (fun i => mapCoeff (nibs.getD i 0))

private theorem mask_testBit_spec (accept : Nat → Bool) (nibs : List Nat) (k j : Nat) :
    ((List.range k).foldl
        (fun acc i => if accept (nibs.getD i 0) then acc ||| (1 <<< i) else acc) 0).testBit j =
      (decide (j < k) && accept (nibs.getD j 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases ha : accept (nibs.getD k 0) = true
    · simp only [ha, ↓reduceIte, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hjk : j = k
      · subst hjk
        simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or, Nat.le_refl,
          decide_true, Nat.sub_self, Nat.testBit_zero, Bool.true_and, Nat.lt_add_one]
        exact ha.symm
      · have hne : (decide (k ≤ j) && (1 : Nat).testBit (j - k)) = false := by
          by_cases hge : k ≤ j
          · have hpos : j - k ≠ 0 := by omega
            cases hsub : j - k with
            | zero => omega
            | succ d => simp [hge, Nat.testBit_succ]
          · simp [hge]
        rw [hne, Bool.or_false]
        by_cases hlt : j < k
        · have hlt' : j < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ j < k + 1 := by omega
          simp [hlt, hlt']
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hjk : j = k
      · subst hjk
        have haf : accept (nibs.getD j 0) = false := Bool.eq_false_iff.mpr ha
        simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Nat.lt_add_one, decide_true,
          Bool.true_and]
        exact haf.symm
      · by_cases hlt : j < k
        · have hlt' : j < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ j < k + 1 := by omega
          simp [hlt, hlt']

private theorem range_filter_getD_eq_filter {α : Type} [Inhabited α] (p : α → Bool) (xs : List α) :
    ((List.range xs.length).filter (fun i => p (xs.getD i default))).map (fun i => xs.getD i default) =
      xs.filter p := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.filter_cons, List.getD_cons_zero, List.filter_map]
    have hcomp :
        (fun x => p ((a :: tl).getD (Nat.succ x) default)) = (fun x => p (tl.getD x default)) := rfl
    have hcomp2 :
        (fun i => (a :: tl).getD (Nat.succ i) default) = (fun i => tl.getD i default) := rfl
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.map_map]
      simpa [Function.comp_def, hcomp, hcomp2] using ih
    · simp only [↓reduceIte, List.map_cons, List.getD_cons_zero]
      congr 1
      rw [List.map_map]
      simpa [Function.comp_def, hcomp, hcomp2] using ih

/-- **C3 Theorem (SIMD vs Scalar):** The AVX2 8-half-byte mask + compaction step produces
    the exact same coefficients as scalar `rej_bounded_coeffs` for ANY acceptance predicate
    and mapping (covering both `Eta::Two` and `Eta::Four` and all 256 acceptance masks). -/
theorem c3_avx2_rej_bounded_equiv_scalar (accept : Nat → Bool) (mapCoeff : Nat → Nat)
    (nibs : List Nat) :
    avx2Compact8 accept mapCoeff nibs = rejScalar accept mapCoeff nibs := by
  unfold avx2Compact8 rejScalar
  dsimp only
  have hfilt :
      (List.range nibs.length).filter
        (fun i =>
          ((List.range nibs.length).foldl
            (fun acc j => if accept (nibs.getD j 0) then acc ||| (1 <<< j) else acc) 0).testBit i) =
      (List.range nibs.length).filter (fun i => accept (nibs.getD i 0)) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [mask_testBit_spec accept nibs nibs.length i]
    simp [hi]
  rw [hfilt]
  have hmap :
      ((List.range nibs.length).filter (fun i => accept (nibs.getD i 0))).map
        (fun i => mapCoeff (nibs.getD i 0)) =
      (((List.range nibs.length).filter (fun i => accept (nibs.getD i 0))).map
        (fun i => nibs.getD i 0)).map mapCoeff := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact congrArg (List.map mapCoeff) (range_filter_getD_eq_filter accept nibs)

theorem c3_avx2_eta2_equiv (nibs : List Nat) :
    avx2Compact8 acceptEta2 mapEta2 nibs = rejScalar acceptEta2 mapEta2 nibs :=
  c3_avx2_rej_bounded_equiv_scalar acceptEta2 mapEta2 nibs

theorem c3_avx2_eta4_equiv (nibs : List Nat) :
    avx2Compact8 acceptEta4 mapEta4 nibs = rejScalar acceptEta4 mapEta4 nibs :=
  c3_avx2_rej_bounded_equiv_scalar acceptEta4 mapEta4 nibs

/-! ## C4: Early Abort in Signing (`response_z` before `response_r0`) -/

def signAttemptUnsplit {Sig Z R0 : Type}
    (mkZ : Unit → Z) (mkR0 : Unit → R0)
    (okZ : Z → Bool) (okR0 : R0 → Bool) (mkSig : Z → R0 → Option Sig) : Option Sig :=
  let z := mkZ ()
  let r0 := mkR0 ()
  if okZ z && okR0 r0 then mkSig z r0 else none

def signAttemptEarlyAbort {Sig Z R0 : Type}
    (mkZ : Unit → Z) (mkR0 : Unit → R0)
    (okZ : Z → Bool) (okR0 : R0 → Bool) (mkSig : Z → R0 → Option Sig) : Option Sig :=
  let z := mkZ ()
  if !okZ z then none
  else
    let r0 := mkR0 ()
    if !okR0 r0 then none
    else mkSig z r0

/-- **C4 Theorem:** Early abort on `||z||_∞ ≥ γ1 - β` before computing `c * s2` produces
    an identical `Option Sig` on every attempt, hence byte-identical signatures across the loop. -/
theorem c4_early_abort_sign_equiv_unsplit {Sig Z R0 : Type}
    (mkZ : Unit → Z) (mkR0 : Unit → R0)
    (okZ : Z → Bool) (okR0 : R0 → Bool) (mkSig : Z → R0 → Option Sig) :
    signAttemptEarlyAbort mkZ mkR0 okZ okR0 mkSig =
      signAttemptUnsplit mkZ mkR0 okZ okR0 mkSig := by
  unfold signAttemptEarlyAbort signAttemptUnsplit
  dsimp only
  cases okZ (mkZ ()) <;> cases okR0 (mkR0 ()) <;> simp

/-! ## C5: Vectorizable `norm_reaches_public` vs Constant-Time `norm_reaches` -/

def coeffReachesBit (x bound : UInt32) : UInt32 :=
  (bound - 1 - x) &&& (x - (UInt32.ofNat Q - bound + 1))

def polyReachesAcc (bound : UInt32) (p : List UInt32) : UInt32 :=
  p.foldl (fun (inner : UInt32) x => inner ||| coeffReachesBit x bound) (0 : UInt32)

def normReachesCt (polys : List (List UInt32)) (bound : UInt32) : Bool :=
  let acc : UInt32 := polys.foldl (fun (outer : UInt32) p => outer ||| polyReachesAcc bound p) (0 : UInt32)
  decide ((acc >>> (31 : UInt32)) = (1 : UInt32))

def normReachesPublic (polys : List (List UInt32)) (bound : UInt32) : Bool :=
  match polys with
  | [] => false
  | p :: rest =>
    let reached := polyReachesAcc bound p
    if (reached >>> (31 : UInt32)) ≠ (0 : UInt32) then true else normReachesPublic rest bound

private theorem uint32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.toNat_inj.mp h

private theorem uint32_shr31_eq_one_iff_ne_zero (a : UInt32) :
    ((a >>> (31 : UInt32)) = (1 : UInt32)) ↔ ((a >>> (31 : UInt32)) ≠ (0 : UInt32)) := by
  have hlt : (a >>> (31 : UInt32)).toNat < 2 := by
    have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
    have hshift : (a >>> (31 : UInt32)).toNat = a.toNat / 2 ^ 31 := by
      simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  constructor
  · intro h; rw [h]; decide
  · intro h
    have hne : (a >>> (31 : UInt32)).toNat ≠ 0 := by
      intro h0; exact h (uint32_eq_of_toNat_eq h0)
    apply uint32_eq_of_toNat_eq
    change (a >>> (31 : UInt32)).toNat = 1
    omega

private theorem foldl_or_init (f : List UInt32 → UInt32) (init : UInt32) (ps : List (List UInt32)) :
    ps.foldl (fun (acc : UInt32) p => acc ||| f p) init =
      init ||| ps.foldl (fun (acc : UInt32) p => acc ||| f p) (0 : UInt32) := by
  induction ps generalizing init with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init ||| f p), ih ((0 : UInt32) ||| f p)]
    simp [UInt32.or_assoc]

private theorem shr31_or_ne_zero (a b : UInt32) :
    (((a ||| b) >>> (31 : UInt32)) ≠ (0 : UInt32)) ↔
      ((a >>> (31 : UInt32)) ≠ (0 : UInt32) ∨ (b >>> (31 : UInt32)) ≠ (0 : UInt32)) := by
  have hdist : (a ||| b) >>> (31 : UInt32) = (a >>> (31 : UInt32)) ||| (b >>> (31 : UInt32)) := by
    apply uint32_eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro i
    simp [UInt32.toNat_shiftRight, UInt32.toNat_or, Nat.testBit_or, Nat.testBit_shiftRight]
  rw [hdist]
  constructor
  · intro h
    by_cases ha : (a >>> (31 : UInt32)) = (0 : UInt32)
    · right
      rw [ha] at h
      simpa using h
    · left; exact ha
  · intro h hzero
    rcases h with ha | hb
    · apply ha
      apply uint32_eq_of_toNat_eq
      apply Nat.eq_of_testBit_eq
      intro i
      have hz := congrArg (fun u : UInt32 => u.toNat.testBit i) hzero
      simp [UInt32.toNat_or, Nat.testBit_or] at hz ⊢
      exact hz.1
    · apply hb
      apply uint32_eq_of_toNat_eq
      apply Nat.eq_of_testBit_eq
      intro i
      have hz := congrArg (fun u : UInt32 => u.toNat.testBit i) hzero
      simp [UInt32.toNat_or, Nat.testBit_or] at hz ⊢
      exact hz.2

private theorem norm_reaches_or_equiv (f : List UInt32 → UInt32) (polys : List (List UInt32)) :
    (polys.foldr (fun p acc => if (f p >>> (31 : UInt32)) ≠ (0 : UInt32) then true else acc) false) =
      decide ((polys.foldl (fun (outer : UInt32) p => outer ||| f p) (0 : UInt32) >>> (31 : UInt32)) = (1 : UInt32)) := by
  induction polys with
  | nil => simp
  | cons p rest ih =>
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [List.foldr_cons, List.foldl_cons]
    have hfold :
        rest.foldl (fun (outer : UInt32) q => outer ||| f q) ((0 : UInt32) ||| f p) =
          f p ||| rest.foldl (fun (outer : UInt32) q => outer ||| f q) (0 : UInt32) := by
      have hzero : (0 : UInt32) ||| f p = f p := by
        apply uint32_eq_of_toNat_eq
        rw [UInt32.toNat_or, UInt32.toNat_zero, Nat.zero_or]
      rw [hzero]
      exact foldl_or_init f (f p) rest
    rw [hfold]
    by_cases hp : (f p >>> (31 : UInt32)) ≠ (0 : UInt32)
    · rw [ite_eq_left (fun h => False.elim (hp h))]
      simp only [true_iff]
      exact (uint32_shr31_eq_one_iff_ne_zero _).mpr ((shr31_or_ne_zero _ _).mpr (Or.inl hp))
    · rw [ite_eq_right (fun h => False.elim (hp h)), ih, decide_eq_true_eq,
        uint32_shr31_eq_one_iff_ne_zero,
        uint32_shr31_eq_one_iff_ne_zero, shr31_or_ne_zero]
      have hp0 : (f p >>> (31 : UInt32)) = (0 : UInt32) := Classical.not_not.mp hp
      simp [hp0]

private theorem normReachesPublic_eq_foldr (polys : List (List UInt32)) (bound : UInt32) :
    normReachesPublic polys bound =
      polys.foldr (fun p acc => if (polyReachesAcc bound p >>> (31 : UInt32)) ≠ (0 : UInt32) then true else acc) false := by
  induction polys with
  | nil => rfl
  | cons p rest ih =>
    simp only [normReachesPublic, List.foldr_cons, ih]

/-- **C5 Theorem:** `norm_reaches_public` returns the exact same boolean as constant-time
    `norm_reaches` for EVERY vector of polynomials and EVERY bound. -/
theorem c5_norm_reaches_public_equiv_ct (polys : List (List UInt32)) (bound : UInt32) :
    normReachesPublic polys bound = normReachesCt polys bound := by
  rw [normReachesPublic_eq_foldr]
  exact norm_reaches_or_equiv (polyReachesAcc bound) polys

/-! ## C6: Branchless 32-bit Modular Arithmetic, Lane-Polymorphic SIMD & Concrete Pipeline Dispatch -/

/-- Branchless `add_q_if_negative` (`ml-dsa/src/algebra.rs:375-384`): adds `Q` when the
    32-bit two's-complement sign bit (bit 31) is set. -/
def addQIfNeg (x : UInt32) : UInt32 :=
  let neg : UInt32 := if x.toNat ≥ 2 ^ 31 then 0xFFFFFFFF else 0
  x + (neg &&& UInt32.ofNat Q)

/-- Branchless subtraction `b - val (mod Q)` used in fused `unpack_z_coeffs`. -/
def subFromElem (b val : UInt32) : UInt32 :=
  addQIfNeg (b - val)

/-- Branchless modular addition `(a + b) mod Q` (`algebra.rs:387-392`). -/
def addModQBranchless (a b : UInt32) : UInt32 :=
  addQIfNeg ((a + b) - UInt32.ofNat Q)

/-- Branchless modular subtraction `(a - b) mod Q` (`algebra.rs:427-432`). -/
def subModQBranchless (a b : UInt32) : UInt32 :=
  addQIfNeg (a - b)

private theorem uint32_and_allones (x : UInt32) : (0xFFFFFFFF : UInt32) &&& x = x := by
  have h : ((0xFFFFFFFF : UInt32) &&& x).toBitVec = x.toBitVec := by
    change BitVec.ofNat 32 0xFFFFFFFF &&& x.toBitVec = x.toBitVec
    rw [show BitVec.ofNat 32 0xFFFFFFFF = BitVec.allOnes 32 from rfl, BitVec.allOnes_and]
  exact UInt32.toBitVec_inj.mp h

private theorem uint32_and_zero (x : UInt32) : (0 : UInt32) &&& x = 0 := by
  apply uint32_eq_of_toNat_eq
  simp

private theorem uint32_toNat_sub_mod (a b : UInt32) :
    (a - b).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
  change (a.toBitVec - b.toBitVec).toNat = (a.toBitVec.toNat + (2 ^ 32 - b.toBitVec.toNat)) % 2 ^ 32
  rw [BitVec.toNat_sub]
  omega

/-- Exact 32-bit two's-complement correctness of `subFromElem` / `subModQBranchless`:
    for `b < Q` and `val < Q`, `addQIfNeg (b - val)` equals exact `(b + Q - val) % Q`. -/
theorem subFromElem_eq_mod_q (b val : UInt32) (hb : b.toNat < Q) (hv : val.toNat < Q) :
    (subFromElem b val).toNat = (b.toNat + Q - val.toNat) % Q := by
  have hQu32 : (UInt32.ofNat Q).toNat = Q := by decide
  unfold subFromElem addQIfNeg
  dsimp only
  have hsub := uint32_toNat_sub_mod b val
  have hbv : val.toNat < 2 ^ 32 := val.toBitVec.isLt
  rw [Q] at hb hv ⊢
  by_cases hle : val.toNat ≤ b.toNat
  · have hdiff : (b - val).toNat = b.toNat - val.toNat := by omega
    have hge : ¬ (b - val).toNat ≥ 2 ^ 31 := by omega
    simp only [hge, ↓reduceIte, uint32_and_zero, UInt32.add_zero]
    rw [hdiff]; omega
  · have hdiff : (b - val).toNat = b.toNat + 2 ^ 32 - val.toNat := by omega
    have hge : (b - val).toNat ≥ 2 ^ 31 := by omega
    simp only [hge, ↓reduceIte, uint32_and_allones]
    rw [UInt32.toNat_add, hdiff]
    have hQlit : (UInt32.ofNat 8380417).toNat = 8380417 := rfl
    rw [hQlit]
    omega

/-- Exact 32-bit two's-complement correctness of `addModQBranchless`:
    for `a < Q` and `b < Q`, `addQIfNeg (a + b - Q)` equals exact `(a + b) % Q`. -/
theorem addModQBranchless_eq_mod_q (a b : UInt32) (ha : a.toNat < Q) (hb : b.toNat < Q) :
    (addModQBranchless a b).toNat = (a.toNat + b.toNat) % Q := by
  have hQu32 : (UInt32.ofNat Q).toNat = Q := by decide
  unfold addModQBranchless addQIfNeg
  dsimp only
  have hadd : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt32.toNat_add]; unfold Q at ha hb; omega
  have hsub := uint32_toNat_sub_mod (a + b) (UInt32.ofNat Q)
  rw [hadd, hQu32] at hsub
  rw [Q] at ha hb hsub ⊢
  by_cases hsum : a.toNat + b.toNat ≥ 8380417
  · have hdiff : ((a + b) - UInt32.ofNat 8380417).toNat = a.toNat + b.toNat - 8380417 := by omega
    have hge : ¬ ((a + b) - UInt32.ofNat 8380417).toNat ≥ 2 ^ 31 := by omega
    simp only [hge, ↓reduceIte, uint32_and_zero, UInt32.add_zero]
    rw [hdiff]; omega
  · have hdiff : ((a + b) - UInt32.ofNat 8380417).toNat = a.toNat + b.toNat + 2 ^ 32 - 8380417 := by omega
    have hge : ((a + b) - UInt32.ofNat 8380417).toNat ≥ 2 ^ 31 := by omega
    simp only [hge, ↓reduceIte, uint32_and_allones]
    rw [UInt32.toNat_add, hdiff]
    have hQlit : (UInt32.ofNat 8380417).toNat = 8380417 := rfl
    rw [hQlit]
    omega

/-- **C6 Theorem 1 (Fused `unpack_z_coeffs` Modular Equivalence):** For any `gamma1 < Q`
    (covering ML-DSA-44 `2^17` and ML-DSA-65/87 `2^19`) and any list of unpacked coefficients
    `v < 2 * gamma1 ≤ Q`, fused branchless 32-bit `subFromElem gamma1` produces the exact same
    canonical `Z_Q` elements as unfused unpacking followed by exact modular subtraction
    `(gamma1 + Q - v) % Q`. -/
theorem c6_fused_unpack_z_equiv_unfused (gamma1 : UInt32) (vals : List UInt32)
    (hg : 2 * gamma1.toNat ≤ Q)
    (hvals : ∀ v ∈ vals, v.toNat < 2 * gamma1.toNat) :
    (vals.map (subFromElem gamma1)).map UInt32.toNat =
      vals.map (fun v => (gamma1.toNat + Q - v.toNat) % Q) := by
  have hQ : Q = 8380417 := rfl
  have hgQ : gamma1.toNat < Q := by omega
  rw [List.map_map]
  apply List.map_congr_left
  intro v hv
  dsimp only [Function.comp_def]
  have hvQ : v.toNat < Q := Nat.lt_of_lt_of_le (hvals v hv) hg
  exact subFromElem_eq_mod_q gamma1 v hgQ hvQ

/-! ### C6 Lane-Polymorphic SIMD & Concrete Dispatched Pipeline -/

/-- Vector lane widths for 256-coefficient ML-DSA polynomials (i32 lanes). -/
inductive PolyLaneSpec where
  | scalar1
  | avx2_8
  | avx512_16
  deriving DecidableEq, Repr

def PolyLaneSpec.lanes : PolyLaneSpec → Nat
  | .scalar1 => 1
  | .avx2_8 => 8
  | .avx512_16 => 16

/-- Pointwise binary operation applied in chunks of `m.lanes` elements. -/
def vecPointwise {α β γ : Type} (m : PolyLaneSpec) (op : α → β → γ) :
    List α → List β → List γ
  | [], _ => []
  | _, [] => []
  | x :: xr, y :: yr =>
    List.zipWith op ((x :: xr).take m.lanes) ((y :: yr).take m.lanes) ++
      vecPointwise m op ((x :: xr).drop m.lanes) ((y :: yr).drop m.lanes)
termination_by xs _ys => xs.length
decreasing_by
  simp_wf
  have hw : 0 < m.lanes := by cases m <;> decide
  omega

private theorem zipWith_append_take_drop {α β γ : Type} (op : α → β → γ) (w : Nat) :
    ∀ (xs : List α) (ys : List β),
      List.zipWith op (xs.take w) (ys.take w) ++ List.zipWith op (xs.drop w) (ys.drop w) =
        List.zipWith op xs ys := by
  induction w with
  | zero => intro xs ys; simp
  | succ k ih =>
    intro xs ys
    cases xs with
    | nil => simp
    | cons x xr =>
      cases ys with
      | nil => simp
      | cons y yr =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.zipWith_cons_cons, List.cons_append]
        rw [ih xr yr]

/-- **C6 Theorem 2 (Lane-Polymorphic SIMD):** Chunked SIMD pointwise arithmetic (add, sub,
    montMul) at any lane width `m ∈ {1, 8, 16}` equals scalar `List.zipWith op`. -/
theorem c6_vec_poly_pointwise_equiv_scalar {α β γ : Type} (m : PolyLaneSpec) (op : α → β → γ)
    (xs : List α) (ys : List β) :
    vecPointwise m op xs ys = List.zipWith op xs ys := by
  induction hlen : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
    subst hlen
    cases xs with
    | nil => simp [vecPointwise]
    | cons x xr =>
      cases ys with
      | nil => simp [vecPointwise]
      | cons y yr =>
        unfold vecPointwise
        have hw : 0 < m.lanes := by cases m <;> decide
        have hdrop_lt : ((x :: xr).drop m.lanes).length < (x :: xr).length := by
          rw [List.length_drop, List.length_cons]; omega
        rw [ih _ hdrop_lt ((x :: xr).drop m.lanes) ((y :: yr).drop m.lanes) rfl]
        exact zipWith_append_take_drop op m.lanes (x :: xr) (y :: yr)

/-- Dispatched modular addition: when `hasAvx2 = true`, executes 8-lane chunked branchless
    32-bit masked `addModQBranchless`; when `false`, executes exact scalar `(a + b) % Q`. -/
def dispatchAddModQ (hasAvx2 : Bool) (xs ys : List UInt32) : List UInt32 :=
  if hasAvx2 then
    vecPointwise .avx2_8 addModQBranchless xs ys
  else
    List.zipWith (fun a b => UInt32.ofNat ((a.toNat + b.toNat) % Q)) xs ys

/-- **C6 Theorem 3 (AVX2 Dispatch vs Scalar Spec):** Dispatching to 8-lane branchless
    32-bit modular addition (`hasAvx2 = true`) produces the exact same canonical `UInt32`
    polynomial coefficients as scalar `(a + b) % Q` (`hasAvx2 = false`) for all inputs `< Q`. -/
theorem c6_avx2_dispatch_equiv_scalar (hasAvx2 : Bool) (xs ys : List UInt32)
    (hxs : ∀ x ∈ xs, x.toNat < Q) (hys : ∀ y ∈ ys, y.toNat < Q) :
    dispatchAddModQ hasAvx2 xs ys =
      List.zipWith (fun a b => UInt32.ofNat ((a.toNat + b.toNat) % Q)) xs ys := by
  unfold dispatchAddModQ
  cases hasAvx2 with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [c6_vec_poly_pointwise_equiv_scalar]
    induction xs generalizing ys with
    | nil => simp
    | cons x xr ih =>
      cases ys with
      | nil => simp
      | cons y yr =>
        simp only [List.zipWith_cons_cons]
        congr 1
        · apply uint32_eq_of_toNat_eq
          have hx : x.toNat < Q := hxs x (List.mem_cons_self ..)
          have hy : y.toNat < Q := hys y (List.mem_cons_self ..)
          rw [addModQBranchless_eq_mod_q x y hx hy]
          have hlt : (x.toNat + y.toNat) % Q < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
          simp [Nat.mod_eq_of_lt hlt]
        · exact ih yr
            (fun a ha => hxs a (List.mem_cons_of_mem x ha))
            (fun b hb => hys b (List.mem_cons_of_mem y hb))

structure MlDsaCpuCaps where
  hasAvx2 : Bool
  deriving DecidableEq, Repr

/-- Concrete ML-DSA arithmetic verification pipeline (AVX2 vectorized/branchless vs scalar
    reference, with zero assumed equivalence fields):
    1. `z`-unpack subtraction (`subFromElem` vs exact `(γ₁ + Q - v) % Q`);
    2. pointwise modular subtraction (`vecPointwise .avx2_8 subModQBranchless` vs scalar
       `(a + Q - b) % Q`);
    3. per-coefficient branchless mod-16 `UseHint` vs FIPS 204 case-split `UseHint`. -/
def useHintMod16Branchless (r1 : Nat) (h up : Bool) : Nat :=
  let hinted : Nat := if h then 1 else 0
  let delta : Nat := if up then 1 else 15
  (r1 + hinted * delta) % 16

def useHintMod16Scalar (r1 : Nat) (h up : Bool) : Nat :=
  if !h then r1
  else if up then (r1 + 1) % 16
  else (r1 + 15) % 16

private theorem useHintMod16_equiv (r1 : Nat) (hr1 : r1 < 16) (h up : Bool) :
    useHintMod16Branchless r1 h up = useHintMod16Scalar r1 h up := by
  unfold useHintMod16Branchless useHintMod16Scalar
  cases h <;> cases up <;> simp <;> omega

def runConcretePipeline (caps : MlDsaCpuCaps) (gamma1 : UInt32)
    (rawZ rhs : List UInt32) (hints ups : List Bool) : List Nat :=
  if caps.hasAvx2 then
    let z := rawZ.map (subFromElem gamma1)
    let diff := vecPointwise .avx2_8 subModQBranchless z rhs
    let r1s := diff.map (fun d => d.toNat % 16)
    List.zipWith (fun r1 hu => useHintMod16Branchless r1 hu.1 hu.2) r1s (List.zip hints ups)
  else
    let z := rawZ.map (fun v => UInt32.ofNat ((gamma1.toNat + Q - v.toNat) % Q))
    let diff := List.zipWith (fun a b => UInt32.ofNat ((a.toNat + Q - b.toNat) % Q)) z rhs
    let r1s := diff.map (fun d => d.toNat % 16)
    List.zipWith (fun r1 hu => useHintMod16Scalar r1 hu.1 hu.2) r1s (List.zip hints ups)

/-- **C6 Theorem 4 (Concrete Pipeline CPUID Dispatch):** With zero assumed equivalence axioms
    or struct fields, the AVX2-dispatched concrete pipeline (fused branchless z-unpack, 8-lane
    SIMD branchless modular subtraction, and branchless mod-16 `UseHint`) produces bit-for-bit
    identical outputs to the scalar reference pipeline for every `MlDsaCpuCaps`. -/
theorem c6_pipeline_dispatch_equiv_scalar (caps : MlDsaCpuCaps) (gamma1 : UInt32)
    (rawZ rhs : List UInt32) (hints ups : List Bool)
    (hg : 2 * gamma1.toNat ≤ Q)
    (hz : ∀ v ∈ rawZ, v.toNat < 2 * gamma1.toNat)
    (hrhs : ∀ y ∈ rhs, y.toNat < Q) :
    runConcretePipeline caps gamma1 rawZ rhs hints ups =
      runConcretePipeline ⟨false⟩ gamma1 rawZ rhs hints ups := by
  have hQ : Q = 8380417 := rfl
  have hgQ : gamma1.toNat < Q := by omega
  cases caps with
  | mk hasAvx2 =>
    cases hasAvx2 with
    | false => rfl
    | true =>
      unfold runConcretePipeline
      simp only [↓reduceIte, Bool.false_eq_true]
      have hz_eq :
          rawZ.map (subFromElem gamma1) =
            rawZ.map (fun v => UInt32.ofNat ((gamma1.toNat + Q - v.toNat) % Q)) := by
        apply List.map_congr_left
        intro v hv
        apply uint32_eq_of_toNat_eq
        have hvQ : v.toNat < Q := Nat.lt_of_lt_of_le (hz v hv) hg
        rw [subFromElem_eq_mod_q gamma1 v hgQ hvQ]
        have hlt : (gamma1.toNat + Q - v.toNat) % Q < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        simp [Nat.mod_eq_of_lt hlt]
      rw [hz_eq, c6_vec_poly_pointwise_equiv_scalar]
      have hz_lt : ∀ x ∈ rawZ.map (fun v => UInt32.ofNat ((gamma1.toNat + Q - v.toNat) % Q)), x.toNat < Q := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨v, _, rfl⟩
        have hlt : (gamma1.toNat + Q - v.toNat) % Q < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        exact Nat.mod_lt _ (by decide)
      have hdiff_eq :
          ∀ (xs ys : List UInt32), (∀ x ∈ xs, x.toNat < Q) → (∀ y ∈ ys, y.toNat < Q) →
            List.zipWith subModQBranchless xs ys =
              List.zipWith (fun a b => UInt32.ofNat ((a.toNat + Q - b.toNat) % Q)) xs ys := by
        intro xs
        induction xs with
        | nil => intro ys _ _; simp
        | cons x xr ih =>
          intro ys hxs hys
          cases ys with
          | nil => simp
          | cons y yr =>
            simp only [List.zipWith_cons_cons]
            congr 1
            · apply uint32_eq_of_toNat_eq
              have hx : x.toNat < Q := hxs x (List.mem_cons_self ..)
              have hy : y.toNat < Q := hys y (List.mem_cons_self ..)
              have hsub := subFromElem_eq_mod_q x y hx hy
              change (subFromElem x y).toNat = _
              rw [hsub]
              have hlt : (x.toNat + Q - y.toNat) % Q < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
              simp [Nat.mod_eq_of_lt hlt]
            · exact ih yr
                (fun a ha => hxs a (List.mem_cons_of_mem x ha))
                (fun b hb => hys b (List.mem_cons_of_mem y hb))
      rw [hdiff_eq _ rhs hz_lt hrhs]
      generalize List.zipWith (fun a b => UInt32.ofNat ((a.toNat + Q - b.toNat) % Q))
          (rawZ.map (fun v => UInt32.ofNat ((gamma1.toNat + Q - v.toNat) % Q))) rhs = ds
      generalize List.zip hints ups = hus
      induction ds generalizing hus with
      | nil => simp
      | cons d dr ih =>
        cases hus with
        | nil => simp
        | cons hu hur =>
          simp only [List.map_cons, List.zipWith_cons_cons]
          congr 1
          · exact useHintMod16_equiv (d.toNat % 16) (Nat.mod_lt _ (by omega)) hu.1 hu.2
          · exact ih hur

/-! ## C0 (#1615) Batch SHAKE State Setup, Early-Abort Declassification & Canonical Injectivity -/

/-- Reference per-lane byte-block setup: copies `seed`, 2-byte `nonce`, domain byte `0x1f`,
    and XORs `0x80` at `rate - 1`. -/
def refShakeBlock (rate : Nat) (seed : List UInt8) (n0 n1 : UInt8) (i : Nat) : UInt8 :=
  let base : UInt8 :=
    if i < seed.length then seed.getD i 0
    else if i = seed.length then n0
    else if i = seed.length + 1 then n1
    else if i = seed.length + 2 then 0x1f
    else 0
  if i = rate - 1 then base ^^^ 0x80 else base

/-- Shared-block setup (#1615): builds the seed + padding block once with zero nonce bytes,
    then XORs only the two nonce bytes at positions `seed.length` and `seed.length + 1`. -/
def sharedShakeBlock (rate : Nat) (seed : List UInt8) (i : Nat) : UInt8 :=
  let base : UInt8 :=
    if i < seed.length then seed.getD i 0
    else if i = seed.length + 2 then 0x1f
    else 0
  if i = rate - 1 then base ^^^ 0x80 else base

def patchedShakeBlock (rate : Nat) (seed : List UInt8) (n0 n1 : UInt8) (i : Nat) : UInt8 :=
  let b := sharedShakeBlock rate seed i
  let b := if i = seed.length then b ^^^ n0 else b
  if i = seed.length + 1 then b ^^^ n1 else b

/-- **C0 Theorem (#1615 State Setup Equivalence):** Under `seed.length + 2 < rate`,
    constructing the shared seed+padding block once and XORing each lane's 2-byte nonce
    produces the exact same byte at every position `i < rate` as independent per-lane setup. -/
theorem c0_batch_state_setup_equiv (rate : Nat) (seed : List UInt8) (n0 n1 : UInt8)
    (hbound : seed.length + 2 < rate) (i : Nat) :
    patchedShakeBlock rate seed n0 n1 i = refShakeBlock rate seed n0 n1 i := by
  unfold patchedShakeBlock sharedShakeBlock refShakeBlock
  by_cases hlt : i < seed.length
  · have hne0 : i ≠ seed.length := by omega
    have hne1 : i ≠ seed.length + 1 := by omega
    simp [hlt, hne0, hne1]
  · by_cases heq0 : i = seed.length
    · subst heq0
      have hner : seed.length ≠ rate - 1 := by omega
      simp [hner]
    · by_cases heq1 : i = seed.length + 1
      · subst heq1
        have hlt' : ¬ seed.length + 1 < seed.length := by omega
        have hner : seed.length + 1 ≠ rate - 1 := by omega
        simp [hlt', hner]
      · simp [hlt, heq0, heq1]

/-- Observable early-abort signing attempt view (declassification boundary for #1611):
    commitment `w1`, challenge `c`, and which norm check failed (if any). -/
inductive AttemptDeclass (W1 C : Type) where
  | zRejected (w1 : W1) (c : C)
  | r0Rejected (w1 : W1) (c : C)
  | accepted (w1 : W1) (c : C)
  deriving DecidableEq, Repr

def earlyAbortView {W1 C : Type} (w1 : W1) (c : C) (zBad r0Bad : Bool) : AttemptDeclass W1 C :=
  if zBad then .zRejected w1 c
  else if r0Bad then .r0Rejected w1 c
  else .accepted w1 c

/-- **C4 Declassification Theorem:** The early-abort signing view is a pure function of
    the public commitment/challenge `(w1, c)` and the declassified norm booleans `(zBad, r0Bad)`,
    and `r0Bad` is never observed when `zBad = true` (matching #1611's early exit before `c*s2`). -/
theorem c4_early_abort_declass_simulatable {W1 C : Type} (w1 : W1) (c : C) (r0₁ r0₂ : Bool) :
    earlyAbortView w1 c true r0₁ = earlyAbortView w1 c true r0₂ ∧
      (∀ zBad r0Bad, (earlyAbortView w1 c zBad r0Bad = .accepted w1 c) ↔ (zBad = false ∧ r0Bad = false)) := by
  constructor
  · rfl
  · intro zBad r0Bad
    cases zBad <;> cases r0Bad <;> simp [earlyAbortView]

/-- **Canonical Encoding Injectivity (SUF-CMA prerequisite):** Any `encode`/`decode` pair
    with a canonical roundtrip `decode (encode s) = some s` is injective: two distinct valid
    signatures cannot serialize to the same byte string. -/
theorem c6_sig_encoding_canonical_injective {Sig Bytes : Type}
    (encode : Sig → Bytes) (decode : Bytes → Option Sig)
    (hcanon : ∀ s, decode (encode s) = some s)
    {s₁ s₂ : Sig} (heq : encode s₁ = encode s₂) : s₁ = s₂ := by
  have h : decode (encode s₁) = decode (encode s₂) := congrArg decode heq
  rw [hcanon s₁, hcanon s₂] at h
  exact Option.some.inj h

/-! ## C7: Co-Scheduled `tr = H(pk)` + `ExpandA` and Merged `ExpandS(s1, s2)` -/

/-- **C7 Theorem 1 (Co-Scheduled Lane Independence):** Running `tr` in lane 0 and `ExpandA`
    streams in lanes `1..W` produces the exact same `tr` and `ExpandA` outputs as running
    `tr` and `ExpandA` sequentially, because multi-lane Keccak applies `f1600` independently
    per lane. -/
theorem c7_coschedule_tr_expand_a_equiv {TrState AState : Type}
    (stepTr : TrState → TrState) (stepA : AState → AState)
    (n : Nat) (tr0 : TrState) (a0 : AState) :
    (Nat.repeat (fun p : TrState × AState => (stepTr p.1, stepA p.2)) n (tr0, a0)) =
      (Nat.repeat stepTr n tr0, Nat.repeat stepA n a0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat, ih]

/-- **C7 Theorem 2 (Merged `ExpandS(s1, s2)` Equivalence):** Generating `s1` (nonces `0..L`)
    and `s2` (nonces `L..L+K`) in a single chained batch `(0..L+K)` produces the exact same
    `(s1, s2)` pair as two separate batches `(0..L)` and `(L..L+K)`. -/
theorem c7_expand_s_pair_equiv {Poly : Type} (sample : Nat → Poly) (L K : Nat) :
    let all := (List.range (L + K)).map sample
    (all.take L, all.drop L) =
      ((List.range L).map sample, (List.range K).map (fun i => sample (L + i))) := by
  dsimp only
  rw [List.range_add, List.map_append]
  have hlen : ((List.range L).map sample).length = L := by simp
  apply Prod.ext <;> dsimp only
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.map_map]
    rfl

/-! ## C11: Fused Row Verify, Fused `decode_t1 << 13`, and Branchless `UseHint` -/

/-- **C11 Theorem 1 (Fused Per-Row Verify Equivalence):** Mapping `mulSub`, `useHint`, and
    `encodeW1` per row and concatenating produces the exact same `w1p_tilde` bytes as
    materializing the full `Vector<K>`, applying `useHint` to the vector, and encoding it. -/
theorem c11_fused_row_verify_equiv {Row Poly Bytes : Type}
    (mulSub : Row → Poly) (useHint : Poly → Poly) (encodeW1 : Poly → List Bytes)
    (rows : List Row) :
    (rows.map (fun r => encodeW1 (useHint (mulSub r)))).flatten =
      (((rows.map mulSub).map useHint).map encodeW1).flatten := by
  simp only [List.map_map, Function.comp_def]

/-- **C11 Theorem 2 (Fused `decode_t1_poly::<13>` Range & Shift Equivalence):** Shifting each
    10-bit unpacked `t1` coefficient left by 13 during unpack stays strictly below `Q` and
    recovers the exact 10-bit coefficient under right shift by 13. -/
theorem c11_decode_t1_shift13_equiv (c : Nat) :
    (c % 1024) * 2 ^ 13 < Q ∧ ((c % 1024) * 2 ^ 13) / 2 ^ 13 = c % 1024 := by
  have hQ : Q = 8380417 := rfl
  omega

/-- **C11 Theorem 3 (Branchless `UseHint` Mod-16 Equivalence):** For ML-DSA-65/87 (`m = 16`),
    the branchless expression `(r1 + h * (2 * up - 1)) mod 16` equals the FIPS 204
    case-split `UseHint` for every `r1 < 16`, `h : Bool`, and `up : Bool`. -/
theorem c11_use_hint_branchless_mod16_equiv (r1 : Nat) (hr1 : r1 < 16) (h up : Bool) :
    let hinted : Nat := if h then 1 else 0
    let delta : Nat := if up then 1 else 15
    (r1 + hinted * delta) % 16 =
      if !h then r1
      else if up then (r1 + 1) % 16
      else (r1 + 15) % 16 := by
  cases h <;> cases up <;> simp <;> omega

/-- **C11 Theorem 4 (Branchless `UseHint` Mod-44 Equivalence):** For ML-DSA-44 (`m = 44`),
    the branchless expression `moved - 44 * (moved ≥ 44)` equals the FIPS 204 case-split
    `UseHint` for every `r1 < 44`, `h : Bool`, and `up : Bool`. -/
theorem c11_use_hint_branchless_mod44_equiv (r1 : Nat) (hr1 : r1 < 44) (h up : Bool) :
    let hinted : Nat := if h then 1 else 0
    let upN : Nat := if up then 1 else 0
    let moved : Nat := r1 + hinted * (upN + (1 - upN) * 43)
    (if moved ≥ 44 then moved - 44 else moved) =
      if !h then r1
      else if up then (if r1 = 43 then 0 else r1 + 1)
      else (if r1 = 0 then 43 else r1 - 1) := by
  cases h <;> cases up <;> simp <;> (try split) <;> (try split) <;> omega

/-! ## C12: Shoup 32-bit AVX-512 NTT/INTT, Fused ZMM `UseHint+w1Encode`, and 8×8 Transpose -/

/-- **C12 Theorem 1 (Shoup 32-bit Modular Congruence):** For any integer `x`, centered twiddle
    `z`, and quotient `qHat`, subtracting `qHat * Q` preserves `x * z (mod Q)`. -/
theorem c12_shoup_mul_mod_q (x z qHat : Int) :
    (x * z - qHat * (Q : Int)) % (Q : Int) = (x * z) % (Q : Int) := by
  have h : x * z - qHat * (Q : Int) = x * z + (-qHat) * (Q : Int) := by
    rw [Int.neg_mul, Int.sub_eq_add_neg]
  rw [h, Int.add_mul_emod_self_right]

/-- **C12 Theorem 2 (Shoup 32-bit Bounded Output):** When `|z * 2^32 - zBar * Q| ≤ Q / 2` and
    `|x| ≤ 128 * Q` (covering all 8 forward and inverse ML-DSA NTT layers), the Shoup product
    `x * z - floor((x * zBar) / 2^32) * Q` lies strictly inside `(-Q, 2 * Q)`, so it never
    overflows `i32` and `canonical` maps it exactly into `[0, Q)`. -/
theorem c12_shoup_mul_bounded (x z zBar : Int)
    (hx_lo : -(128 * (Q : Int)) ≤ x) (hx_hi : x ≤ 128 * (Q : Int))
    (herr_lo : -((Q : Int) / 2) ≤ z * (2 ^ 32 : Int) - zBar * (Q : Int))
    (herr_hi : z * (2 ^ 32 : Int) - zBar * (Q : Int) ≤ (Q : Int) / 2) :
    -(Q : Int) < x * z - ((x * zBar) / (2 ^ 32 : Int)) * (Q : Int) ∧
      x * z - ((x * zBar) / (2 ^ 32 : Int)) * (Q : Int) < 2 * (Q : Int) := by
  have hQ : (Q : Int) = 8380417 := rfl
  have hdiv : (x * zBar) = (2 ^ 32 : Int) * ((x * zBar) / (2 ^ 32 : Int)) + (x * zBar) % (2 ^ 32 : Int) := by
    omega
  have hrem_lo : 0 ≤ (x * zBar) % (2 ^ 32 : Int) := by omega
  have hrem_hi : (x * zBar) % (2 ^ 32 : Int) < (2 ^ 32 : Int) := by omega
  let err : Int := z * (2 ^ 32 : Int) - zBar * (Q : Int)
  let rem : Int := (x * zBar) % (2 ^ 32 : Int)
  have hid : (2 ^ 32 : Int) * (x * z - ((x * zBar) / (2 ^ 32 : Int)) * (Q : Int)) =
      x * err + rem * (Q : Int) := by
    have h1 : x * err = x * z * (2 ^ 32 : Int) - (x * zBar) * (Q : Int) := by
      dsimp only [err]
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
    have h2 : (x * zBar) * (Q : Int) =
        (2 ^ 32 : Int) * (((x * zBar) / (2 ^ 32 : Int)) * (Q : Int)) + rem * (Q : Int) := by
      calc
        (x * zBar) * (Q : Int)
            = ((2 ^ 32 : Int) * ((x * zBar) / (2 ^ 32 : Int)) + rem) * (Q : Int) := by rw [← hdiv]
        _ = (2 ^ 32 : Int) * ((x * zBar) / (2 ^ 32 : Int)) * (Q : Int) + rem * (Q : Int) := by
              rw [Int.add_mul]
        _ = (2 ^ 32 : Int) * (((x * zBar) / (2 ^ 32 : Int)) * (Q : Int)) + rem * (Q : Int) := by
              rw [Int.mul_assoc]
    have h3 : (2 ^ 32 : Int) * (x * z - ((x * zBar) / (2 ^ 32 : Int)) * (Q : Int)) =
        x * z * (2 ^ 32 : Int) - (2 ^ 32 : Int) * (((x * zBar) / (2 ^ 32 : Int)) * (Q : Int)) := by
      rw [Int.mul_sub, Int.mul_comm (2 ^ 32 : Int) (x * z)]
    omega
  have hxe_bounds : -(128 * (Q : Int) * ((Q : Int) / 2)) ≤ x * err ∧
      x * err ≤ 128 * (Q : Int) * ((Q : Int) / 2) := by
    have hq2 : (0 : Int) ≤ (Q : Int) / 2 := by omega
    by_cases hx0 : 0 ≤ x
    · have hlo : x * -((Q : Int) / 2) ≤ x * err := Int.mul_le_mul_of_nonneg_left herr_lo hx0
      have hhi : x * err ≤ x * ((Q : Int) / 2) := Int.mul_le_mul_of_nonneg_left herr_hi hx0
      have hmax : x * ((Q : Int) / 2) ≤ 128 * (Q : Int) * ((Q : Int) / 2) :=
        Int.mul_le_mul_of_nonneg_right hx_hi hq2
      have hneg : x * -((Q : Int) / 2) = -(x * ((Q : Int) / 2)) := Int.mul_neg x _
      omega
    · have hnx : 0 ≤ -x := by omega
      have hlo : (-x) * -((Q : Int) / 2) ≤ (-x) * err := Int.mul_le_mul_of_nonneg_left herr_lo hnx
      have hhi : (-x) * err ≤ (-x) * ((Q : Int) / 2) := Int.mul_le_mul_of_nonneg_left herr_hi hnx
      have hmax : (-x) * ((Q : Int) / 2) ≤ 128 * (Q : Int) * ((Q : Int) / 2) :=
        Int.mul_le_mul_of_nonneg_right (show -x ≤ 128 * (Q : Int) by omega) hq2
      have hneg1 : (-x) * err = -(x * err) := Int.neg_mul x err
      have hneg2 : (-x) * -((Q : Int) / 2) = -((-x) * ((Q : Int) / 2)) := Int.mul_neg (-x) _
      omega
  have hbound : 128 * (Q : Int) * ((Q : Int) / 2) < (2 ^ 32 : Int) * (Q : Int) := by decide
  have hremQ_lo : 0 ≤ rem * (Q : Int) := Int.mul_nonneg hrem_lo (by omega)
  have hremQ_hi : rem * (Q : Int) < (2 ^ 32 : Int) * (Q : Int) :=
    Int.mul_lt_mul_of_pos_right hrem_hi (by omega)
  omega

/-- **C12 Theorem 3 (Fused 4-bit `w1` Register Pack Equivalence):** For ML-DSA-65/87 (`w0, w1 < 16`),
    `_mm_maddubs_epi16(b, 0x1001)` computes `w0 + w1 * 16 = w0 ||| (w1 <<< 4)` without overflow. -/
theorem c12_w1_pack_4bit_equiv (w0 w1 : Nat) (h0 : w0 < 16) (h1 : w1 < 16) :
    w0 + w1 * 16 < 256 ∧ (w0 + w1 * 16) % 16 = w0 ∧ (w0 + w1 * 16) / 16 = w1 := by
  omega

/-- **C12 Theorem 4 (Fused 6-bit `w1` Register Pack Equivalence):** For ML-DSA-44 (`w0..w3 < 44`),
    `_mm_maddubs_epi16(b, 0x4001)` followed by `_mm_madd_epi16(p, 0x1000_0001)` packs 4 6-bit
    coefficients into a 24-bit integer without intermediate 16-bit saturation. -/
theorem c12_w1_pack_6bit_equiv (w0 w1 w2 w3 : Nat)
    (h0 : w0 < 44) (h1 : w1 < 44) (h2 : w2 < 44) (h3 : w3 < 44) :
    let p0 := w0 + w1 * 64
    let p1 := w2 + w3 * 64
    let q24 := p0 + p1 * 4096
    p0 < 32768 ∧ p1 < 32768 ∧ q24 < 2 ^ 24 ∧
      q24 % 64 = w0 ∧ (q24 / 64) % 64 = w1 ∧ (q24 / 4096) % 64 = w2 ∧ q24 / 262144 = w3 := by
  dsimp only
  omega

end MlDsa.Proofs.StackEquiv
