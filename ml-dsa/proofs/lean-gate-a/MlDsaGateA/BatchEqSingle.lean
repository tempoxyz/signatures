import MlDsaGateA.Params

/-!
# Gate A — Batch Verification Equivalence (batch_eq_single)

Orchestration model of ml-dsa/src/verifying/batch.rs (verify_encoded_batch, verify_chunk,
chunking, lane fallback, and the rho-deduplication map dedup_src / rhos_raw).

Abstraction boundary: the lane-sliced `ParShake256` sponge, `sample_in_ball_batch`, and the
AVX-512 fused `reduce_row` are NOT modeled at the instruction level. `ParShake256` is modeled
by `parSponge`, whose per-lane result is proved equal to the serial sponge over the same
abstract `absorbBlock` / `squeeze` (`parSponge_lane_eq`); `sample_in_ball_batch` and the
fused `reduce_row` are abstract `BatchPrimitives` fields that the model assumes compute the
same values as their scalar counterparts used by `verifyEncodedSingle`.

Covers:
- Arbitrary batch length N (0, 1, 2, ..., arbitrary N) and arbitrary lane width W > 0
- Duplicate keys and rho-deduplication / key-grouping (covered unconditionally)
- Raw-byte items whose public-key or signature bytes fail to decode. Undecodable
  (wrong-length) public keys are a property of this raw-byte `BatchItem` model, which takes
  arbitrary `List UInt8`: the Rust API `VerifyingKey::verify_encoded_batch` takes fixed-size
  `EncodedVerifyingKey<P>` arrays, so a typed caller cannot supply a public key that fails
  to decode. Non-canonical signatures remain reachable through `EncodedSignature<P>`.
- Mixed valid/invalid lanes, equal vs unequal message lengths, and oversized contexts
-/

namespace MlDsaGateA.BatchEqSingle

/-- One encoded batch verification item: raw public key bytes, message bytes, signature bytes. -/
structure BatchItem where
  pkBytes : List UInt8
  msg : List UInt8
  sigBytes : List UInt8
  deriving DecidableEq, Repr

/-- Decoded public key split into public seed rho and high-bits representation t1. -/
structure DecodedPk (T1 : Type) where
  rho : List UInt8
  t1 : T1
  deriving DecidableEq

/-- Decoded signature components (c_tilde, z, h). -/
structure DecodedSig (Z H : Type) where
  cTilde : List UInt8
  z : Z
  h : H
  deriving DecidableEq

/-- Single-lane SHAKE256 sponge absorbing a list of rate-sized blocks and squeezing. -/
def serialSponge {St Out : Type} (init : St) (absorbBlock : St → List UInt8 → St)
    (squeeze : St → Out) (blocks : List (List UInt8)) : Out :=
  squeeze (blocks.foldl absorbBlock init)

/-- W-lane lane-sliced ParShake256 (batch.rs:22-121) absorbing numSteps blocks across W lanes
    in lockstep via lane-wise Keccak-f1600 permutation. -/
def parSponge {St Out : Type} (W : Nat) (init : St) (absorbBlock : St → List UInt8 → St)
    (squeeze : St → Out) (numSteps : Nat) (laneBlock : Nat → Nat → List UInt8) : Nat → Out :=
  let rec step : Nat → (Nat → St) → (Nat → St)
    | 0, st => st
    | k + 1, st =>
      let prev := step k st
      fun lane => if lane < W then absorbBlock (prev lane) (laneBlock lane k) else prev lane
  fun lane => squeeze (step numSteps (fun _ => init) lane)

theorem parSponge_step_eq {St : Type} (W : Nat) (init : St) (absorbBlock : St → List UInt8 → St)
    (laneBlock : Nat → Nat → List UInt8) (numSteps : Nat) (lane : Nat) (hl : lane < W) :
    parSponge.step W absorbBlock laneBlock numSteps (fun _ => init) lane =
    ((List.range numSteps).map (laneBlock lane)).foldl absorbBlock init := by
  induction numSteps with
  | zero => rfl
  | succ k ih =>
    simp only [parSponge.step, hl, ↓reduceIte, ih, List.range_succ, List.map_append,
      List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem parSponge_lane_eq {St Out : Type} (W : Nat) (init : St) (absorbBlock : St → List UInt8 → St)
    (squeeze : St → Out) (numSteps : Nat) (laneBlock : Nat → Nat → List UInt8)
    (lane : Nat) (hl : lane < W) :
    parSponge W init absorbBlock squeeze numSteps laneBlock lane =
    serialSponge init absorbBlock squeeze ((List.range numSteps).map (laneBlock lane)) := by
  unfold parSponge serialSponge
  rw [parSponge_step_eq W init absorbBlock laneBlock numSteps lane hl]

theorem map_range_getD_eq {α : Type} (xs : List α) (d : α) :
    (List.range xs.length).map (fun k => xs.getD k d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-- Cryptographic primitives and block-framing parameters for ML-DSA verification. -/
structure BatchPrimitives (T1 Z H C ZHat CHat ARow St : Type) where
  numRows : Nat
  decodePk : List UInt8 → Option (DecodedPk T1)
  decodeSig : List UInt8 → Option (DecodedSig Z H)
  -- Fixed-length sponge block framers (modeling SHAKE256 rate-136 absorption + 0x1f..0x80 pad)
  pkBlocksLen : Nat
  pkBlocks : List UInt8 → List (List UInt8)
  pkBlocks_len : ∀ pk, (decodePk pk).isSome = true → (pkBlocks pk).length = pkBlocksLen
  muBlocksLen : Nat → Nat → Nat
  muBlocks : List UInt8 → List UInt8 → List UInt8 → List (List UInt8)
  muBlocks_len : ∀ tr ctx msg, (muBlocks tr ctx msg).length = muBlocksLen ctx.length msg.length
  cTildeBlocksLen : Nat
  cTildeBlocks : List UInt8 → List (List UInt8)
  cTildeBlocks_len : ∀ sigBytes s, decodeSig sigBytes = some s → (cTildeBlocks s.cTilde).length = cTildeBlocksLen
  commitBlocksLen : Nat
  commitBlocks : List UInt8 → List (List UInt8) → List (List UInt8)
  commitBlocks_len : ∀ mu w1Rows, w1Rows.length = numRows →
    (commitBlocks mu w1Rows).length = commitBlocksLen
  -- SHAKE256 sponge core & squeeze projections
  spongeInit : St
  absorbPerm : St → List UInt8 → St
  squeezeTr : St → List UInt8
  squeezeMu : St → List UInt8
  squeezeBall : St → C
  squeezeCommit : St → List UInt8
  -- Algebraic verification primitives
  nttZ : Z → ZHat
  nttC : C → CHat
  expandARow : List UInt8 → Nat → ARow
  reduceRow : ARow → ZHat → CHat → T1 → H → Nat → List UInt8
  -- Default dummy values for inactive lanes (never read for active lanes)
  defaultRow : ARow
  defaultW1Row : List UInt8

namespace BatchPrimitives

variable {T1 Z H C ZHat CHat ARow St : Type}

/-- Single-item verification of a decoded (pk, sig) pair (ml-dsa/src/verifying.rs). -/
def verifyDecoded (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (pkBytes : List UInt8) (pk : DecodedPk T1) (msg ctx : List UInt8)
    (sig : DecodedSig Z H) : Bool :=
  let tr := serialSponge prims.spongeInit prims.absorbPerm prims.squeezeTr (prims.pkBlocks pkBytes)
  let mu := serialSponge prims.spongeInit prims.absorbPerm prims.squeezeMu (prims.muBlocks tr ctx msg)
  let c := serialSponge prims.spongeInit prims.absorbPerm prims.squeezeBall (prims.cTildeBlocks sig.cTilde)
  let zHat := prims.nttZ sig.z
  let cHat := prims.nttC c
  let w1Rows := (List.range prims.numRows).map (fun r =>
    let aRow := prims.expandARow pk.rho r
    prims.reduceRow aRow zHat cHat pk.t1 sig.h r)
  let cpTilde := serialSponge prims.spongeInit prims.absorbPerm prims.squeezeCommit
    (prims.commitBlocks mu w1Rows)
  decide (sig.cTilde = cpTilde)

/-- Single-item encoded verification (verify_one_encoded, batch.rs:123-134 + ctx check + pk decode). -/
def verifyEncodedSingle (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (item : BatchItem) (ctx : List UInt8) : Bool :=
  if ctx.length > 255 then false
  else
    match prims.decodePk item.pkBytes, prims.decodeSig item.sigBytes with
    | some pk, some sig => verifyDecoded prims item.pkBytes pk item.msg ctx sig
    | _, _ => false

/-! ## Section 1: Dedup Map Construction (batch.rs:400-427) -/

/-- Find the first earlier owner < lane sharing the same rho (batch.rs:414-423). -/
def findDedupOwner (rhosCur : List (Option (List UInt8))) (dedupSrc : List Nat)
    (rho : List UInt8) (lane : Nat) : Option Nat :=
  (List.range lane).find? (fun earlier =>
    decide (rhosCur.getD earlier none = some rho) &&
    decide (dedupSrc.getD earlier earlier = earlier))

/-- One iteration of the dedup loop at index lane (batch.rs:412-425). -/
def dedupStep (st : List Nat × List (Option (List UInt8))) (lane : Nat) :
    List Nat × List (Option (List UInt8)) :=
  let (dedupSrc, rhosCur) := st
  match rhosCur.getD lane none with
  | none => (dedupSrc, rhosCur)
  | some rho =>
    match findDedupOwner rhosCur dedupSrc rho lane with
    | none => (dedupSrc, rhosCur)
    | some earlier => (dedupSrc.set lane earlier, rhosCur.set lane none)

/-- Orchestration model of batch.rs:402-427 dedup_src and rhos_raw construction. -/
def buildDedup (rhosInit : List (Option (List UInt8))) :
    List Nat × List (Option (List UInt8)) :=
  let n := rhosInit.length
  (List.range n).foldl dedupStep (List.range n, rhosInit)

/-- Loop invariant for buildDedup after processing lanes 0 .. m - 1. -/
def DedupInv (rhosInit : List (Option (List UInt8))) (m : Nat)
    (st : List Nat × List (Option (List UInt8))) : Prop :=
  let (dedupSrc, rhosCur) := st
  dedupSrc.length = rhosInit.length ∧
  rhosCur.length = rhosInit.length ∧
  (∀ j, m ≤ j → j < rhosInit.length →
    dedupSrc.getD j j = j ∧ rhosCur.getD j none = rhosInit.getD j none) ∧
  (∀ j, j < m → j < rhosInit.length →
    match rhosInit.getD j none with
    | none => dedupSrc.getD j j = j ∧ rhosCur.getD j none = none
    | some rho =>
      let src := dedupSrc.getD j j
      src ≤ j ∧ dedupSrc.getD src src = src ∧ rhosCur.getD src none = some rho)

theorem list_getD_set_eq {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD, List.getElem?_set_self hi]

theorem list_getD_set_ne {α : Type} (xs : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD, List.getElem?_set_ne hne]

theorem list_getD_range (n i d : Nat) (hi : i < n) :
    (List.range n).getD i d = i := by
  simp [List.getD, List.getElem?_range hi]

theorem list_find?_eq_some_prop {α : Type} (p : α → Bool) (xs : List α) (a : α)
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    simp only [List.find?] at h
    cases hx : p x with
    | true =>
      simp only [hx, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., hx⟩
    | false =>
      simp only [hx] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hmem, hp⟩

theorem findDedupOwner_some {rhosCur : List (Option (List UInt8))} {dedupSrc : List Nat}
    {rho : List UInt8} {lane earlier : Nat}
    (h : findDedupOwner rhosCur dedupSrc rho lane = some earlier) :
    earlier < lane ∧ rhosCur.getD earlier none = some rho ∧
    dedupSrc.getD earlier earlier = earlier := by
  unfold findDedupOwner at h
  obtain ⟨hmem, hpred⟩ := list_find?_eq_some_prop _ (List.range lane) earlier h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact ⟨List.mem_range.mp hmem, hpred.1, hpred.2⟩

theorem buildDedup_foldl_inv (rhosInit : List (Option (List UInt8))) (m : Nat)
    (hm : m ≤ rhosInit.length) :
    DedupInv rhosInit m ((List.range m).foldl dedupStep (List.range rhosInit.length, rhosInit)) := by
  induction m with
  | zero =>
    unfold DedupInv
    simp only [List.range_zero, List.foldl_nil, List.length_range]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro j _ hj
      exact ⟨list_getD_range rhosInit.length j j hj, trivial⟩
    · intro j hj
      omega
  | succ m ih =>
    have hinv := ih (Nat.le_of_succ_le hm)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hst : (List.range m).foldl dedupStep (List.range rhosInit.length, rhosInit) = st at hinv ⊢
    rcases st with ⟨dedupSrc, rhosCur⟩
    rcases hinv with ⟨hdlen, hrlen, htail, hhead⟩
    have hm_lt : m < rhosInit.length := hm
    obtain ⟨hdm, hrm⟩ := htail m (Nat.le_refl m) hm_lt
    unfold dedupStep DedupInv
    dsimp only
    cases hrho : rhosCur.getD m none with
    | none =>
      dsimp only
      refine ⟨hdlen, hrlen, ?_, ?_⟩
      · intro j hj1 hj2
        exact htail j (Nat.le_of_succ_le hj1) hj2
      · intro j hj1 hj2
        by_cases hjm : j < m
        · exact hhead j hjm hj2
        · have hjeq : j = m := by omega
          subst hjeq
          have hinit_none : rhosInit.getD j none = none := by rw [← hrm, hrho]
          rw [hinit_none]
          exact ⟨hdm, hrho⟩
    | some rho =>
      dsimp only
      cases hfind : findDedupOwner rhosCur dedupSrc rho m with
      | none =>
        dsimp only
        refine ⟨hdlen, hrlen, ?_, ?_⟩
        · intro j hj1 hj2
          exact htail j (Nat.le_of_succ_le hj1) hj2
        · intro j hj1 hj2
          by_cases hjm : j < m
          · exact hhead j hjm hj2
          · have hjeq : j = m := by omega
            subst hjeq
            have hinit_some : rhosInit.getD j none = some rho := by rw [← hrm, hrho]
            rw [hinit_some]
            dsimp only
            rw [hdm]
            exact ⟨Nat.le_refl j, hdm, hrho⟩
      | some earlier =>
        dsimp only
        obtain ⟨he_lt, he_rho, he_self⟩ := findDedupOwner_some hfind
        refine ⟨by simp [hdlen], by simp [hrlen], ?_, ?_⟩
        · intro j hj1 hj2
          have hne : m ≠ j := by omega
          rw [list_getD_set_ne _ m j _ _ hne, list_getD_set_ne _ m j _ _ hne]
          exact htail j (Nat.le_of_succ_le hj1) hj2
        · intro j hj1 hj2
          by_cases hjm : j < m
          · have hne : m ≠ j := by omega
            have hj_inv := hhead j hjm hj2
            cases hinit : rhosInit.getD j none with
            | none =>
              rw [hinit] at hj_inv
              dsimp only at hj_inv ⊢
              rw [list_getD_set_ne _ m j _ _ hne, list_getD_set_ne _ m j _ _ hne]
              exact hj_inv
            | some rhoj =>
              rw [hinit] at hj_inv
              rcases hj_inv with ⟨hsrc_le, hsrc_self, hsrc_rho⟩
              have hsrc_ne : m ≠ dedupSrc.getD j j := by omega
              dsimp only
              rw [list_getD_set_ne _ m j _ _ hne,
                  list_getD_set_ne _ m (dedupSrc.getD j j) _ _ hsrc_ne,
                  list_getD_set_ne _ m (dedupSrc.getD j j) _ _ hsrc_ne]
              exact ⟨hsrc_le, hsrc_self, hsrc_rho⟩
          · have hjeq : j = m := by omega
            subst hjeq
            have hinit_some : rhosInit.getD j none = some rho := by rw [← hrm, hrho]
            rw [hinit_some]
            dsimp only
            have hj_d : j < dedupSrc.length := by rw [hdlen]; exact hm_lt
            have hne_e : j ≠ earlier := by omega
            rw [list_getD_set_eq dedupSrc j earlier j hj_d,
                list_getD_set_ne dedupSrc j earlier earlier earlier hne_e,
                list_getD_set_ne rhosCur j earlier none none hne_e]
            exact ⟨Nat.le_of_lt he_lt, he_self, he_rho⟩

/-- Key soundness theorem for buildDedup: every active lane maps to a deduplication owner
    whose slot in rhosDedup holds the exact same rho. -/
theorem buildDedup_active_sound (rhosInit : List (Option (List UInt8)))
    (lane : Nat) (hl : lane < rhosInit.length) (rho : List UInt8)
    (hact : rhosInit.getD lane none = some rho) :
    let res := buildDedup rhosInit
    let src := res.1.getD lane lane
    src ≤ lane ∧ src < rhosInit.length ∧ res.2.getD src none = some rho := by
  have hinv := buildDedup_foldl_inv rhosInit rhosInit.length (Nat.le_refl _)
  unfold buildDedup
  rcases hinv with ⟨_, _, _, hhead⟩
  have hj := hhead lane hl hl
  rw [hact] at hj
  rcases hj with ⟨h1, _, h3⟩
  exact ⟨h1, Nat.lt_of_le_of_lt h1 hl, h3⟩

/-! ## Section 2: verify_chunk and verify_encoded_batch Orchestration Model (batch.rs:200-616) -/

/-- Row-streamed multi-rho ExpandA over deduplicated rhos (expand_a_multi_rho_rows, batch.rs:458). -/
def expandAMultiRhoRow (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (rhosDedup : List (Option (List UInt8))) (r : Nat) (owner : Nat) : ARow :=
  match rhosDedup.getD owner none with
  | some rho => prims.expandARow rho r
  | none => prims.defaultRow

/-- Multi-lane parallel body of verify_chunk when active_count >= 2 (batch.rs:241-571). -/
def verifyChunkPar (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (chunk : List BatchItem) (ctx : List UInt8)
    (decoded : List (Option (DecodedPk T1 × DecodedSig Z H))) : List Bool :=
  let n := chunk.length
  let fallbackLane := ((List.range n).find? (fun l => (decoded.getD l none).isSome)).getD 0
  let fallbackItem := chunk.getD fallbackLane ⟨[], [], []⟩
  -- Step 2: Parallel tr = ParShake256(pk_enc, 64) across W lanes.
  let trLaneBlocks : Nat → List (List UInt8) := fun lane =>
    if lane < n && (decoded.getD lane none).isSome then
      prims.pkBlocks (chunk.getD lane fallbackItem).pkBytes
    else
      prims.pkBlocks fallbackItem.pkBytes
  let trs : Nat → List UInt8 :=
    parSponge W prims.spongeInit prims.absorbPerm prims.squeezeTr prims.pkBlocksLen
      (fun lane k => (trLaneBlocks lane).getD k [])
  -- Step 3: Parallel mu when all active messages have equal length; else serial MuBuilder.
  let firstMsgLen := fallbackItem.msg.length
  let sameMsgLen := (List.range n).all (fun lane =>
    if (decoded.getD lane none).isSome then
      (chunk.getD lane fallbackItem).msg.length == firstMsgLen
    else true)
  let mus : Nat → List UInt8 :=
    if sameMsgLen then
      let muLaneBlocks : Nat → List (List UInt8) := fun lane =>
        let msg :=
          if lane < n && (decoded.getD lane none).isSome then
            (chunk.getD lane fallbackItem).msg
          else
            fallbackItem.msg
        prims.muBlocks (trs lane) ctx msg
      parSponge W prims.spongeInit prims.absorbPerm prims.squeezeMu
        (prims.muBlocksLen ctx.length firstMsgLen)
        (fun lane k => (muLaneBlocks lane).getD k [])
    else
      fun lane =>
        if lane < n && (decoded.getD lane none).isSome then
          serialSponge prims.spongeInit prims.absorbPerm prims.squeezeMu
            (prims.muBlocks (trs lane) ctx (chunk.getD lane fallbackItem).msg)
        else []
  -- Step 4: Parallel SampleInBall across active signatures.
  let fallbackCTilde :=
    match decoded.getD fallbackLane none with
    | some (_, sig) => sig.cTilde
    | none => []
  let ballLaneBlocks : Nat → List (List UInt8) := fun lane =>
    match decoded.getD lane none with
    | some (_, sig) => prims.cTildeBlocks sig.cTilde
    | none => prims.cTildeBlocks fallbackCTilde
  let cs : Nat → C :=
    parSponge W prims.spongeInit prims.absorbPerm prims.squeezeBall prims.cTildeBlocksLen
      (fun lane k => (ballLaneBlocks lane).getD k [])
  -- Step 5: rho deduplication + row-streamed ExpandA + per-row reduction.
  let rhosInit : List (Option (List UInt8)) :=
    decoded.map (fun d => d.map (fun p => p.1.rho))
  let dedupRes := buildDedup rhosInit
  let dedupSrc := dedupRes.1
  let rhosDedup := dedupRes.2
  let w1RowsOf : Nat → List (List UInt8) := fun lane =>
    match decoded.getD lane none with
    | some (pk, sig) =>
      let zHat := prims.nttZ sig.z
      let cHat := prims.nttC (cs lane)
      let owner := dedupSrc.getD lane lane
      (List.range prims.numRows).map (fun r =>
        let aRow := expandAMultiRhoRow prims rhosDedup r owner
        prims.reduceRow aRow zHat cHat pk.t1 sig.h r)
    | none => List.replicate prims.numRows prims.defaultW1Row
  -- Step 6: Parallel commitment hash cp_tilde = ParShake256(mu || w1p_tilde).
  let cpTildes : Nat → List UInt8 :=
    parSponge W prims.spongeInit prims.absorbPerm prims.squeezeCommit prims.commitBlocksLen
      (fun lane k => (prims.commitBlocks (mus lane) (w1RowsOf lane)).getD k [])
  (List.range n).map (fun lane =>
    match decoded.getD lane none with
    | some (_, sig) => decide (sig.cTilde = cpTildes lane)
    | none => false)

/-- Orchestration model of verify_chunk (ml-dsa/src/verifying/batch.rs:200-572),
    handling n = 0, n = 1, W = 1, active_count = 0, active_count = 1,
    active_count >= 2, equal vs unequal message lengths, parallel tr/mu/SampleInBall/commit,
    and exact rho deduplication. -/
def verifyChunk (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (chunk : List BatchItem) (ctx : List UInt8) : List Bool :=
  let n := chunk.length
  if n == 0 then []
  else if n == 1 || W == 1 then
    chunk.map (fun it => verifyEncodedSingle prims it ctx)
  else
    let decoded : List (Option (DecodedPk T1 × DecodedSig Z H)) :=
      chunk.map (fun it =>
        match prims.decodePk it.pkBytes, prims.decodeSig it.sigBytes with
        | some pk, some sig => some (pk, sig)
        | _, _ => none)
    let activeCount := (decoded.filter Option.isSome).length
    if activeCount == 0 then
      List.replicate n false
    else if activeCount == 1 then
      (List.range n).map (fun lane =>
        match decoded.getD lane none, chunk[lane]? with
        | some (pk, sig), some it => verifyDecoded prims it.pkBytes pk it.msg ctx sig
        | _, _ => false)
    else
      verifyChunkPar prims W chunk ctx decoded

/-- Split an arbitrary-length list into chunks of size at most W (modeling slice::chunks(w)). -/
def splitIntoChunks {α : Type} (W : Nat) (hW : 0 < W) : List α → List (List α)
  | [] => []
  | x :: xs =>
    have hlt : ((x :: xs).drop W).length < (x :: xs).length := by
      simp only [List.length_drop, List.length_cons]
      omega
    (x :: xs).take W :: splitIntoChunks W hW ((x :: xs).drop W)
termination_by l => l.length

theorem splitIntoChunks_flatten {α : Type} (W : Nat) (hW : 0 < W) (xs : List α) :
    (splitIntoChunks W hW xs).flatten = xs := by
  match xs with
  | [] => simp [splitIntoChunks]
  | x :: rest =>
    have hlt : ((x :: rest).drop W).length < (x :: rest).length := by
      simp only [List.length_drop, List.length_cons]
      omega
    rw [splitIntoChunks, List.flatten_cons, splitIntoChunks_flatten W hW ((x :: rest).drop W),
        List.take_append_drop]
termination_by xs.length

theorem splitIntoChunks_mem_length_le {α : Type} (W : Nat) (hW : 0 < W) (xs : List α) :
    ∀ c ∈ splitIntoChunks W hW xs, c.length ≤ W := by
  match xs with
  | [] => simp [splitIntoChunks]
  | x :: rest =>
    have hlt : ((x :: rest).drop W).length < (x :: rest).length := by
      simp only [List.length_drop, List.length_cons]
      omega
    intro c hc
    rw [splitIntoChunks] at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp only [List.length_take]
      exact Nat.min_le_left W (x :: rest).length
    · exact splitIntoChunks_mem_length_le W hW ((x :: rest).drop W) c hc
termination_by xs.length

/-- Top-level orchestration model of verify_encoded_batch (ml-dsa/src/verifying/batch.rs:576-616). -/
def verifyEncodedBatch (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (hW : 0 < W) (items : List BatchItem) (ctx : List UInt8) : List Bool :=
  if ctx.length > 255 then
    List.replicate items.length false
  else
    (splitIntoChunks W hW items).flatMap (fun chunk => verifyChunk prims W chunk ctx)

/-! ## Section 3: Proof of verifyChunk_eq_map and batch_eq_single -/

theorem filter_isSome_length_eq_zero {α : Type} (xs : List (Option α))
    (h : (xs.filter Option.isSome).length = 0) :
    ∀ i, i < xs.length → xs.getD i none = none := by
  intro i hi
  have hemp : xs.filter Option.isSome = [] := List.eq_nil_of_length_eq_zero h
  have hmem : xs[i]'hi ∈ xs := List.getElem_mem hi
  have his : (xs[i]'hi).isSome = false := by
    cases hc : (xs[i]'hi).isSome with
    | false => rfl
    | true =>
      have hin : xs[i]'hi ∈ xs.filter Option.isSome := List.mem_filter.mpr ⟨hmem, hc⟩
      rw [hemp] at hin
      cases hin
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cases hval : xs[i]'hi with
  | none => rfl
  | some _ => rw [hval] at his; cases his

theorem verifyChunkPar_eq_map (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (chunk : List BatchItem) (ctx : List UInt8)
    (hctx : ¬ ctx.length > 255) (hlenW : chunk.length ≤ W) :
    let decoded := chunk.map (fun it =>
      match prims.decodePk it.pkBytes, prims.decodeSig it.sigBytes with
      | some pk, some sig => some (pk, sig)
      | _, _ => none)
    verifyChunkPar prims W chunk ctx decoded =
    chunk.map (fun it => verifyEncodedSingle prims it ctx) := by
  intro decoded
  have hdlen : decoded.length = chunk.length := by simp [decoded]
  have hdec_at : ∀ lane (hl : lane < chunk.length),
      decoded.getD lane none =
      match prims.decodePk (chunk[lane]'hl).pkBytes, prims.decodeSig (chunk[lane]'hl).sigBytes with
      | some pk, some sig => some (pk, sig)
      | _, _ => none := by
    intro lane hl
    have hl' : lane < decoded.length := by rw [hdlen]; exact hl
    simp [decoded, List.getD, List.getElem?_eq_getElem hl']
  unfold verifyChunkPar
  dsimp only
  apply List.ext_getElem (by simp)
  intro lane h1 h2
  have hl : lane < chunk.length := by simp at h1; exact h1
  have hlW : lane < W := Nat.lt_of_lt_of_le hl hlenW
  simp only [List.getElem_map, List.getElem_range]
  have hdecL := hdec_at lane hl
  unfold verifyEncodedSingle
  simp only [hctx, ↓reduceIte]
  cases hpk : prims.decodePk (chunk[lane]'hl).pkBytes with
  | none =>
    have hdn : decoded.getD lane none = none := by rw [hdecL, hpk]
    rw [hdn]
  | some pk =>
    cases hsig : prims.decodeSig (chunk[lane]'hl).sigBytes with
    | none =>
      have hdn : decoded.getD lane none = none := by rw [hdecL, hpk, hsig]
      rw [hdn]
    | some sig =>
      have hds : decoded.getD lane none = some (pk, sig) := by rw [hdecL, hpk, hsig]
      let fallbackLane := ((List.range chunk.length).find? (fun l => (decoded.getD l none).isSome)).getD 0
      let fallbackItem := chunk.getD fallbackLane ⟨[], [], []⟩
      let trLaneBlocks : Nat → List (List UInt8) := fun l =>
        if l < chunk.length && (decoded.getD l none).isSome then
          prims.pkBlocks (chunk.getD l fallbackItem).pkBytes
        else
          prims.pkBlocks fallbackItem.pkBytes
      let trs : Nat → List UInt8 :=
        parSponge W prims.spongeInit prims.absorbPerm prims.squeezeTr prims.pkBlocksLen
          (fun l k => (trLaneBlocks l).getD k [])
      let sameMsgLen := (List.range chunk.length).all (fun l =>
        if (decoded.getD l none).isSome then
          (chunk.getD l fallbackItem).msg.length == fallbackItem.msg.length
        else true)
      let mus : Nat → List UInt8 :=
        if sameMsgLen then
          parSponge W prims.spongeInit prims.absorbPerm prims.squeezeMu
            (prims.muBlocksLen ctx.length fallbackItem.msg.length)
            (fun l k =>
              (prims.muBlocks (trs l) ctx
                (if l < chunk.length && (decoded.getD l none).isSome then
                   (chunk.getD l fallbackItem).msg
                 else fallbackItem.msg)).getD k [])
        else
          fun l =>
            if l < chunk.length && (decoded.getD l none).isSome then
              serialSponge prims.spongeInit prims.absorbPerm prims.squeezeMu
                (prims.muBlocks (trs l) ctx (chunk.getD l fallbackItem).msg)
            else []
      let fallbackCTilde :=
        match decoded.getD fallbackLane none with
        | some (_, s) => s.cTilde
        | none => []
      let cs : Nat → C :=
        parSponge W prims.spongeInit prims.absorbPerm prims.squeezeBall prims.cTildeBlocksLen
          (fun l k =>
            (match decoded.getD l none with
             | some (_, s) => prims.cTildeBlocks s.cTilde
             | none => prims.cTildeBlocks fallbackCTilde).getD k [])
      let rhosInit : List (Option (List UInt8)) := decoded.map (fun d => d.map (fun p => p.1.rho))
      let w1RowsOf : Nat → List (List UInt8) := fun l =>
        match decoded.getD l none with
        | some (pk', sig') =>
          (List.range prims.numRows).map (fun r =>
            prims.reduceRow
              (expandAMultiRhoRow prims (buildDedup rhosInit).2 r ((buildDedup rhosInit).1.getD l l))
              (prims.nttZ sig'.z) (prims.nttC (cs l)) pk'.t1 sig'.h r)
        | none => List.replicate prims.numRows prims.defaultW1Row
      have hch : chunk.getD lane fallbackItem = chunk[lane]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      have hif : (decide (lane < chunk.length) && (decoded.getD lane none).isSome) = true := by
        rw [hds]
        simp [hl]
      -- Step 2: trs lane = serial tr
      have htrEq : trs lane =
          serialSponge prims.spongeInit prims.absorbPerm prims.squeezeTr
            (prims.pkBlocks (chunk[lane]'hl).pkBytes) := by
        dsimp only [trs]
        rw [parSponge_lane_eq W _ _ _ _ _ lane hlW]
        have hlenPk : (prims.pkBlocks (chunk[lane]'hl).pkBytes).length = prims.pkBlocksLen :=
          prims.pkBlocks_len (chunk[lane]'hl).pkBytes (by simp [hpk])
        have htb : trLaneBlocks lane = prims.pkBlocks (chunk[lane]'hl).pkBytes := by
          dsimp only [trLaneBlocks]
          simp only [hif, ↓reduceIte, hch]
        rw [htb, ← hlenPk, map_range_getD_eq]
      -- Step 3: mus lane = serial mu
      have hmuEq : mus lane =
          serialSponge prims.spongeInit prims.absorbPerm prims.squeezeMu
            (prims.muBlocks
              (serialSponge prims.spongeInit prims.absorbPerm prims.squeezeTr
                (prims.pkBlocks (chunk[lane]'hl).pkBytes))
              ctx (chunk[lane]'hl).msg) := by
        dsimp only [mus]
        cases hsame : sameMsgLen with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hif, hch, htrEq]
        | true =>
          simp only [↓reduceIte]
          rw [parSponge_lane_eq W _ _ _ _ _ lane hlW]
          have hmlen : (chunk[lane]'hl).msg.length = fallbackItem.msg.length := by
            have hall := List.all_eq_true.mp hsame lane (List.mem_range.mpr hl)
            simp only [hds, Option.isSome_some, ↓reduceIte, beq_iff_eq, hch] at hall
            exact hall
          have hbl : (prims.muBlocks (trs lane) ctx (chunk[lane]'hl).msg).length =
              prims.muBlocksLen ctx.length fallbackItem.msg.length := by
            rw [prims.muBlocks_len, hmlen]
          simp only [hif, ↓reduceIte, hch]
          rw [← hbl, map_range_getD_eq, htrEq]
      -- Step 4: cs lane = serial SampleInBall
      have hcEq : cs lane =
          serialSponge prims.spongeInit prims.absorbPerm prims.squeezeBall
            (prims.cTildeBlocks sig.cTilde) := by
        dsimp only [cs]
        rw [parSponge_lane_eq W _ _ _ _ _ lane hlW]
        have hclen : (prims.cTildeBlocks sig.cTilde).length = prims.cTildeBlocksLen :=
          prims.cTildeBlocks_len (chunk[lane]'hl).sigBytes sig hsig
        simp only [hds]
        rw [← hclen, map_range_getD_eq]
      -- Step 5: Dedup soundness gives w1RowsOf lane = serial w1Rows
      have hrhosLen : rhosInit.length = chunk.length := by simp [rhosInit, hdlen]
      have hrhoAt : rhosInit.getD lane none = some pk.rho := by
        have hl' : lane < decoded.length := by rw [hdlen]; exact hl
        have hdt : decoded[lane]'hl' = some (pk, sig) := by
          simpa [List.getD, List.getElem?_eq_getElem hl'] using hds
        simp [rhosInit, List.getD, List.getElem?_map, List.getElem?_eq_getElem hl', hdt]
      have hdedup := buildDedup_active_sound rhosInit lane (by rw [hrhosLen]; exact hl) pk.rho hrhoAt
      have hw1Eq : w1RowsOf lane =
          (List.range prims.numRows).map (fun r =>
            prims.reduceRow (prims.expandARow pk.rho r)
              (prims.nttZ sig.z)
              (prims.nttC
                (serialSponge prims.spongeInit prims.absorbPerm prims.squeezeBall
                  (prims.cTildeBlocks sig.cTilde)))
              pk.t1 sig.h r) := by
        dsimp only [w1RowsOf]
        rw [hds, hcEq]
        apply List.map_congr_left
        intro r _
        unfold expandAMultiRhoRow
        rw [hdedup.2.2]
      -- Step 6: Commit hash agrees
      change (match decoded.getD lane none with
              | some (_, sig') =>
                decide (sig'.cTilde =
                  parSponge W prims.spongeInit prims.absorbPerm prims.squeezeCommit
                    prims.commitBlocksLen
                    (fun l k => (prims.commitBlocks (mus l) (w1RowsOf l)).getD k []) lane)
              | none => false) =
             verifyDecoded prims (chunk[lane]'hl).pkBytes pk (chunk[lane]'hl).msg ctx sig
      rw [hds, parSponge_lane_eq W _ _ _ _ _ lane hlW, hmuEq, hw1Eq]
      have hclen :
          (prims.commitBlocks
            (serialSponge prims.spongeInit prims.absorbPerm prims.squeezeMu
              (prims.muBlocks
                (serialSponge prims.spongeInit prims.absorbPerm prims.squeezeTr
                  (prims.pkBlocks (chunk[lane]'hl).pkBytes))
                ctx (chunk[lane]'hl).msg))
            ((List.range prims.numRows).map (fun r =>
              prims.reduceRow (prims.expandARow pk.rho r)
                (prims.nttZ sig.z)
                (prims.nttC
                  (serialSponge prims.spongeInit prims.absorbPerm prims.squeezeBall
                    (prims.cTildeBlocks sig.cTilde)))
                pk.t1 sig.h r))).length = prims.commitBlocksLen :=
        prims.commitBlocks_len _ _ (by simp)
      rw [← hclen, map_range_getD_eq]
      rfl

theorem verifyChunk_eq_map (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (chunk : List BatchItem) (ctx : List UInt8)
    (hctx : ¬ ctx.length > 255) (hlenW : chunk.length ≤ W) :
    verifyChunk prims W chunk ctx = chunk.map (fun it => verifyEncodedSingle prims it ctx) := by
  unfold verifyChunk
  by_cases hn0 : chunk.length = 0
  · cases chunk with
    | nil => simp
    | cons _ _ => simp at hn0
  · simp only [beq_iff_eq, hn0, ↓reduceIte]
    by_cases hn1 : chunk.length = 1 ∨ W = 1
    · have hcond : (chunk.length == 1 || W == 1) = true := by
        rcases hn1 with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte]
    · have hcond : (chunk.length == 1 || W == 1) = false := by
        cases h1 : (chunk.length == 1) with
        | true => simp at h1; exact absurd (Or.inl h1) hn1
        | false =>
          cases h2 : (W == 1) with
          | true => simp at h2; exact absurd (Or.inr h2) hn1
          | false => rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      let decoded : List (Option (DecodedPk T1 × DecodedSig Z H)) :=
        chunk.map (fun it =>
          match prims.decodePk it.pkBytes, prims.decodeSig it.sigBytes with
          | some pk, some sig => some (pk, sig)
          | _, _ => none)
      have hdlen : decoded.length = chunk.length := by simp [decoded]
      have hdec_at : ∀ lane (hl : lane < chunk.length),
          decoded.getD lane none =
          match prims.decodePk (chunk[lane]'hl).pkBytes, prims.decodeSig (chunk[lane]'hl).sigBytes with
          | some pk, some sig => some (pk, sig)
          | _, _ => none := by
        intro lane hl
        have hl' : lane < decoded.length := by rw [hdlen]; exact hl
        simp [decoded, List.getD, List.getElem?_eq_getElem hl']
      change (if (decoded.filter Option.isSome).length = 0 then List.replicate chunk.length false
              else if (decoded.filter Option.isSome).length = 1 then
                (List.range chunk.length).map (fun lane =>
                  match decoded.getD lane none, chunk[lane]? with
                  | some (pk, sig), some it => verifyDecoded prims it.pkBytes pk it.msg ctx sig
                  | _, _ => false)
              else verifyChunkPar prims W chunk ctx decoded) = _
      by_cases hact0 : (decoded.filter Option.isSome).length = 0
      · simp only [hact0, ↓reduceIte]
        have hallNone := filter_isSome_length_eq_zero decoded hact0
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hi : i < chunk.length := by simp at hi1; exact hi1
        simp only [List.getElem_replicate, List.getElem_map]
        have hnone := hallNone i (by rw [hdlen]; exact hi)
        rw [hdec_at i hi] at hnone
        unfold verifyEncodedSingle
        simp only [hctx, ↓reduceIte]
        cases hpk : prims.decodePk (chunk[i]'hi).pkBytes with
        | none => rfl
        | some pk =>
          cases hsig : prims.decodeSig (chunk[i]'hi).sigBytes with
          | none => rfl
          | some sig => rw [hpk, hsig] at hnone; cases hnone
      · simp only [hact0, ↓reduceIte]
        by_cases hact1 : (decoded.filter Option.isSome).length = 1
        · simp only [hact1, ↓reduceIte]
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          have hi : i < chunk.length := by simp at hi1; exact hi1
          simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi]
          rw [hdec_at i hi]
          unfold verifyEncodedSingle
          simp only [hctx, ↓reduceIte]
          cases prims.decodePk (chunk[i]'hi).pkBytes with
          | none => rfl
          | some pk =>
            cases prims.decodeSig (chunk[i]'hi).sigBytes with
            | none => rfl
            | some sig => rfl
        · simp only [hact1, ↓reduceIte]
          exact verifyChunkPar_eq_map prims W chunk ctx hctx hlenW

theorem flatMap_map_eq_map_flatten {α β : Type} (f : α → β) (xs : List (List α)) :
    xs.flatMap (List.map f) = xs.flatten.map f := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.flatten_cons, List.map_append, ih]

/-- List-level batch equivalence: for arbitrary batch length, lane width W > 0,
    duplicate keys, raw-byte items with undecodable keys/signatures, and mixed valid/invalid lanes. -/
theorem verifyEncodedBatch_eq_map (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (hW : 0 < W) (items : List BatchItem) (ctx : List UInt8) :
    verifyEncodedBatch prims W hW items ctx =
    items.map (fun it => verifyEncodedSingle prims it ctx) := by
  unfold verifyEncodedBatch
  by_cases hctx : ctx.length > 255
  · simp only [hctx, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [verifyEncodedSingle, hctx]
  · simp only [hctx, ↓reduceIte]
    have hcongr :
        (splitIntoChunks W hW items).flatMap (fun chunk => verifyChunk prims W chunk ctx) =
        (splitIntoChunks W hW items).flatMap (List.map (fun it => verifyEncodedSingle prims it ctx)) := by
      have hfm : ∀ (l : List (List BatchItem)) (f g : List BatchItem → List Bool),
          (∀ c ∈ l, f c = g c) → l.flatMap f = l.flatMap g := by
        intro l f g hfg
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, hfg a (List.mem_cons_self ..),
            ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
      apply hfm
      intro c hc
      exact verifyChunk_eq_map prims W c ctx hctx (splitIntoChunks_mem_length_le W hW items c hc)
    rw [hcongr, flatMap_map_eq_map_flatten, splitIntoChunks_flatten]

theorem verifyEncodedBatch_length (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (hW : 0 < W) (items : List BatchItem) (ctx : List UInt8) :
    (verifyEncodedBatch prims W hW items ctx).length = items.length := by
  rw [verifyEncodedBatch_eq_map, List.length_map]

/-- Main Gate A theorem (batch_eq_single):
    For every list of raw-byte items (arbitrary length N, arbitrary lane width W > 0, with
    duplicate keys, undecodable public-key or signature bytes in the raw-byte model, and mixed
    valid/invalid lanes) and every
    index i < items.length:
      (verifyEncodedBatch prims W hW items ctx)[i] = verifyEncodedSingle prims (items[i]) ctx. -/
theorem batch_eq_single (prims : BatchPrimitives T1 Z H C ZHat CHat ARow St)
    (W : Nat) (hW : 0 < W) (items : List BatchItem) (ctx : List UInt8)
    (i : Nat) (hi : i < items.length) :
    (verifyEncodedBatch prims W hW items ctx)[i]'(by rw [verifyEncodedBatch_length]; exact hi) =
    verifyEncodedSingle prims (items[i]'hi) ctx := by
  have heq := verifyEncodedBatch_eq_map prims W hW items ctx
  have hi' : i < (items.map (fun it => verifyEncodedSingle prims it ctx)).length := by
    simp [hi]
  calc
    (verifyEncodedBatch prims W hW items ctx)[i]'(by rw [verifyEncodedBatch_length]; exact hi)
        = (items.map (fun it => verifyEncodedSingle prims it ctx))[i]'hi' := by
            simp only [heq]
    _ = verifyEncodedSingle prims (items[i]'hi) ctx := by
            simp [List.getElem_map]

end BatchPrimitives

/-! ## Section 4: Concrete Non-Vacuity Witness (Dedup, Multi-Chunk, Undecodable PK/Sig, Mixed Lanes) -/

/-- Concrete toy instantiation of BatchPrimitives exercising:
    - undecodable pk (length != 2) and undecodable sig (length != 2),
    - duplicate rho across multiple lanes (including same-rho different-t1),
    - multi-chunk batching (N = 6, W = 4 -> 4-lane chunk + 2-lane tail),
    - mixed valid/invalid lanes and unequal message lengths. -/
def toyPrims : BatchPrimitives UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 UInt8 where
  numRows := 2
  decodePk bs := match bs with | [r, t] => some ⟨[r], t⟩ | _ => none
  decodeSig bs := match bs with | [c, z] => some ⟨[c], z, z⟩ | _ => none
  pkBlocksLen := 1
  pkBlocks bs := [bs]
  pkBlocks_len _ _ := rfl
  muBlocksLen _ _ := 1
  muBlocks tr ctx msg := [tr ++ ctx ++ msg]
  muBlocks_len _ _ _ := rfl
  cTildeBlocksLen := 1
  cTildeBlocks ct := [ct]
  cTildeBlocks_len _ _ _ := rfl
  commitBlocksLen := 1
  commitBlocks mu w1 := [mu ++ w1.flatten]
  commitBlocks_len _ _ _ := rfl
  spongeInit := 0
  absorbPerm st blk := blk.foldl (fun a b => a ^^^ b) st
  squeezeTr st := [st]
  squeezeMu st := [st]
  squeezeBall st := st
  squeezeCommit st := [st]
  nttZ z := z
  nttC c := c
  expandARow rho r := rho.getD 0 0 + UInt8.ofNat r
  reduceRow aRow zHat cHat t1 h r := [aRow ^^^ zHat ^^^ cHat ^^^ t1 ^^^ h ^^^ UInt8.ofNat r]
  defaultRow := 0
  defaultW1Row := [0]

def witnessItems : List BatchItem := [
  ⟨[1, 2], [10], [11, 3]⟩,       -- lane 0: valid (true), group owner for rho = [1]
  ⟨[9], [10, 11], [11, 3]⟩,      -- lane 1: undecodable pk (false)
  ⟨[1, 2], [10, 11, 12], [7]⟩,   -- lane 2: duplicate rho, undecodable sig (false)
  ⟨[1, 5], [20], [18, 4]⟩,       -- lane 3: duplicate rho = [1] with different t1 = 5, valid (true, dedup -> 0)
  ⟨[1, 2], [30, 31], [99, 3]⟩,   -- lane 4 (tail chunk): duplicate rho, bad c_tilde (false)
  ⟨[4, 5], [40], [41, 6]⟩        -- lane 5 (tail chunk): distinct key, valid (true)
]

theorem batch_dedup_nonvacuity_witness :
    BatchPrimitives.buildDedup
      [some [1], none, some [1], some [2], some [1], some [2]] =
      ([0, 1, 0, 3, 0, 3], [some [1], none, none, some [2], none, none]) ∧
    BatchPrimitives.verifyChunk toyPrims 4 (witnessItems.take 4) [0] =
      [true, false, false, true] ∧
    BatchPrimitives.verifyChunk toyPrims 4 (witnessItems.drop 4) [0] =
      [false, true] ∧
    BatchPrimitives.verifyEncodedBatch toyPrims 4 (by decide) witnessItems [0] =
      [true, false, false, true, false, true] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [BatchPrimitives.verifyEncodedBatch_eq_map]
  decide

end MlDsaGateA.BatchEqSingle
