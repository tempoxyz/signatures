/-!
# Equivalence & Safety Proofs for SLH-DSA & Keccak Optimization Stack (B1–B2, D1–D4)

Machine-checked Lean 4 proofs over explicit functional and trace models of the
SLH-DSA and Keccak optimization stack (not yet connected to Aeneas-extracted MIR
for `batch_verify.rs` / `cache.rs`):

- **B1/B2 (SIMD Sponge & Streaming):**
  - `b1_par_sponge_lane_projection` & `b1_par_sponge_cross_width_equiv`:
    lane projection of `parSponge` for widths `1, 4, 8` equals `refSponge`, and
    matching lanes across widths produce identical digests.
  - `b2_first_block_iter_equiv_loop`: register-resident `first_block_iter` equals
    iterating `first_block` `times` times.
  - `b2_wots_be_step_no_carry`: big-endian WOTS+ `hash_adrs` step (`1 << 56`) has
    zero carry into `chain_adrs` for `hash_adrs + k ≤ 15`.
  - `b2_streaming_chunk_invariance` & `b2_first_block_iter_equiv_streaming`:
    arbitrary chunking and rate-sized first-block pre-absorption match one-shot hashing.
- **D1 (Group-by-PK Batch Verify & CPUID Backend Dispatch):**
  - `d1_wots_chain_split_equiv_serial`: split-step WOTS+ chain advancement equals
    one serial loop.
  - `d1_verify_batch_each_equiv_scalar`: explicit 16-item chunked, context-filtered,
    group-by-PK, lane-batched (`parSponge` + split-step WOTS+) verifier equals
    element-wise scalar verification (no assumed `hbatch` hypothesis).
  - `d1_cpu_dispatch_equiv_scalar` & `d1_cpu_dispatch_distinguishes_mismatch`:
    runtime CPUID dispatch across distinct scalar (1-lane), AVX2 (4-lane chunked +
    tail), and AVX-512 (8-lane chunked + tail) executors matches scalar execution
    on arbitrary-length stream batches, with non-vacuity witnesses proving the model
    reaches all three backends and rejects mismatched lane/tail behavior.
- **D2 (7-Key Sibling Batching):**
  - `d2_batch7_siblings_equiv_xmss_node`: 7-key sibling batching at auth heights
    `0..=2` equals three separate `xmssNode` calls.
- **D3 (`HypertreeCache` Construction, Signing Equivalence & Corruption Safety):**
  - `d3_level_offset_in_bounds` & `d3_level_offset_injective`: flattened tree offset
    bounds and zero cross-level aliasing.
  - `d3_buildTreeCache_invariant`: bottom-up `buildTreeCache` construction satisfies
    the Merkle-node invariant at every `(h, k)`.
  - `d3_sign_with_cache_equiv_sign`, `d3_ht_sign_with_cache_equiv_sign`, and
    `d3_sign_with_cache_wire_bytes_eq`: auth-path, multi-layer hypertree signing,
    and serialized wire-byte identity derived directly from bottom-up cache
    construction (no external `hcache` hypothesis).
  - `d3_corrupted_cache_aborts_immediately`: any corrupted cached root or top root
    aborts with `none` before higher layers sign.
- **D4 (WOTS+ Chain Table & Schedule-Invariant Parallel Execution):**
  - `d4_wots_chain_table_equiv_wots_sign`: chain-table lookup equivalence.
  - `d4_executor_schedule_invariant` & `d4_omitted_job_returns_error`: arbitrary
    covering worker schedules agree with sequential `0..n`, and any omitted job fails.
- **Constant-Time Non-Interference:**
  - `ct_prog_noninterference`: soundness of a decidable static taint checker
    `checkCt` over an expressive register/memory trace language `CtInstr` that can
    express both constant-time and leaky programs.
  - `ct_eq_prog_ct_safe` & `ct_eq_prog_correct`: concrete constant-time byte-array
    equality program passes `checkCt` and computes exact equality.
  - `ct_nonvacuity_leaky_branch` & `ct_nonvacuity_leaky_mem`: non-vacuity witnesses
    proving secret-dependent branches and secret-indexed memory accesses are rejected
    by `checkCt` and produce distinguishable execution traces.

All proofs are complete, standard-axioms-only (`{propext, Classical.choice, Quot.sound}`),
and kernel-checked.
-/

namespace SlhDsaExtracted.StackEquiv

/-! ## B1/B2: Lane-Polymorphic SIMD Sponge, `first_block_iter` & Streaming -/

/-- Supported Keccak lane widths matching `tempoxyz/sponges` `ParLanesSize1600`. -/
inductive LaneSpec where
  | scalar1
  | avx2_4
  | avx512_8
  deriving DecidableEq, Repr

def LaneSpec.lanes : LaneSpec → Nat
  | .scalar1 => 1
  | .avx2_4 => 4
  | .avx512_8 => 8

theorem LaneSpec.lanes_pos (m : LaneSpec) : 0 < m.lanes := by
  cases m <;> decide

abbrev LaneVec (m : LaneSpec) (α : Type) : Type := Fin m.lanes → α

def refSponge {State Block Out : Type}
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (blocks : List Block) : Out :=
  squeeze (blocks.foldl absorbBlock init)

def parSponge {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (blocks : List (LaneVec m Block)) : LaneVec m Out :=
  let finalVec := blocks.foldl (fun v blk => fun l => absorbBlock (v l) (blk l)) (fun _ => init)
  fun l => squeeze (finalVec l)

private theorem parSponge_foldl_lane {State Block : Type} (m : LaneSpec)
    (absorbBlock : State → Block → State)
    (blocks : List (LaneVec m Block)) (v : LaneVec m State) (l : Fin m.lanes) :
    (blocks.foldl (fun acc blk => fun j => absorbBlock (acc j) (blk j)) v) l =
      (blocks.map (fun blk => blk l)).foldl absorbBlock (v l) := by
  induction blocks generalizing v with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    exact ih (fun j => absorbBlock (v j) (b j))

/-- **B1 Theorem (Lane Projection):** For every lane width `m ∈ {1, 4, 8}` and every
    lane `l < m.lanes`, projecting lane `l` of `parSponge` equals `refSponge` on lane `l`'s blocks. -/
theorem b1_par_sponge_lane_projection {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (blocks : List (LaneVec m Block)) (l : Fin m.lanes) :
    parSponge m init absorbBlock squeeze blocks l =
      refSponge init absorbBlock squeeze (blocks.map (fun blk => blk l)) := by
  unfold parSponge refSponge
  rw [parSponge_foldl_lane]

/-- **B1 Theorem (Cross-Width Equivalence):** Any two lane widths `m₁, m₂ ∈ {1, 4, 8}`
    produce identical outputs on matching lane inputs. -/
theorem b1_par_sponge_cross_width_equiv {State Block Out : Type} (m₁ m₂ : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (b₁ : List (LaneVec m₁ Block)) (b₂ : List (LaneVec m₂ Block))
    (l₁ : Fin m₁.lanes) (l₂ : Fin m₂.lanes)
    (hmatch : b₁.map (fun blk => blk l₁) = b₂.map (fun blk => blk l₂)) :
    parSponge m₁ init absorbBlock squeeze b₁ l₁ =
      parSponge m₂ init absorbBlock squeeze b₂ l₂ := by
  rw [b1_par_sponge_lane_projection, b1_par_sponge_lane_projection, hmatch]

/-- One step of `first_block` updating words `AT..AT+OUT` with the output and wrapping-adding
    `step` to word `CTR`. -/
def firstBlockStep {Block : Type} (permUpdate : Block → Block) (addCtr : Block → UInt64 → Block)
    (step : UInt64) (blk : Block) : Block :=
  addCtr (permUpdate blk) step

/-- `first_block_iter`: applies `firstBlockStep` `times` times keeping the block in registers. -/
def firstBlockIter {Block : Type} (permUpdate : Block → Block) (addCtr : Block → UInt64 → Block)
    (step : UInt64) : Nat → Block → Block
  | 0, blk => blk
  | n + 1, blk => firstBlockIter permUpdate addCtr step n (firstBlockStep permUpdate addCtr step blk)

/-- Reference loop calling `first_block` `times` times. -/
def firstBlockLoop {Block : Type} (permUpdate : Block → Block) (addCtr : Block → UInt64 → Block)
    (step : UInt64) : Nat → Block → Block
  | 0, blk => blk
  | n + 1, blk => firstBlockStep permUpdate addCtr step (firstBlockLoop permUpdate addCtr step n blk)

/-- **B2 Theorem 1:** `first_block_iter` (register-resident AVX-512 kernel) is identical to
    looping `first_block` `times` times. -/
theorem b2_first_block_iter_equiv_loop {Block : Type}
    (permUpdate : Block → Block) (addCtr : Block → UInt64 → Block)
    (step : UInt64) (times : Nat) (blk : Block) :
    firstBlockIter permUpdate addCtr step times blk =
      firstBlockLoop permUpdate addCtr step times blk := by
  induction times generalizing blk with
  | zero => rfl
  | succ n ih =>
    simp only [firstBlockIter, firstBlockLoop]
    rw [ih (firstBlockStep permUpdate addCtr step blk)]
    clear ih
    induction n generalizing blk with
    | zero => rfl
    | succ m ihm =>
      simp only [firstBlockLoop]
      rw [ihm]

/-- **B2 Theorem 2 (Big-endian `hash_adrs` zero-carry):**
    In `WotsHash`, word `W + 3` holds `low56` in bytes `24..30` (`< 2^56`) and big-endian
    `hash_adrs` in byte 31 (top 8 bits). Adding `k * (1 << 56)` when `hash_adrs + k ≤ 15`
    leaves `low56` completely untouched and sets byte 31 to `hash_adrs + k` with zero overflow. -/
theorem b2_wots_be_step_no_carry (low56 hashAdrs k : Nat)
    (hlow : low56 < 2 ^ 56) (hbound : hashAdrs + k ≤ 15) :
    let word := low56 + hashAdrs * 2 ^ 56
    let next := (word + k * 2 ^ 56) % 2 ^ 64
    next % 2 ^ 56 = low56 ∧ next / 2 ^ 56 = hashAdrs + k := by
  dsimp only
  have hsum : low56 + hashAdrs * 2 ^ 56 + k * 2 ^ 56 = low56 + (hashAdrs + k) * 2 ^ 56 := by
    rw [Nat.add_assoc, ← Nat.add_mul]
  rw [hsum]
  have hlt64 : low56 + (hashAdrs + k) * 2 ^ 56 < 2 ^ 64 := by
    have : (hashAdrs + k) * 2 ^ 56 ≤ 15 * 2 ^ 56 := Nat.mul_le_mul_right _ hbound
    omega
  rw [Nat.mod_eq_of_lt hlt64]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow]
  · rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- Flush all full rate-byte blocks from `buf` into `st`, returning the updated state
    and the remaining partial block of length `< rate`. -/
def flushFull {State : Type} (rate : Nat) (hpos : 0 < rate)
    (absorbBlock : State → List UInt8 → State) (st : State) (buf : List UInt8) :
    State × List UInt8 :=
  if _h : buf.length < rate then
    (st, buf)
  else
    flushFull rate hpos absorbBlock (absorbBlock st (buf.take rate)) (buf.drop rate)
termination_by buf.length
decreasing_by
  simp_wf
  omega

theorem flushFull_append {State : Type} (rate : Nat) (hpos : 0 < rate)
    (absorbBlock : State → List UInt8 → State) (st : State) (a b : List UInt8) :
    flushFull rate hpos absorbBlock st (a ++ b) =
      let p := flushFull rate hpos absorbBlock st a
      flushFull rate hpos absorbBlock p.1 (p.2 ++ b) := by
  induction ha : a.length using Nat.strongRecOn generalizing st a with
  | ind n ih =>
    subst ha
    by_cases hlt : a.length < rate
    · have h1 : flushFull rate hpos absorbBlock st a = (st, a) := by
        unfold flushFull; simp [hlt]
      simp [h1]
    · have hge : rate ≤ a.length := Nat.le_of_not_lt hlt
      have hge_ab : ¬ (a ++ b).length < rate := by
        rw [List.length_append]; omega
      have htake : (a ++ b).take rate = a.take rate := by
        rw [List.take_append_of_le_length hge]
      have hdrop : (a ++ b).drop rate = a.drop rate ++ b := by
        rw [List.drop_append_of_le_length hge]
      have h_lhs : flushFull rate hpos absorbBlock st (a ++ b) =
          flushFull rate hpos absorbBlock (absorbBlock st (a.take rate)) (a.drop rate ++ b) := by
        conv => lhs; unfold flushFull
        rw [dite_eq_right (fun h => False.elim (hge_ab h)), htake, hdrop]
      have h_a : flushFull rate hpos absorbBlock st a =
          flushFull rate hpos absorbBlock (absorbBlock st (a.take rate)) (a.drop rate) := by
        conv => lhs; unfold flushFull
        simp [hlt]
      rw [h_lhs, h_a]
      have hlt_drop : (a.drop rate).length < a.length := by
        rw [List.length_drop]; omega
      exact ih (a.drop rate).length hlt_drop (absorbBlock st (a.take rate)) (a.drop rate) rfl

def streamUpdate {State : Type} (rate : Nat) (hpos : 0 < rate)
    (absorbBlock : State → List UInt8 → State)
    (acc : State × List UInt8) (chunk : List UInt8) : State × List UInt8 :=
  flushFull rate hpos absorbBlock acc.1 (acc.2 ++ chunk)

def streamFinish {State Out : Type}
    (padAndSqueeze : State → List UInt8 → Out) (acc : State × List UInt8) : Out :=
  padAndSqueeze acc.1 acc.2

def oneShotSponge {State Out : Type} (rate : Nat) (hpos : 0 < rate)
    (init : State) (absorbBlock : State → List UInt8 → State)
    (padAndSqueeze : State → List UInt8 → Out) (msg : List UInt8) : Out :=
  streamFinish padAndSqueeze (flushFull rate hpos absorbBlock init msg)

private theorem streamUpdate_foldl {State : Type} (rate : Nat) (hpos : 0 < rate)
    (absorbBlock : State → List UInt8 → State)
    (st : State) (buf : List UInt8) (chunks : List (List UInt8)) :
    chunks.foldl (streamUpdate rate hpos absorbBlock) (flushFull rate hpos absorbBlock st buf) =
      flushFull rate hpos absorbBlock st (buf ++ chunks.flatten) := by
  induction chunks generalizing st buf with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.flatten_cons, streamUpdate]
    rw [← flushFull_append rate hpos absorbBlock st buf c]
    rw [ih st (buf ++ c)]
    rw [List.append_assoc]

/-- **B2 Theorem (Streaming Chunk Invariance):** Splitting any message into arbitrary
    chunks produces the exact same digest as one-shot hashing. -/
theorem b2_streaming_chunk_invariance {State Out : Type} (rate : Nat) (hpos : 0 < rate)
    (init : State) (absorbBlock : State → List UInt8 → State)
    (padAndSqueeze : State → List UInt8 → Out) (chunks : List (List UInt8)) :
    streamFinish padAndSqueeze
        (chunks.foldl (streamUpdate rate hpos absorbBlock) (init, [])) =
      oneShotSponge rate hpos init absorbBlock padAndSqueeze chunks.flatten := by
  unfold oneShotSponge
  have hnil : (init, ([] : List UInt8)) = flushFull rate hpos absorbBlock init [] := by
    unfold flushFull; simp [hpos]
  rw [hnil, streamUpdate_foldl]
  simp

/-- **B2 Theorem (first_block_iter Prefix Equivalence):** Pre-absorbing a rate-sized
    first block `pre` and streaming `suffix` equals one-shot hashing `pre ++ suffix`. -/
theorem b2_first_block_iter_equiv_streaming {State Out : Type} (rate : Nat) (hpos : 0 < rate)
    (init : State) (absorbBlock : State → List UInt8 → State)
    (padAndSqueeze : State → List UInt8 → Out)
    (pre suffix : List UInt8) (hpre : pre.length = rate) :
    oneShotSponge rate hpos (absorbBlock init pre) absorbBlock padAndSqueeze suffix =
      oneShotSponge rate hpos init absorbBlock padAndSqueeze (pre ++ suffix) := by
  unfold oneShotSponge
  have hnotlt : ¬ (pre ++ suffix).length < rate := by
    rw [List.length_append, hpre]; omega
  have htake : (pre ++ suffix).take rate = pre := by
    rw [List.take_append_of_le_length (by omega), ← hpre, List.take_length]
  have hdrop : (pre ++ suffix).drop rate = suffix := by
    rw [List.drop_append_of_le_length (by omega), ← hpre, List.drop_length, List.nil_append]
  have hflush : flushFull rate hpos absorbBlock init (pre ++ suffix) =
      flushFull rate hpos absorbBlock (absorbBlock init pre) suffix := by
    conv => lhs; unfold flushFull
    rw [dite_eq_right (fun h => False.elim (hnotlt h)), htake, hdrop]
  rw [hflush]

/-! ## Shared Lane-Batching Machinery (for Group-by-PK Verify & CPUID Dispatch) -/

/-- Split a list into consecutive non-empty chunks of size at most `k` (`k > 0`). -/
def chunkList {α : Type} (k : Nat) (hk : 0 < k) : List α → List (List α)
  | [] => []
  | a :: tl =>
    (a :: tl).take k :: chunkList k hk ((a :: tl).drop k)
termination_by xs => xs.length
decreasing_by
  simp_wf
  omega

private theorem chunkList_flatten {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) :
    (chunkList k hk xs).flatten = xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    subst hn
    cases xs with
    | nil =>
      rw [chunkList]
      rfl
    | cons a tl =>
      rw [chunkList, List.flatten_cons]
      have hlt : ((a :: tl).drop k).length < (a :: tl).length := by
        rw [List.length_drop]; simp only [List.length_cons]; omega
      rw [ih _ hlt _ rfl, List.take_append_drop]

private theorem chunkList_mem_length_le {α : Type} (k : Nat) (hk : 0 < k)
    (xs : List α) : ∀ g ∈ chunkList k hk xs, g.length ≤ k := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    subst hn
    cases xs with
    | nil =>
      intro g hg
      rw [chunkList] at hg
      cases hg
    | cons a tl =>
      intro g hg
      rw [chunkList] at hg
      cases hg with
      | head =>
        rw [List.length_take]
        exact Nat.min_le_left _ _
      | tail _ htl =>
        have hlt : ((a :: tl).drop k).length < (a :: tl).length := by
          rw [List.length_drop]; simp only [List.length_cons]; omega
        exact ih _ hlt _ rfl g htl

/-- Masked absorption step: absorbs `some b` and leaves state unchanged on `none` padding. -/
def absorbOpt {State Block : Type} (absorbBlock : State → Block → State)
    (st : State) : Option Block → State
  | some b => absorbBlock st b
  | none => st

private theorem foldl_absorbOpt_pad {State Block : Type}
    (absorbBlock : State → Block → State)
    (blocks : List Block) (maxLen : Nat) (hlen : blocks.length ≤ maxLen) (st : State) :
    ((List.range maxLen).map (fun t => blocks[t]?)).foldl (absorbOpt absorbBlock) st =
      blocks.foldl absorbBlock st := by
  have hsplit : (List.range maxLen).map (fun t => blocks[t]?) =
      blocks.map some ++ List.replicate (maxLen - blocks.length) none := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_map,
        List.getElem_replicate]
      split
      · next hlt =>
        rw [List.getElem?_eq_getElem hlt]
      · next hge =>
        have hge' : blocks.length ≤ i := Nat.le_of_not_lt hge
        rw [List.getElem?_eq_none hge']
  rw [hsplit, List.foldl_append]
  have hmap : ∀ (bs : List Block) (s : State),
      (bs.map some).foldl (absorbOpt absorbBlock) s = bs.foldl absorbBlock s := by
    intro bs
    induction bs with
    | nil => intro s; rfl
    | cons b rest ih =>
      intro s
      simp only [List.map_cons, List.foldl_cons, absorbOpt]
      exact ih (absorbBlock s b)
  have hrep : ∀ (n : Nat) (s : State),
      (List.replicate n (none : Option Block)).foldl (absorbOpt absorbBlock) s = s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      simp only [List.replicate_succ, List.foldl_cons, absorbOpt]
      exact ih s
  rw [hmap, hrep]

/-- Maximum block-stream length in a group of streams. -/
def maxStreamLen {Block : Type} (streams : List (List Block)) : Nat :=
  streams.foldl (fun acc s => Nat.max acc s.length) 0

private theorem maxStreamLen_ge {Block : Type} (streams : List (List Block)) :
    ∀ s ∈ streams, s.length ≤ maxStreamLen streams := by
  unfold maxStreamLen
  have haux : ∀ (xs : List (List Block)) (acc : Nat),
      acc ≤ xs.foldl (fun a s => Nat.max a s.length) acc ∧
      ∀ s ∈ xs, s.length ≤ xs.foldl (fun a s => Nat.max a s.length) acc := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have ⟨hle, hmem⟩ := ih (Nat.max acc x.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, ?_⟩
      intro s hs
      cases hs with
      | head => exact Nat.le_trans (Nat.le_max_right _ _) hle
      | tail _ htl => exact hmem s htl
  exact (haux streams 0).2

/-- Transpose up to `m.lanes` variable-length block streams into a list of `m`-wide
    `LaneVec m (Option Block)` vectors, padding inactive lanes and trailing rounds with `none`. -/
def transposeLanes {Block : Type} (m : LaneSpec) (streams : List (List Block)) :
    List (LaneVec m (Option Block)) :=
  let maxLen := maxStreamLen streams
  (List.range maxLen).map fun t =>
    fun l =>
      match streams[l.val]? with
      | some bs => bs[t]?
      | none => none

/-- Execute one SIMD group of `≤ m.lanes` block streams via `parSponge m` and
    extract the active lane outputs in order. -/
def runLaneGroup {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  let vecOut := parSponge m init (absorbOpt absorbBlock) squeeze (transposeLanes m streams)
  (List.finRange m.lanes).filterMap fun l =>
    if l.val < streams.length then some (vecOut l) else none

private theorem runLaneGroup_eq_map_refSponge {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) (hlen : streams.length ≤ m.lanes) :
    runLaneGroup m init absorbBlock squeeze streams =
      streams.map (refSponge init absorbBlock squeeze) := by
  unfold runLaneGroup
  have hlane : ∀ (l : Fin m.lanes) (hl : l.val < streams.length),
      parSponge m init (absorbOpt absorbBlock) squeeze (transposeLanes m streams) l =
        refSponge init absorbBlock squeeze streams[l.val] := by
    intro l hl
    rw [b1_par_sponge_lane_projection]
    unfold transposeLanes refSponge
    rw [List.map_map]
    have hcongr :
        List.map ((fun blk : LaneVec m (Option Block) => blk l) ∘
          fun t (j : Fin m.lanes) => match streams[j.val]? with | some bs => bs[t]? | none => none)
          (List.range (maxStreamLen streams)) =
        (List.range (maxStreamLen streams)).map (fun t => streams[l.val][t]?) := by
      apply List.map_congr_left
      intro t _
      simp [Function.comp_apply, List.getElem?_eq_getElem hl]
    rw [hcongr]
    have hle : streams[l.val].length ≤ maxStreamLen streams :=
      maxStreamLen_ge streams streams[l.val] (List.getElem_mem hl)
    rw [foldl_absorbOpt_pad absorbBlock streams[l.val] (maxStreamLen streams) hle init]
  -- Evaluate filterMap over finRange m.lanes
  have hfm : ∀ (xs : List (Fin m.lanes)),
      (xs.filterMap fun l =>
        if l.val < streams.length then
          some (parSponge m init (absorbOpt absorbBlock) squeeze (transposeLanes m streams) l)
        else none) =
      (xs.filterMap fun l =>
        if hl : l.val < streams.length then
          some (refSponge init absorbBlock squeeze streams[l.val])
        else none) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filterMap_cons]
      by_cases ha : a.val < streams.length
      · simp only [ha, ↓reduceDIte, ↓reduceIte, hlane a ha, ih]
      · simp only [ha, ↓reduceDIte, ↓reduceIte, ih]
  rw [hfm]
  -- Show filterMap over finRange m.lanes produces streams.map (refSponge ...)
  have hgen : ∀ (k : Nat) (hk : k ≤ m.lanes),
      ((List.finRange m.lanes).take k).filterMap (fun l =>
        if hl : l.val < streams.length then
          some (refSponge init absorbBlock squeeze streams[l.val])
        else none) =
      (streams.take k).map (refSponge init absorbBlock squeeze) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have htake_fin : (List.finRange m.lanes).take (k + 1) =
          (List.finRange m.lanes).take k ++ [⟨k, hk⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.getElem_take, List.getElem_finRange, List.getElem_append,
            List.length_take, List.length_finRange, List.getElem_singleton]
          simp only [List.length_take, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
          split
          · next hlt => rfl
          · next hge =>
            have hi : i = k := by omega
            subst hi; rfl
      rw [htake_fin, List.filterMap_append, ih (by omega)]
      simp only [List.filterMap_cons, List.filterMap_nil]
      by_cases hks : k < streams.length
      · simp only [hks, ↓reduceDIte]
        have htake_s : streams.take (k + 1) = streams.take k ++ [streams[k]] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_take, List.getElem_append, List.length_take,
              List.getElem_singleton]
            simp only [List.length_take, List.length_append, List.length_singleton] at hi1 hi2
            split
            · next hlt => rfl
            · next hge =>
              have hi : i = k := by omega
              subst hi; rfl
        rw [htake_s, List.map_append, List.map_singleton]
      · simp only [hks, ↓reduceDIte, List.append_nil]
        have hge : streams.length ≤ k := Nat.le_of_not_lt hks
        rw [List.take_of_length_le hge, List.take_of_length_le (by omega)]
  have hfull := hgen m.lanes (Nat.le_refl _)
  rw [List.take_of_length_le (by simp), List.take_of_length_le hlen] at hfull
  exact hfull

/-- Run `parSponge m` across an arbitrary-length list of variable-length block streams
    by chunking into groups of `m.lanes` and concatenating the lane-group outputs. -/
def runLaneBatched {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  ((chunkList m.lanes m.lanes_pos streams).map (runLaneGroup m init absorbBlock squeeze)).flatten

private theorem runLaneBatched_eq_map_refSponge {State Block Out : Type} (m : LaneSpec)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) :
    runLaneBatched m init absorbBlock squeeze streams =
      streams.map (refSponge init absorbBlock squeeze) := by
  unfold runLaneBatched
  have hmap :
      (chunkList m.lanes m.lanes_pos streams).map (runLaneGroup m init absorbBlock squeeze) =
      (chunkList m.lanes m.lanes_pos streams).map (fun g => g.map (refSponge init absorbBlock squeeze)) := by
    apply List.map_congr_left
    intro g hg
    exact runLaneGroup_eq_map_refSponge m init absorbBlock squeeze g
      (chunkList_mem_length_le m.lanes m.lanes_pos streams g hg)
  rw [hmap, ← List.map_flatten, chunkList_flatten]

/-! ## D1: Split-Step WOTS+ & Group-by-PK `verify_batch_each` (No `hbatch` Assumption) -/

/-- Run a single WOTS+ chain from `start` for `steps` iterations of `f`. -/
def runChain {Node : Type} (f : Nat → Node → Node) : Nat → Nat → Node → Node
  | _, 0, x => x
  | start, s + 1, x => runChain f (start + 1) s (f start x)

/-- **D1 Theorem 1 (Split-step invariance for counting-sorted WOTS+):**
    Advancing a chain by `d` steps (the group minimum remaining steps) and then by `r` more
    steps produces the exact same node as running `d + r` steps in one serial loop. -/
theorem d1_wots_chain_split_equiv_serial {Node : Type} (f : Nat → Node → Node)
    (start d r : Nat) (x : Node) :
    runChain f (start + d) r (runChain f start d x) = runChain f start (d + r) x := by
  induction d generalizing start x with
  | zero => simp [runChain]
  | succ d ih =>
    simp only [runChain, Nat.succ_add]
    have h := ih (start + 1) (f start x)
    have hadd : start + 1 + d = start + (d + 1) := by omega
    rw [hadd] at h
    exact h

/-- A single verification input item `(pk, msg, ctx, sig)`. -/
structure BatchItem (Pk Msg Sig : Type) where
  pk : Pk
  msg : Msg
  ctx : List UInt8
  sig : Sig

/-- Explicit SLH-DSA verification operations parameterized by key, message, signature,
    sponge state/block, and tree node types. -/
structure VerifyOps (Pk Msg Sig State Block Node : Type) where
  pkRoot : Pk → Node
  spongeInit : Pk → State
  absorbBlock : State → Block → State
  squeeze : State → Node
  itemBlocks : Pk → Msg → List UInt8 → Sig → List Block
  chainStep : Pk → Nat → Node → Node
  /-- WOTS+ chain parameters `(start, d, r)` where scalar runs `d + r` steps
      and batch splits into `d` then `r` steps. -/
  chainSplit : Pk → Msg → List UInt8 → Sig → Nat × Nat × Nat
  combineRoot : Pk → Node → Node → Node

/-- Scalar verification core for a single item with valid context length. -/
def verifyItemCore {Pk Msg Sig State Block Node : Type} [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node)
    (it : BatchItem Pk Msg Sig) : Bool :=
  let spongeOut := refSponge (ops.spongeInit it.pk) ops.absorbBlock ops.squeeze
    (ops.itemBlocks it.pk it.msg it.ctx it.sig)
  let (start, d, r) := ops.chainSplit it.pk it.msg it.ctx it.sig
  let chainOut := runChain (ops.chainStep it.pk) start (d + r) spongeOut
  let candRoot := ops.combineRoot it.pk spongeOut chainOut
  decide (candRoot = ops.pkRoot it.pk)

/-- Scalar verification with FIPS 205 context-length guard (`ctx.length ≤ 255`). -/
def verifyItemScalar {Pk Msg Sig State Block Node : Type} [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node)
    (it : BatchItem Pk Msg Sig) : Bool :=
  if it.ctx.length > 255 then false else verifyItemCore ops it

/-- Tag list elements with their consecutive slot indices starting from `base`. -/
def zipFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | base, a :: rest => (base, a) :: zipFrom (base + 1) rest

/-- Insert an indexed entry into a group-by-PK association list, preserving PK group
    uniqueness and append order within each PK bucket. -/
def insertByPk {Pk α : Type} [DecidableEq Pk] (pk : Pk) (entry : α) :
    List (Pk × List α) → List (Pk × List α)
  | [] => [(pk, [entry])]
  | (k, xs) :: rest =>
    if k = pk then (k, xs ++ [entry]) :: rest
    else (k, xs) :: insertByPk pk entry rest

/-- Partition indexed items into PK buckets: each bucket `(pk, entries)` collects all
    valid-context items sharing `pk`. -/
def groupByPk {Pk Msg Sig : Type} [DecidableEq Pk]
    (entries : List (Nat × BatchItem Pk Msg Sig)) :
    List (Pk × List (Nat × BatchItem Pk Msg Sig)) :=
  entries.foldl (fun acc e => insertByPk e.2.pk e acc) []

/-- Explicit batched verifier for a single PK bucket: runs `parSponge m` across lanes
    sharing `ops.spongeInit pk`, executes split-step WOTS+ chains (`d` then `r`),
    and compares every lane's root against the shared `ops.pkRoot pk`. -/
def verifyPkGroup {Pk Msg Sig State Block Node : Type} [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node) (m : LaneSpec)
    (pk : Pk) (entries : List (Nat × BatchItem Pk Msg Sig)) : List (Nat × Bool) :=
  let streams := entries.map (fun e => ops.itemBlocks pk e.2.msg e.2.ctx e.2.sig)
  let spongeOuts := runLaneBatched m (ops.spongeInit pk) ops.absorbBlock ops.squeeze streams
  let expectedRoot := ops.pkRoot pk
  (entries.zip spongeOuts).map fun (e, spongeOut) =>
    let (start, d, r) := ops.chainSplit pk e.2.msg e.2.ctx e.2.sig
    let mid := runChain (ops.chainStep pk) start d spongeOut
    let chainOut := runChain (ops.chainStep pk) (start + d) r mid
    let candRoot := ops.combineRoot pk spongeOut chainOut
    (e.1, decide (candRoot = expectedRoot))

/-- Look up slot `i` in scattered `(index, bool)` pairs; absent (oversized-context)
    slots default to `false`. -/
def lookupSlot (results : List (Nat × Bool)) (i : Nat) : Bool :=
  match results.find? (fun p => p.1 == i) with
  | some (_, b) => b
  | none => false

/-- Verify one chunk of up to 16 items by filtering valid-context items, grouping by PK,
    running the explicit PK-group lane-batched verifier, and scattering results back by index. -/
def verifyGroup {Pk Msg Sig State Block Node : Type} [DecidableEq Pk] [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node) (m : LaneSpec)
    (group : List (BatchItem Pk Msg Sig)) : List Bool :=
  let validEntries := (zipFrom 0 group).filter (fun e => decide (e.2.ctx.length ≤ 255))
  let pkBuckets := groupByPk validEntries
  let results := (pkBuckets.map (fun b => verifyPkGroup ops m b.1 b.2)).flatten
  (List.range group.length).map (lookupSlot results)

/-- Explicit 16-item chunked, group-by-PK `verify_batch_each_with_context`. -/
def verifyBatchEach {Pk Msg Sig State Block Node : Type} [DecidableEq Pk] [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node) (m : LaneSpec)
    (items : List (BatchItem Pk Msg Sig)) : List Bool :=
  ((chunkList 16 (by decide) items).map (verifyGroup ops m)).flatten

private theorem verifyPkGroup_eq_map {Pk Msg Sig State Block Node : Type} [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node) (m : LaneSpec)
    (pk : Pk) (entries : List (Nat × BatchItem Pk Msg Sig))
    (hpk : ∀ e ∈ entries, e.2.pk = pk) :
    verifyPkGroup ops m pk entries =
      entries.map (fun e => (e.1, verifyItemCore ops e.2)) := by
  unfold verifyPkGroup
  dsimp only
  rw [runLaneBatched_eq_map_refSponge]
  have hzip_map : ∀ {α β γ : Type} (xs : List α) (f : α → β) (g : α × β → γ),
      (xs.zip (xs.map f)).map g = xs.map (fun x => g (x, f x)) := by
    intro α β γ xs f g
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [List.map_map, hzip_map]
  apply List.map_congr_left
  intro e he
  have hpk_e : e.2.pk = pk := hpk e he
  subst hpk_e
  simp only [Function.comp_apply, verifyItemCore, d1_wots_chain_split_equiv_serial]

private theorem mem_insertByPk_iff {Pk α : Type} [DecidableEq Pk]
    (pk : Pk) (entry : α) (acc : List (Pk × List α))
    (hacc_pk : ∀ b ∈ acc, ∀ x ∈ b.2, True) :
    ∀ p, (∃ b ∈ insertByPk pk entry acc, p ∈ b.2) ↔ (p = entry ∨ ∃ b ∈ acc, p ∈ b.2) := by
  intro p
  induction acc with
  | nil =>
    simp [insertByPk]
  | cons hd tl ih =>
    rcases hd with ⟨k, xs⟩
    unfold insertByPk
    by_cases hkeq : k = pk
    · simp only [hkeq, ↓reduceIte, List.mem_cons, exists_eq_or_imp, List.mem_append,
        List.not_mem_nil, or_false]
      constructor
      · rintro ((hxs | rfl) | hrest)
        · exact Or.inr (Or.inl hxs)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrest)
      · rintro (rfl | hxs | hrest)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl hxs)
        · exact Or.inr hrest
    · simp only [hkeq, ↓reduceIte, List.mem_cons, exists_eq_or_imp]
      have htl := ih (fun b hb => hacc_pk b (List.mem_cons_of_mem _ hb))
      rw [htl]
      constructor
      · rintro (hxs | rfl | hrest)
        · exact Or.inr (Or.inl hxs)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrest)
      · rintro (rfl | hxs | hrest)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hrest)

private theorem insertByPk_bucket_pk {Pk Msg Sig : Type} [DecidableEq Pk]
    (entry : Nat × BatchItem Pk Msg Sig)
    (acc : List (Pk × List (Nat × BatchItem Pk Msg Sig)))
    (hacc : ∀ b ∈ acc, ∀ e ∈ b.2, e.2.pk = b.1) :
    ∀ b ∈ insertByPk entry.2.pk entry acc, ∀ e ∈ b.2, e.2.pk = b.1 := by
  induction acc with
  | nil =>
    intro b hb e he
    simp [insertByPk] at hb
    subst hb
    simp at he
    subst he
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, xs⟩
    intro b hb e he
    unfold insertByPk at hb
    by_cases hkeq : k = entry.2.pk
    · simp only [hkeq, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with hxs | rfl
        · exact hkeq ▸ hacc (k, xs) (List.mem_cons_self ..) e hxs
        · rfl
      · exact hacc b (List.mem_cons_of_mem _ hmem) e he
    · simp only [hkeq, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact hacc (k, xs) (List.mem_cons_self ..) e he
      · exact ih (fun b' hb' => hacc b' (List.mem_cons_of_mem _ hb')) b hmem e he

private theorem groupByPk_props {Pk Msg Sig : Type} [DecidableEq Pk]
    (entries : List (Nat × BatchItem Pk Msg Sig)) :
    (∀ b ∈ groupByPk entries, ∀ e ∈ b.2, e.2.pk = b.1) ∧
    (∀ e, (∃ b ∈ groupByPk entries, e ∈ b.2) ↔ e ∈ entries) := by
  unfold groupByPk
  have haux : ∀ (es : List (Nat × BatchItem Pk Msg Sig))
      (acc : List (Pk × List (Nat × BatchItem Pk Msg Sig))),
      (∀ b ∈ acc, ∀ e ∈ b.2, e.2.pk = b.1) →
      (∀ b ∈ es.foldl (fun a e => insertByPk e.2.pk e a) acc, ∀ e ∈ b.2, e.2.pk = b.1) ∧
      (∀ e, (∃ b ∈ es.foldl (fun a e => insertByPk e.2.pk e a) acc, e ∈ b.2) ↔
        (e ∈ es ∨ ∃ b ∈ acc, e ∈ b.2)) := by
    intro es
    induction es with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun e => by simp⟩
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hacc' := insertByPk_bucket_pk x acc hacc
      have ⟨h1, h2⟩ := ih (insertByPk x.2.pk x acc) hacc'
      refine ⟨h1, fun e => ?_⟩
      rw [h2 e, mem_insertByPk_iff x.2.pk x acc (fun _ _ _ _ => trivial) e]
      simp only [List.mem_cons]
      constructor
      · rintro (hrest | rfl | hacc_m)
        · exact Or.inl (Or.inr hrest)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc_m
      · rintro ((rfl | hrest) | hacc_m)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hrest
        · exact Or.inr (Or.inr hacc_m)
  have ⟨h1, h2⟩ := haux entries [] (fun _ h => by cases h)
  exact ⟨h1, fun e => by simpa using h2 e⟩

private theorem mem_zipFrom_iff {α : Type} (base : Nat) (xs : List α) (i : Nat) (a : α) :
    (i, a) ∈ zipFrom base xs ↔ ∃ h : i - base < xs.length, base ≤ i ∧ xs[i - base] = a := by
  induction xs generalizing base with
  | nil =>
    simp [zipFrom]
  | cons x rest ih =>
    simp only [zipFrom, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | htl)
      · exact ⟨by simp, Nat.le_refl _, by simp⟩
      · rcases (ih (base + 1)).mp htl with ⟨hlt, hle, hget⟩
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        refine ⟨by simp; omega, by omega, ?_⟩
        simp [hsub, hget]
    · rintro ⟨hlt, hle, hget⟩
      by_cases heq : i = base
      · left
        subst heq
        simp at hget
        exact ⟨rfl, hget.symm⟩
      · right
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        have hlt' : i - (base + 1) < rest.length := by simp at hlt; omega
        simp [hsub] at hget
        exact (ih (base + 1)).mpr ⟨hlt', by omega, hget⟩

private theorem find_eq_some_of_unique_key {β : Type} (xs : List (Nat × β)) (k : Nat) (v : β)
    (hmem : (k, v) ∈ xs) (huniq : ∀ v', (k, v') ∈ xs → v' = v) :
    xs.find? (fun p => p.1 == k) = some (k, v) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.find?]
    by_cases hkk : k' = k
    · subst hkk
      simp only [beq_self_eq_true]
      have hv : v' = v := huniq v' (List.mem_cons_self ..)
      rw [hv]
    · have hbeq : (k' == k) = false := beq_false_of_ne hkk
      simp only [hbeq]
      cases hmem with
      | head => exact absurd rfl hkk
      | tail _ htl => exact ih htl (fun w hw => huniq w (List.mem_cons_of_mem _ hw))

private theorem find_eq_none_of_not_mem_key {β : Type} (xs : List (Nat × β)) (k : Nat)
    (hnot : ∀ v, (k, v) ∉ xs) :
    xs.find? (fun p => p.1 == k) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.find?]
    have hne : k' ≠ k := fun h => hnot v' (h ▸ List.mem_cons_self ..)
    have hbeq : (k' == k) = false := beq_false_of_ne hne
    simp only [hbeq]
    exact ih (fun w hw => hnot w (List.mem_cons_of_mem _ hw))

/-- **D1 Theorem 2 (Genuine Group-by-PK Batch Verification Equivalence):**
    Chunked 16-item `verify_batch_each_with_context` with context-length filtering,
    explicit PK-bucket grouping, lane-batched `parSponge` + split-step WOTS+ execution,
    and index scattering matches scalar `verifyItemScalar` element-by-element with
    NO external `hbatch` hypothesis. -/
theorem d1_verify_batch_each_equiv_scalar
    {Pk Msg Sig State Block Node : Type} [DecidableEq Pk] [DecidableEq Node]
    (ops : VerifyOps Pk Msg Sig State Block Node) (m : LaneSpec)
    (items : List (BatchItem Pk Msg Sig)) :
    verifyBatchEach ops m items = items.map (verifyItemScalar ops) := by
  unfold verifyBatchEach
  have hgroup : ∀ g : List (BatchItem Pk Msg Sig),
      verifyGroup ops m g = g.map (verifyItemScalar ops) := by
    intro g
    unfold verifyGroup
    dsimp only
    let validEntries := (zipFrom 0 g).filter (fun e => decide (e.2.ctx.length ≤ 255))
    let pkBuckets := groupByPk validEntries
    let results := (pkBuckets.map (fun b => verifyPkGroup ops m b.1 b.2)).flatten
    have ⟨hbucket_pk, hbucket_mem⟩ := groupByPk_props validEntries
    have hres_mem : ∀ (i : Nat) (b : Bool),
        (i, b) ∈ results ↔
        ∃ it : BatchItem Pk Msg Sig, (i, it) ∈ validEntries ∧ b = verifyItemCore ops it := by
      intro i b
      simp only [results, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨sub, ⟨bucket, hbm, rfl⟩, hib⟩
        rw [verifyPkGroup_eq_map ops m bucket.1 bucket.2 (hbucket_pk bucket hbm)] at hib
        simp only [List.mem_map] at hib
        rcases hib with ⟨⟨j, it⟩, hje, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨it, (hbucket_mem (j, it)).mp ⟨bucket, hbm, hje⟩, rfl⟩
      · rintro ⟨it, hit, rfl⟩
        rcases (hbucket_mem (i, it)).mpr hit with ⟨bucket, hbm, hbe⟩
        refine ⟨verifyPkGroup ops m bucket.1 bucket.2, ⟨bucket, hbm, rfl⟩, ?_⟩
        rw [verifyPkGroup_eq_map ops m bucket.1 bucket.2 (hbucket_pk bucket hbm)]
        exact List.mem_map.mpr ⟨(i, it), hbe, rfl⟩
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      have hig : i < g.length := by simp at hi1; exact hi1
      unfold lookupSlot verifyItemScalar
      by_cases hgt : g[i].ctx.length > 255
      · simp only [hgt, ↓reduceIte]
        have hnone : results.find? (fun p => p.1 == i) = none := by
          apply find_eq_none_of_not_mem_key
          intro v hv
          rcases (hres_mem i v).mp hv with ⟨it, hit, _⟩
          have ⟨hzip, hle⟩ := List.mem_filter.mp hit
          rcases (mem_zipFrom_iff 0 g i it).mp hzip with ⟨_, _, hget⟩
          simp only [Nat.sub_zero] at hget
          subst hget
          have hle' : g[i].ctx.length ≤ 255 := of_decide_eq_true hle
          omega
        rw [hnone]
      · simp only [hgt, ↓reduceIte]
        have hle : g[i].ctx.length ≤ 255 := by omega
        have hmem_valid : (i, g[i]) ∈ validEntries := by
          apply List.mem_filter.mpr
          refine ⟨(mem_zipFrom_iff 0 g i g[i]).mpr ⟨by simpa using hig, Nat.zero_le _, by simp⟩,
                  decide_eq_true hle⟩
        have hmem_res : (i, verifyItemCore ops g[i]) ∈ results :=
          (hres_mem i (verifyItemCore ops g[i])).mpr ⟨g[i], hmem_valid, rfl⟩
        have huniq : ∀ v', (i, v') ∈ results → v' = verifyItemCore ops g[i] := by
          intro v' hv'
          rcases (hres_mem i v').mp hv' with ⟨it, hit, rfl⟩
          have hzip := (List.mem_filter.mp hit).1
          rcases (mem_zipFrom_iff 0 g i it).mp hzip with ⟨_, _, hget⟩
          simp only [Nat.sub_zero] at hget
          rw [hget]
        rw [find_eq_some_of_unique_key results i (verifyItemCore ops g[i]) hmem_res huniq]
  have hmap : (chunkList 16 (by decide) items).map (verifyGroup ops m) =
      (chunkList 16 (by decide) items).map (fun g => g.map (verifyItemScalar ops)) :=
    List.map_congr_left (fun g _ => hgroup g)
  rw [hmap, ← List.map_flatten, chunkList_flatten]

/-! ## D2: 7-Key Sibling Batching at Auth Heights 0–2 -/

/-- Recursive Merkle tree node `xmss_node` for heights `0, 1, 2, ...`. -/
def xmssNode {Node : Type} (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node) :
    Nat → Nat → Node
  | node, 0 => leaf node
  | node, h + 1 =>
    hashPair (h + 1) node
      (xmssNode leaf hashPair (2 * node) h)
      (xmssNode leaf hashPair (2 * node + 1) h)

/-- D2 7-key sibling batch for heights `0..=2`: generates all 7 sibling leaves in one batch,
    hashes the 3 height-1 parents together, and hashes height 2. -/
def batch7AuthLow {Node : Type} (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node)
    (idx : Nat) : Node × Node × Node :=
  let sib0 := idx ^^^ 1
  let sib1 := (idx >>> 1) ^^^ 1
  let sib2 := (idx >>> 2) ^^^ 1
  let l0 := leaf sib0
  let l1 := leaf (2 * sib1)
  let l2 := leaf (2 * sib1 + 1)
  let l3 := leaf (4 * sib2)
  let l4 := leaf (4 * sib2 + 1)
  let l5 := leaf (4 * sib2 + 2)
  let l6 := leaf (4 * sib2 + 3)
  let a1 := hashPair 1 sib1 l1 l2
  let p2l := hashPair 1 (2 * sib2) l3 l4
  let p2r := hashPair 1 (2 * sib2 + 1) l5 l6
  let a2 := hashPair 2 sib2 p2l p2r
  (l0, a1, a2)

/-- **D2 Theorem:** The 7-key sibling batch computes the exact same `(auth[0], auth[1], auth[2])`
    triple as three separate calls to `xmss_node`. -/
theorem d2_batch7_siblings_equiv_xmss_node {Node : Type}
    (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node) (idx : Nat) :
    batch7AuthLow leaf hashPair idx =
      (xmssNode leaf hashPair (idx ^^^ 1) 0,
       xmssNode leaf hashPair ((idx >>> 1) ^^^ 1) 1,
       xmssNode leaf hashPair ((idx >>> 2) ^^^ 1) 2) := by
  have h4 : ∀ n : Nat, 2 * (2 * n) = 4 * n := fun n => by omega
  have h42 : ∀ n : Nat, 2 * (2 * n + 1) = 4 * n + 2 := fun n => by omega
  simp only [batch7AuthLow, xmssNode, h4, h42]

/-! ## D3: `HypertreeCache` Bottom-Up Construction, Wire-Byte Identity & Corruption Safety -/

/-- Flattened level offset in `HypertreeCache`: `2^(H'+1) - 2^(H'+1-h)`. -/
def cacheLevelOffset (hPrime h : Nat) : Nat :=
  2 ^ (hPrime + 1) - 2 ^ (hPrime + 1 - h)

/-- **D3 Theorem 1 (Cache indexing bounds):** For every height `h ≤ H'` and node index
    `idx < 2^(H' - h)`, `cacheLevelOffset H' h + idx < 2^(H' + 1) - 1`. -/
theorem d3_level_offset_in_bounds (hPrime h idx : Nat)
    (hh : h ≤ hPrime) (hidx : idx < 2 ^ (hPrime - h)) :
    cacheLevelOffset hPrime h + idx < 2 ^ (hPrime + 1) - 1 := by
  unfold cacheLevelOffset
  have hsub : hPrime + 1 - h = (hPrime - h) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ (hPrime - h) := Nat.one_le_two_pow
  have hle : 2 ^ (hPrime - h) * 2 ≤ 2 ^ (hPrime + 1) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **D3 Theorem 2 (Cache indexing injectivity):** Distinct `(h, idx)` pairs map to distinct
    slots in the flattened tree array (zero aliasing between levels or siblings). -/
theorem d3_level_offset_injective (hPrime h1 idx1 h2 idx2 : Nat)
    (hh1 : h1 ≤ hPrime) (hi1 : idx1 < 2 ^ (hPrime - h1))
    (hh2 : h2 ≤ hPrime) (hi2 : idx2 < 2 ^ (hPrime - h2))
    (heq : cacheLevelOffset hPrime h1 + idx1 = cacheLevelOffset hPrime h2 + idx2) :
    h1 = h2 ∧ idx1 = idx2 := by
  by_cases hcmp : h1 = h2
  · subst hcmp
    exact ⟨rfl, Nat.add_left_cancel heq⟩
  · exfalso
    have hlt_case : ∀ a ia b ib, a < b → b ≤ hPrime → ia < 2 ^ (hPrime - a) →
        cacheLevelOffset hPrime a + ia < cacheLevelOffset hPrime b + ib := by
      intro a ia b ib hab hbh hia
      unfold cacheLevelOffset
      have ha1 : hPrime + 1 - a = (hPrime - a) + 1 := by omega
      have hpow : 2 ^ (hPrime + 1 - b) ≤ 2 ^ (hPrime - a) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle_tot : 2 ^ (hPrime + 1 - a) ≤ 2 ^ (hPrime + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [ha1, Nat.pow_succ] at hle_tot ⊢
      omega
    rcases Nat.lt_or_gt_of_ne hcmp with h12 | h21
    · have := hlt_case h1 idx1 h2 idx2 h12 hh2 hi1; omega
    · have := hlt_case h2 idx2 h1 idx1 h21 hh1 hi2; omega

/-- Populate level `0` (all `2^hPrime` leaves) into the flattened cache buffer. -/
def writeLeaves {Node : Type} (leaf : Nat → Node) (hPrime : Nat) (buf : Nat → Node) : Nat → Node :=
  fun slot => if slot < 2 ^ hPrime then leaf slot else buf slot

/-- Populate level `level` (`1 ≤ level ≤ hPrime`) by hashing adjacent child pairs from
    level `level - 1` already stored in `buf`, matching `HypertreeCache::precompute`. -/
def writeParentLevel {Node : Type} (hashPair : Nat → Nat → Node → Node → Node)
    (hPrime level : Nat) (buf : Nat → Node) : Nat → Node :=
  let childOff := cacheLevelOffset hPrime (level - 1)
  let parentOff := cacheLevelOffset hPrime level
  let parentCount := 2 ^ (hPrime - level)
  fun slot =>
    if parentOff ≤ slot ∧ slot < parentOff + parentCount then
      let k := slot - parentOff
      hashPair level k (buf (childOff + 2 * k)) (buf (childOff + 2 * k + 1))
    else
      buf slot

/-- Construct levels `0..=maxLevel` of a flattened XMSS tree cache bottom-up. -/
def buildTreeCacheUpTo {Node : Type} (defaultNode : Node) (leaf : Nat → Node)
    (hashPair : Nat → Nat → Node → Node → Node) (hPrime : Nat) : Nat → (Nat → Node)
  | 0 => writeLeaves leaf hPrime (fun _ => defaultNode)
  | l + 1 =>
    writeParentLevel hashPair hPrime (l + 1)
      (buildTreeCacheUpTo defaultNode leaf hashPair hPrime l)

/-- Full bottom-up construction of a flattened XMSS tree cache of height `hPrime`. -/
def buildTreeCache {Node : Type} (defaultNode : Node) (leaf : Nat → Node)
    (hashPair : Nat → Nat → Node → Node → Node) (hPrime : Nat) : Nat → Node :=
  buildTreeCacheUpTo defaultNode leaf hashPair hPrime hPrime

private theorem buildTreeCacheUpTo_invariant {Node : Type}
    (defaultNode : Node) (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node)
    (hPrime : Nat) :
    ∀ (maxLevel : Nat), maxLevel ≤ hPrime →
      ∀ h k, h ≤ maxLevel → k < 2 ^ (hPrime - h) →
        buildTreeCacheUpTo defaultNode leaf hashPair hPrime maxLevel
          (cacheLevelOffset hPrime h + k) = xmssNode leaf hashPair k h := by
  intro maxLevel
  induction maxLevel with
  | zero =>
    intro _ h k hh hk
    have hh0 : h = 0 := Nat.le_zero.mp hh
    subst hh0
    have hk' : k < 2 ^ hPrime := by simpa using hk
    simp only [buildTreeCacheUpTo, writeLeaves, cacheLevelOffset, Nat.sub_zero, Nat.sub_self,
      Nat.zero_add, hk', ↓reduceIte, xmssNode]
  | succ l ih =>
    intro hl1 h k hh hk
    simp only [buildTreeCacheUpTo, writeParentLevel]
    by_cases hhl : h = l + 1
    · subst hhl
      have hin : cacheLevelOffset hPrime (l + 1) ≤ cacheLevelOffset hPrime (l + 1) + k ∧
          cacheLevelOffset hPrime (l + 1) + k < cacheLevelOffset hPrime (l + 1) + 2 ^ (hPrime - (l + 1)) := by
        omega
      simp only [hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      have hpow : 2 ^ (hPrime - l) = 2 * 2 ^ (hPrime - (l + 1)) := by
        have hsub : hPrime - l = (hPrime - (l + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have h2k : 2 * k < 2 ^ (hPrime - l) := by omega
      have h2k1 : 2 * k + 1 < 2 ^ (hPrime - l) := by omega
      rw [Nat.add_assoc (cacheLevelOffset hPrime l) (2 * k) 1]
      rw [ih (by omega) l (2 * k) (Nat.le_refl _) h2k,
          ih (by omega) l (2 * k + 1) (Nat.le_refl _) h2k1]
      rfl
    · have hlt : h ≤ l := by omega
      have hnot : ¬ (cacheLevelOffset hPrime (l + 1) ≤ cacheLevelOffset hPrime h + k ∧
          cacheLevelOffset hPrime h + k < cacheLevelOffset hPrime (l + 1) + 2 ^ (hPrime - (l + 1))) := by
        intro ⟨hge, hlt'⟩
        let j := cacheLevelOffset hPrime h + k - cacheLevelOffset hPrime (l + 1)
        have hj : j < 2 ^ (hPrime - (l + 1)) := by omega
        have heq : cacheLevelOffset hPrime h + k = cacheLevelOffset hPrime (l + 1) + j := by omega
        have ⟨hheq, _⟩ := d3_level_offset_injective hPrime h k (l + 1) j
          (by omega) hk hl1 hj heq
        exact hhl hheq
      simp only [hnot, ↓reduceIte]
      exact ih (by omega) h k hlt hk

/-- **D3 Cache-Validity Invariant (Proved from Construction):**
    Every valid slot `cacheLevelOffset hPrime h + k` in `buildTreeCache` holds the exact
    Merkle node `xmssNode leaf hashPair k h`. -/
theorem d3_buildTreeCache_invariant {Node : Type}
    (defaultNode : Node) (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node)
    (hPrime h k : Nat) (hh : h ≤ hPrime) (hk : k < 2 ^ (hPrime - h)) :
    buildTreeCache defaultNode leaf hashPair hPrime (cacheLevelOffset hPrime h + k) =
      xmssNode leaf hashPair k h :=
  buildTreeCacheUpTo_invariant defaultNode leaf hashPair hPrime hPrime (Nat.le_refl _) h k hh hk

/-- Climb a Merkle authentication path starting from height `startH` and node index `idx`. -/
def climbAuth {Node : Type} (hashPair : Nat → Nat → Node → Node → Node) :
    Nat → Nat → Node → List Node → Node
  | _, _, node, [] => node
  | startH, idx, node, sib :: rest =>
    let parent :=
      if idx % 2 = 0 then
        hashPair (startH + 1) (idx / 2) node sib
      else
        hashPair (startH + 1) (idx / 2) sib node
    climbAuth hashPair (startH + 1) (idx / 2) parent rest

/-- Compute the authentication path for leaf `idx` from scratch via `xmssNode`. -/
def authPathFromScratch {Node : Type} (leaf : Nat → Node)
    (hashPair : Nat → Nat → Node → Node → Node) (hPrime idx : Nat) : List Node :=
  (List.range hPrime).map (fun h => xmssNode leaf hashPair ((idx / 2 ^ h) ^^^ 1) h)

/-- Read the authentication path for leaf `idx` from a flattened `HypertreeCache` array. -/
def authPathFromCache {Node : Type} (cache : Nat → Node) (hPrime idx : Nat) : List Node :=
  (List.range hPrime).map (fun h => cache (cacheLevelOffset hPrime h + ((idx / 2 ^ h) ^^^ 1)))

private theorem xor_one_eq {n : Nat} :
    (if n % 2 = 0 then n ^^^ 1 = n + 1 else n ^^^ 1 = n - 1) := by
  have h1 : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp [Nat.testBit_zero]
        omega
      | succ k =>
        have h1k : (1 : Nat).testBit (k + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hlt1 : 1 < 2 ^ (k + 1) := by
            have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
          rw [Nat.div_eq_of_lt hlt1]; rfl
        have hadd : (n + 1).testBit (k + 1) = n.testBit (k + 1) := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have : (n + 1) / 2 ^ (k + 1) = n / 2 ^ (k + 1) := by
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have : (n + 1) / 2 = n / 2 := by omega
            rw [this]
          rw [this]
        simp [Nat.testBit_xor, h1k, hadd]
    · simp only [h, ↓reduceIte]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        simp [Nat.testBit_zero]
        omega
      | succ k =>
        have h1k : (1 : Nat).testBit (k + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hlt1 : 1 < 2 ^ (k + 1) := by
            have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
          rw [Nat.div_eq_of_lt hlt1]; rfl
        have hsub : (n - 1).testBit (k + 1) = n.testBit (k + 1) := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have : (n - 1) / 2 ^ (k + 1) = n / 2 ^ (k + 1) := by
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have : (n - 1) / 2 = n / 2 := by omega
            rw [this]
          rw [this]
        simp [Nat.testBit_xor, h1k, hsub]
  by_cases h : n % 2 = 0 <;> simp [h] at h1 ⊢ <;> exact h1

private theorem climbAuth_xmssNode {Node : Type} (leaf : Nat → Node)
    (hashPair : Nat → Nat → Node → Node → Node) :
    ∀ (rem startH idx : Nat),
      climbAuth hashPair startH idx (xmssNode leaf hashPair idx startH)
        ((List.range rem).map (fun d => xmssNode leaf hashPair ((idx / 2 ^ d) ^^^ 1) (startH + d))) =
      xmssNode leaf hashPair (idx / 2 ^ rem) (startH + rem) := by
  intro rem
  induction rem with
  | zero =>
    intro startH idx
    simp [climbAuth]
  | succ rem ih =>
    intro startH idx
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, climbAuth]
    have hstep :
        (if idx % 2 = 0 then
          hashPair (startH + 1) (idx / 2) (xmssNode leaf hashPair idx startH)
            (xmssNode leaf hashPair (idx ^^^ 1) startH)
        else
          hashPair (startH + 1) (idx / 2) (xmssNode leaf hashPair (idx ^^^ 1) startH)
            (xmssNode leaf hashPair idx startH)) =
        xmssNode leaf hashPair (idx / 2) (startH + 1) := by
      have hxor := xor_one_eq (n := idx)
      by_cases heven : idx % 2 = 0
      · simp only [heven, ↓reduceIte] at hxor ⊢
        have h0 : 2 * (idx / 2) = idx := by omega
        rw [hxor, xmssNode, h0]
      · simp only [heven, ↓reduceIte] at hxor ⊢
        have h0 : 2 * (idx / 2) = idx - 1 := by omega
        have h1 : idx - 1 + 1 = idx := by omega
        rw [hxor, xmssNode, h0, h1]
    rw [hstep]
    have hmap :
        List.map ((fun d => xmssNode leaf hashPair ((idx / 2 ^ d) ^^^ 1) (startH + d)) ∘ Nat.succ)
          (List.range rem) =
        (List.range rem).map (fun d => xmssNode leaf hashPair (((idx / 2) / 2 ^ d) ^^^ 1) ((startH + 1) + d)) := by
      apply List.map_congr_left
      intro d _
      simp only [Function.comp_apply]
      have hpow : idx / 2 ^ (d + 1) = (idx / 2) / 2 ^ d := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      have hadd : startH + (d + 1) = (startH + 1) + d := by omega
      rw [hpow, hadd]
    rw [hmap, ih (startH + 1) (idx / 2)]
    have hpow2 : (idx / 2) / 2 ^ rem = idx / 2 ^ (rem + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    have hadd2 : startH + 1 + rem = startH + (rem + 1) := by omega
    rw [hpow2, hadd2]

/-- **D3 Theorem 3 (Cache auth-path & root equivalence — NO `hcache` hypothesis):**
    Directly from bottom-up `buildTreeCache` construction, reading the authentication path
    for any leaf `idx < 2 ^ hPrime` equals computing it from scratch, climbing from
    `leaf idx` recovers `xmssNode 0 hPrime`, and the cached root slot equals `xmssNode 0 hPrime`. -/
theorem d3_sign_with_cache_equiv_sign {Node : Type}
    (defaultNode : Node) (leaf : Nat → Node) (hashPair : Nat → Nat → Node → Node → Node)
    (hPrime idx : Nat) (hidx : idx < 2 ^ hPrime) :
    let cache := buildTreeCache defaultNode leaf hashPair hPrime
    authPathFromCache cache hPrime idx = authPathFromScratch leaf hashPair hPrime idx ∧
    climbAuth hashPair 0 idx (leaf idx) (authPathFromCache cache hPrime idx) =
      xmssNode leaf hashPair 0 hPrime ∧
    cache (cacheLevelOffset hPrime hPrime) = xmssNode leaf hashPair 0 hPrime := by
  dsimp only
  have hpath : authPathFromCache (buildTreeCache defaultNode leaf hashPair hPrime) hPrime idx =
      authPathFromScratch leaf hashPair hPrime idx := by
    unfold authPathFromCache authPathFromScratch
    apply List.map_congr_left
    intro h hh
    have hlt : h < hPrime := List.mem_range.mp hh
    have hdiv_lt : idx / 2 ^ h < 2 ^ (hPrime - h) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)]
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      exact hidx
    have hsib_lt : (idx / 2 ^ h) ^^^ 1 < 2 ^ (hPrime - h) := by
      have hxor := xor_one_eq (n := idx / 2 ^ h)
      have heven_pow : 2 ^ (hPrime - h) % 2 = 0 := by
        have heq : hPrime - h = (hPrime - h - 1) + 1 := by omega
        rw [heq, Nat.pow_succ]
        omega
      by_cases he : (idx / 2 ^ h) % 2 = 0
      · simp only [he, ↓reduceIte] at hxor
        rw [hxor]
        generalize idx / 2 ^ h = a at hdiv_lt he ⊢
        generalize 2 ^ (hPrime - h) = b at hdiv_lt heven_pow ⊢
        omega
      · simp only [he, ↓reduceIte] at hxor
        rw [hxor]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv_lt
    exact d3_buildTreeCache_invariant defaultNode leaf hashPair hPrime h ((idx / 2 ^ h) ^^^ 1)
      (Nat.le_of_lt hlt) hsib_lt
  have hroot : buildTreeCache defaultNode leaf hashPair hPrime (cacheLevelOffset hPrime hPrime) =
      xmssNode leaf hashPair 0 hPrime := by
    have hinv := d3_buildTreeCache_invariant defaultNode leaf hashPair hPrime hPrime 0
      (Nat.le_refl _) (by simp)
    simpa only [Nat.add_zero] using hinv
  refine ⟨hpath, ?_, hroot⟩
  rw [hpath]
  have hclimb := climbAuth_xmssNode leaf hashPair hPrime 0 idx
  simp only [Nat.zero_add, xmssNode] at hclimb
  have hzero : idx / 2 ^ hPrime = 0 := Nat.div_eq_of_lt hidx
  rw [hzero] at hclimb
  exact hclimb

/-- **D4 Theorem 1 (WOTS+ chain table lookup equivalence):** Precomputing all 16 steps of
    chain `i` and looking up index `s ≤ 15` yields the exact same node as running `s`
    steps of `wots_sign`, and finishing from `s` to `15` recovers `table[15]` (`wots_pk`). -/
theorem d4_wots_chain_table_equiv_wots_sign {Node : Type} (f : Nat → Node → Node)
    (sk : Node) (s : Nat) (hs : s ≤ 15) :
    runChain f s (15 - s) (runChain f 0 s sk) = runChain f 0 15 sk := by
  have h := d1_wots_chain_split_equiv_serial f 0 s (15 - s) sk
  simp only [Nat.zero_add] at h
  have h15 : s + (15 - s) = 15 := by omega
  rw [h15] at h
  exact h

/-- Modeled XMSS signature at one hypertree layer: WOTS+ chain values plus auth path. -/
structure XmssSigModel (Node : Type) where
  wots : List Node
  auth : List Node
  deriving DecidableEq

/-- Parameters for multi-layer hypertree signing with and without `HypertreeCache`.
    WOTS+ signing and verification are built directly from `runChain` so consistency
    (`wotsPkFromSig (wotsSign ...) = wotsLeaf`) is proved rather than assumed. -/
structure HtParams (SkSeed Node : Type) where
  defaultNode : Node
  hPrime : Nat
  totalLayers : Nat
  wotsLen : Nat
  wotsSk : SkSeed → Nat → Nat → Nat → Nat → Node
  wotsF : Nat → Nat → Nat → Nat → Nat → Node → Node
  wotsDigest : Node → List Nat
  wotsDigest_len : ∀ m, (wotsDigest m).length = wotsLen
  wotsDigest_le : ∀ m d, d ∈ wotsDigest m → d ≤ 15
  wotsCompress : Nat → Nat → Nat → List Node → Node
  hashPair : Nat → Nat → Nat → Nat → Node → Node → Node

/-- WOTS+ leaf public key for `(layer, tree, leafIdx)` derived from `skSeed`. -/
def htWotsLeaf {SkSeed Node : Type} (P : HtParams SkSeed Node) (sk : SkSeed)
    (layer tree leafIdx : Nat) : Node :=
  let tips := (List.range P.wotsLen).map fun i =>
    runChain (P.wotsF layer tree leafIdx i) 0 15 (P.wotsSk sk layer tree leafIdx i)
  P.wotsCompress layer tree leafIdx tips

/-- WOTS+ signature on `msg` at `(layer, tree, leafIdx)`. -/
def htWotsSign {SkSeed Node : Type} (P : HtParams SkSeed Node) (sk : SkSeed)
    (layer tree leafIdx : Nat) (msg : Node) : List Node :=
  (List.range P.wotsLen).map fun i =>
    let d := (P.wotsDigest msg).getD i 0
    runChain (P.wotsF layer tree leafIdx i) 0 d (P.wotsSk sk layer tree leafIdx i)

/-- Reconstruct WOTS+ leaf public key from `sig` and `msg`. -/
def htWotsPkFromSig {SkSeed Node : Type} (P : HtParams SkSeed Node)
    (layer tree leafIdx : Nat) (sig : List Node) (msg : Node) : Node :=
  let tips := (List.range P.wotsLen).map fun i =>
    let d := (P.wotsDigest msg).getD i 0
    let s := sig.getD i P.defaultNode
    runChain (P.wotsF layer tree leafIdx i) d (15 - d) s
  P.wotsCompress layer tree leafIdx tips

private theorem htWotsPkFromSig_htWotsSign {SkSeed Node : Type}
    (P : HtParams SkSeed Node) (sk : SkSeed) (layer tree leafIdx : Nat) (msg : Node) :
    htWotsPkFromSig P layer tree leafIdx (htWotsSign P sk layer tree leafIdx msg) msg =
      htWotsLeaf P sk layer tree leafIdx := by
  unfold htWotsPkFromSig htWotsSign htWotsLeaf
  dsimp only
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < P.wotsLen := List.mem_range.mp hi
  have hgetS : ((List.range P.wotsLen).map fun j =>
      runChain (P.wotsF layer tree leafIdx j) 0 ((P.wotsDigest msg).getD j 0)
        (P.wotsSk sk layer tree leafIdx j)).getD i P.defaultNode =
      runChain (P.wotsF layer tree leafIdx i) 0 ((P.wotsDigest msg).getD i 0)
        (P.wotsSk sk layer tree leafIdx i) := by
    simp [List.getD_eq_getElem?_getD, hilt]
  rw [hgetS]
  have hd_le : (P.wotsDigest msg).getD i 0 ≤ 15 := by
    have hilt' : i < (P.wotsDigest msg).length := by rw [P.wotsDigest_len]; exact hilt
    have hmem : (P.wotsDigest msg)[i] ∈ P.wotsDigest msg := List.getElem_mem hilt'
    have hgd : (P.wotsDigest msg).getD i 0 = (P.wotsDigest msg)[i] := by
      simp [List.getD_eq_getElem?_getD, hilt']
    rw [hgd]
    exact P.wotsDigest_le msg _ hmem
  exact d4_wots_chain_table_equiv_wots_sign (P.wotsF layer tree leafIdx i)
    (P.wotsSk sk layer tree leafIdx i) _ hd_le

/-- Precompute the top `cachedLayers` hypertree layers from `skSeed`, returning for any
    `(layer, tree)` in the cached top range its flattened cache buffer built via `buildTreeCache`. -/
def precomputeHypertreeCache {SkSeed Node : Type} (P : HtParams SkSeed Node)
    (sk : SkSeed) (cachedLayers : Nat) (layer tree : Nat) : Option (Nat → Node) :=
  if P.totalLayers - cachedLayers ≤ layer ∧ layer < P.totalLayers then
    some (buildTreeCache P.defaultNode (htWotsLeaf P sk layer tree) (P.hashPair layer tree) P.hPrime)
  else
    none

/-- Reference uncached multi-layer hypertree signing loop (layers `j .. totalLayers - 1`). -/
def htSignUncachedLoop {SkSeed Node : Type} (P : HtParams SkSeed Node) (sk : SkSeed) :
    Nat → Nat → Nat → Nat → Node → List (XmssSigModel Node)
  | 0, _, _, _, _ => []
  | rem + 1, j, idxTree, idxLeaf, curRoot =>
    let wotsSig := htWotsSign P sk j idxTree idxLeaf curRoot
    let auth := authPathFromScratch (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) P.hPrime idxLeaf
    let nextRoot := climbAuth (P.hashPair j idxTree) 0 idxLeaf
      (htWotsPkFromSig P j idxTree idxLeaf wotsSig curRoot) auth
    let nextLeaf := idxTree % 2 ^ P.hPrime
    let nextTree := idxTree / 2 ^ P.hPrime
    ⟨wotsSig, auth⟩ :: htSignUncachedLoop P sk rem (j + 1) nextTree nextLeaf nextRoot

/-- Cached multi-layer hypertree signing loop using `cacheLookup`, checking the climbed
    root against the cached root (and `pkRoot` at top layer) before continuing upward. -/
def htSignWithCacheLoop {SkSeed Node : Type} [DecidableEq Node]
    (P : HtParams SkSeed Node) (sk : SkSeed)
    (cacheLookup : Nat → Nat → Option (Nat → Node)) (pkRoot : Node) :
    Nat → Nat → Nat → Nat → Node → Option (List (XmssSigModel Node))
  | 0, _, _, _, _ => some []
  | rem + 1, j, idxTree, idxLeaf, curRoot =>
    let wotsSig := htWotsSign P sk j idxTree idxLeaf curRoot
    let nextLeaf := idxTree % 2 ^ P.hPrime
    let nextTree := idxTree / 2 ^ P.hPrime
    match cacheLookup j idxTree with
    | some treeCache =>
      let auth := authPathFromCache treeCache P.hPrime idxLeaf
      let expRoot := treeCache (cacheLevelOffset P.hPrime P.hPrime)
      let computed := climbAuth (P.hashPair j idxTree) 0 idxLeaf
        (htWotsPkFromSig P j idxTree idxLeaf wotsSig curRoot) auth
      if computed ≠ expRoot ∨ (rem = 0 ∧ computed ≠ pkRoot) then
        none
      else
        match htSignWithCacheLoop P sk cacheLookup pkRoot rem (j + 1) nextTree nextLeaf computed with
        | none => none
        | some rest => some (⟨wotsSig, auth⟩ :: rest)
    | none =>
      let auth := authPathFromScratch (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) P.hPrime idxLeaf
      let nextRoot := climbAuth (P.hashPair j idxTree) 0 idxLeaf
        (htWotsPkFromSig P j idxTree idxLeaf wotsSig curRoot) auth
      match htSignWithCacheLoop P sk cacheLookup pkRoot rem (j + 1) nextTree nextLeaf nextRoot with
      | none => none
      | some rest => some (⟨wotsSig, auth⟩ :: rest)

/-- Top-level uncached hypertree signing. -/
def htSignUncached {SkSeed Node : Type} (P : HtParams SkSeed Node) (sk : SkSeed)
    (idxTree idxLeaf : Nat) (msgRoot : Node) : List (XmssSigModel Node) :=
  htSignUncachedLoop P sk P.totalLayers 0 idxTree idxLeaf msgRoot

/-- Top-level cached hypertree signing using `precomputeHypertreeCache`. -/
def htSignWithCache {SkSeed Node : Type} [DecidableEq Node] (P : HtParams SkSeed Node)
    (sk : SkSeed) (cachedLayers : Nat) (pkRoot : Node)
    (idxTree idxLeaf : Nat) (msgRoot : Node) : Option (List (XmssSigModel Node)) :=
  htSignWithCacheLoop P sk (precomputeHypertreeCache P sk cachedLayers) pkRoot
    P.totalLayers 0 idxTree idxLeaf msgRoot

private theorem htSignWithCacheLoop_eq_uncached {SkSeed Node : Type} [DecidableEq Node]
    (P : HtParams SkSeed Node) (sk : SkSeed) (cachedLayers : Nat) (pkRoot : Node) :
    ∀ (rem j idxTree idxLeaf : Nat) (curRoot : Node),
      j + rem = P.totalLayers →
      idxLeaf < 2 ^ P.hPrime →
      (rem > 0 → idxTree / (2 ^ P.hPrime) ^ (rem - 1) = 0) →
      pkRoot = xmssNode (htWotsLeaf P sk (P.totalLayers - 1) 0) (P.hashPair (P.totalLayers - 1) 0) 0 P.hPrime →
      htSignWithCacheLoop P sk (precomputeHypertreeCache P sk cachedLayers) pkRoot
        rem j idxTree idxLeaf curRoot =
      some (htSignUncachedLoop P sk rem j idxTree idxLeaf curRoot) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _
    rfl
  | succ rem ih =>
    intro j idxTree idxLeaf curRoot hjrem hleaf htree hpk
    simp only [htSignWithCacheLoop, htSignUncachedLoop]
    by_cases hcached : P.totalLayers - cachedLayers ≤ j ∧ j < P.totalLayers
    · have hlu : precomputeHypertreeCache P sk cachedLayers j idxTree =
          some (buildTreeCache P.defaultNode (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) P.hPrime) := by
        unfold precomputeHypertreeCache; simp only [hcached, and_self, ↓reduceIte]
      rw [hlu]
      dsimp only
      have ⟨hpath, hclimb, hroot⟩ :=
        d3_sign_with_cache_equiv_sign P.defaultNode
          (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) P.hPrime idxLeaf hleaf
      rw [htWotsPkFromSig_htWotsSign, hclimb, hroot]
      have htop_ok : ¬ (rem = 0 ∧ xmssNode (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) 0 P.hPrime ≠ pkRoot) := by
        intro ⟨hr0, hne⟩
        subst hr0
        have hjtop : j = P.totalLayers - 1 := by omega
        have ht0 : idxTree = 0 := by
          have := htree (by omega)
          simpa using this
        subst hjtop; subst ht0
        exact hne hpk.symm
      simp only [ne_eq, not_true_eq_false, false_or, htop_ok, ↓reduceIte]
      have hnextLeaf : idxTree % 2 ^ P.hPrime < 2 ^ P.hPrime :=
        Nat.mod_lt _ (Nat.two_pow_pos P.hPrime)
      have hnextTree : rem > 0 → (idxTree / 2 ^ P.hPrime) / (2 ^ P.hPrime) ^ (rem - 1) = 0 := by
        intro hrpos
        rw [Nat.div_div_eq_div_mul]
        have hpow : 2 ^ P.hPrime * (2 ^ P.hPrime) ^ (rem - 1) = (2 ^ P.hPrime) ^ rem := by
          conv => rhs; rw [show rem = (rem - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have := htree (by omega)
        simpa using this
      rw [ih (j + 1) (idxTree / 2 ^ P.hPrime) (idxTree % 2 ^ P.hPrime)
        (xmssNode (htWotsLeaf P sk j idxTree) (P.hashPair j idxTree) 0 P.hPrime)
        (by omega) hnextLeaf hnextTree hpk]
      rw [hpath] at hclimb
      rw [hpath, hclimb]
    · have hlu : precomputeHypertreeCache P sk cachedLayers j idxTree = none := by
        unfold precomputeHypertreeCache; simp only [hcached, ↓reduceIte]
      rw [hlu]
      dsimp only
      have hnextLeaf : idxTree % 2 ^ P.hPrime < 2 ^ P.hPrime :=
        Nat.mod_lt _ (Nat.two_pow_pos P.hPrime)
      have hnextTree : rem > 0 → (idxTree / 2 ^ P.hPrime) / (2 ^ P.hPrime) ^ (rem - 1) = 0 := by
        intro hrpos
        rw [Nat.div_div_eq_div_mul]
        have hpow : 2 ^ P.hPrime * (2 ^ P.hPrime) ^ (rem - 1) = (2 ^ P.hPrime) ^ rem := by
          conv => rhs; rw [show rem = (rem - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have := htree (by omega)
        simpa using this
      rw [ih (j + 1) (idxTree / 2 ^ P.hPrime) (idxTree % 2 ^ P.hPrime) _
        (by omega) hnextLeaf hnextTree hpk]

/-- **D3 Theorem 3b (Full Multi-Layer Hypertree Signing Equivalence — NO `hcache` hypothesis):**
    Signing with a `HypertreeCache` built via `precomputeHypertreeCache` returns `some` of
    the exact same hypertree signature as uncached `htSignUncached`. -/
theorem d3_ht_sign_with_cache_equiv_sign {SkSeed Node : Type} [DecidableEq Node]
    (P : HtParams SkSeed Node) (sk : SkSeed) (cachedLayers : Nat)
    (idxTree idxLeaf : Nat) (msgRoot : Node)
    (hleaf : idxLeaf < 2 ^ P.hPrime)
    (htree : P.totalLayers > 0 → idxTree / (2 ^ P.hPrime) ^ (P.totalLayers - 1) = 0) :
    let pkRoot := xmssNode (htWotsLeaf P sk (P.totalLayers - 1) 0) (P.hashPair (P.totalLayers - 1) 0) 0 P.hPrime
    htSignWithCache P sk cachedLayers pkRoot idxTree idxLeaf msgRoot =
      some (htSignUncached P sk idxTree idxLeaf msgRoot) :=
  htSignWithCacheLoop_eq_uncached P sk cachedLayers _ P.totalLayers 0 idxTree idxLeaf msgRoot
    (Nat.zero_add _) hleaf htree rfl

/-- Wire-byte serialization of a hypertree signature (FIPS 205 Fig. 17 concatenation of
    `wots_sig || auth_path` for each layer). -/
def encodeHypertreeSig {Node : Type} (nodeToBytes : Node → List UInt8)
    (sig : List (XmssSigModel Node)) : List UInt8 :=
  (sig.map fun layer => (layer.wots.map nodeToBytes).flatten ++ (layer.auth.map nodeToBytes).flatten).flatten

/-- **D3 Theorem 3c (Wire-Byte Identity of Cached vs Uncached Hypertree Signatures):**
    Serializing the signature produced by `htSignWithCache` yields the exact same wire bytes
    as serializing `htSignUncached`. -/
theorem d3_sign_with_cache_wire_bytes_eq {SkSeed Node : Type} [DecidableEq Node]
    (P : HtParams SkSeed Node) (nodeToBytes : Node → List UInt8)
    (sk : SkSeed) (cachedLayers idxTree idxLeaf : Nat) (msgRoot : Node)
    (hleaf : idxLeaf < 2 ^ P.hPrime)
    (htree : P.totalLayers > 0 → idxTree / (2 ^ P.hPrime) ^ (P.totalLayers - 1) = 0) :
    let pkRoot := xmssNode (htWotsLeaf P sk (P.totalLayers - 1) 0) (P.hashPair (P.totalLayers - 1) 0) 0 P.hPrime
    (htSignWithCache P sk cachedLayers pkRoot idxTree idxLeaf msgRoot).map (encodeHypertreeSig nodeToBytes) =
      some (encodeHypertreeSig nodeToBytes (htSignUncached P sk idxTree idxLeaf msgRoot)) := by
  dsimp only
  rw [d3_ht_sign_with_cache_equiv_sign P sk cachedLayers idxTree idxLeaf msgRoot hleaf htree]
  rfl

/-- Abstract hypertree signing with cache & root verification before the layer above signs.
    Returns `none` immediately on the first cached layer whose computed root disagrees with
    its cached root (or with `pkRoot` at the top layer). -/
def htSignWithCacheTrace {Node Sig : Type} [DecidableEq Node]
    (wotsSign : Nat → Node → Sig)
    (climb : Nat → Sig → Node → Node)
    (cachedRoot : Nat → Option Node)
    (pkRoot : Node)
    (totalLayers : Nat) : Nat → Node → Option (List Sig)
  | 0, _ => some []
  | rem + 1, curRoot =>
    let j := totalLayers - (rem + 1)
    let s := wotsSign j curRoot
    let nextRoot := climb j s curRoot
    let isTop := rem = 0
    match cachedRoot j with
    | some expRoot =>
      if nextRoot ≠ expRoot ∨ (isTop ∧ nextRoot ≠ pkRoot) then
        none
      else
        match htSignWithCacheTrace wotsSign climb cachedRoot pkRoot totalLayers rem nextRoot with
        | none => none
        | some rest => some (s :: rest)
    | none =>
      match htSignWithCacheTrace wotsSign climb cachedRoot pkRoot totalLayers rem nextRoot with
      | none => none
      | some rest => some (s :: rest)

/-- **D3 Theorem 4 (One-time-key corruption safety):** If a cached layer's climbed root
    disagrees with its cached root (or `pkRoot` at top), `ht_sign_with_cache` returns
    `none` immediately without calling the recursive layers above it. -/
theorem d3_corrupted_cache_aborts_immediately {Node Sig : Type} [DecidableEq Node]
    (wotsSign : Nat → Node → Sig)
    (climb : Nat → Sig → Node → Node)
    (cachedRoot : Nat → Option Node)
    (pkRoot : Node)
    (totalLayers rem : Nat) (curRoot exp : Node)
    (hc : cachedRoot (totalLayers - (rem + 1)) = some exp)
    (hbad : climb (totalLayers - (rem + 1)) (wotsSign (totalLayers - (rem + 1)) curRoot) curRoot ≠ exp ∨
      (rem = 0 ∧ climb (totalLayers - (rem + 1)) (wotsSign (totalLayers - (rem + 1)) curRoot) curRoot ≠ pkRoot)) :
    htSignWithCacheTrace wotsSign climb cachedRoot pkRoot totalLayers (rem + 1) curRoot = none := by
  simp only [htSignWithCacheTrace, hc, hbad, ↓reduceIte]

/-! ## D4: Schedule-Invariant Parallel Collection & Omitted-Job Error Detection -/

/-- Collect job outputs by job index `0..n`, returning `none` if any job slot is `none`. -/
def collectByIndex {Out : Type} (n : Nat) (slot : Nat → Option Out) : Option (List Out) :=
  (List.range n).mapM slot

/-- Execute a list of job indices `sched` in arbitrary order, writing each `run j` into slot `j`. -/
def executeSchedule {Out : Type} (run : Nat → Out) (sched : List Nat) : Nat → Option Out :=
  sched.foldl (fun slots j => fun i => if i = j then some (run j) else slots i) (fun _ => none)

private theorem executeSchedule_mem {Out : Type} (run : Nat → Out) :
    ∀ (sched : List Nat) (init : Nat → Option Out) (i : Nat),
      (init i = some (run i) ∨ i ∈ sched) →
      (sched.foldl (fun slots j => fun k => if k = j then some (run j) else slots k) init) i =
        some (run i) := by
  intro sched
  induction sched with
  | nil =>
    intro init i h
    rcases h with hinit | hmem
    · exact hinit
    · cases hmem
  | cons j rest ih =>
    intro init i h
    simp only [List.foldl_cons]
    apply ih
    by_cases hij : i = j
    · left; subst hij; simp
    · rcases h with hinit | hmem
      · left; simp [hij, hinit]
      · cases hmem with
        | head => exact absurd rfl hij
        | tail _ htl => right; exact htl

/-- **D4 Theorem 2 (Schedule invariance):** Executing jobs in ANY schedule `sched` that covers
    every job index `i < n` (arbitrary permutation, interleaving, or retries) and collecting by
    index produces the exact same `some ((List.range n).map run)` output as sequential `0..n`. -/
theorem d4_executor_schedule_invariant {Out : Type} (n : Nat)
    (run : Nat → Out) (sched : List Nat)
    (hcover : ∀ i, i < n → i ∈ sched) :
    collectByIndex n (executeSchedule run sched) = some ((List.range n).map run) := by
  unfold collectByIndex executeSchedule
  have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i ∈ sched) →
      xs.mapM (sched.foldl (fun slots j => fun k => if k = j then some (run j) else slots k)
        (fun _ => none)) = some (xs.map run) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hmem
      have ha : (sched.foldl (fun slots j => fun k => if k = j then some (run j) else slots k)
          (fun _ => none)) a = some (run a) :=
        executeSchedule_mem run sched (fun _ => none) a (Or.inr (hmem a (List.mem_cons_self ..)))
      have htl := ih (fun i hi => hmem i (List.mem_cons_of_mem a hi))
      simp only [List.mapM_cons, ha, htl]
      rfl
  exact haux (List.range n) (fun i hi => hcover i (List.mem_range.mp hi))

/-- **D4 Theorem 3 (Omitted-job error detection):** If an executor omits ANY job `k < n`
    (`slot k = none`), `collectByIndex` returns `none` (`Err`). -/
theorem d4_omitted_job_returns_error {Out : Type} (n k : Nat)
    (slot : Nat → Option Out) (hk : k < n) (hnone : slot k = none) :
    collectByIndex n slot = none := by
  unfold collectByIndex
  have haux : ∀ (xs : List Nat), k ∈ xs → slot k = none → xs.mapM slot = none := by
    intro xs
    induction xs with
    | nil => intro hmem; cases hmem
    | cons a tl ih =>
      intro hmem hnk
      simp only [List.mapM_cons]
      cases hmem with
      | head =>
        rw [hnk]; rfl
      | tail _ htl =>
        cases slot a with
        | none => rfl
        | some v =>
          rw [ih htl hnk]; rfl
  exact haux (List.range n) (List.mem_range.mpr hk) hnone

/-! ## D1 Runtime CPUID Backend Dispatch (Distinct Backends & Non-Vacuity Witness) -/

structure CpuCaps where
  hasAvx2 : Bool
  hasAvx512f : Bool
  hasShaNi : Bool
  deriving DecidableEq, Repr

inductive Backend where
  | scalar
  | avx2
  | avx512
  deriving DecidableEq, Repr

def selectBackend (caps : CpuCaps) : Backend :=
  if caps.hasAvx512f then .avx512
  else if caps.hasAvx2 then .avx2
  else .scalar

/-- Scalar 1-lane reference executor: hashes each message stream sequentially. -/
def runScalarBackend {State Block Out : Type}
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  streams.map (refSponge init absorbBlock squeeze)

/-- AVX2 4-lane SIMD executor: chunks streams by 4, transposes into 4-wide lane vectors
    with masked tail padding, runs `parSponge .avx2_4`, and extracts active lanes. -/
def runAvx2Backend {State Block Out : Type}
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  runLaneBatched .avx2_4 init absorbBlock squeeze streams

/-- AVX-512 8-lane SIMD executor: chunks streams by 8, transposes into 8-wide lane vectors
    with masked tail padding, runs `parSponge .avx512_8`, and extracts active lanes. -/
def runAvx512Backend {State Block Out : Type}
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  runLaneBatched .avx512_8 init absorbBlock squeeze streams

/-- Runtime CPUID-dispatched backend executor over a backend-independent batch of
    arbitrary-length block streams. -/
def dispatchBackend {State Block Out : Type} (caps : CpuCaps)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  match selectBackend caps with
  | .scalar => runScalarBackend init absorbBlock squeeze streams
  | .avx2 => runAvx2Backend init absorbBlock squeeze streams
  | .avx512 => runAvx512Backend init absorbBlock squeeze streams

/-- **D1 Theorem (Runtime CPUID Dispatch Equivalence):**
    For every `CpuCaps` and every batch of arbitrary-length message streams `streams`,
    dispatching to the runtime-selected backend (`scalar`, 4-lane `avx2`, or 8-lane `avx512`)
    produces the exact same list of digests as `runScalarBackend`. -/
theorem d1_cpu_dispatch_equiv_scalar {State Block Out : Type} (caps : CpuCaps)
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) :
    dispatchBackend caps init absorbBlock squeeze streams =
      runScalarBackend init absorbBlock squeeze streams := by
  unfold dispatchBackend runScalarBackend runAvx2Backend runAvx512Backend
  cases selectBackend caps with
  | scalar => rfl
  | avx2 => exact runLaneBatched_eq_map_refSponge .avx2_4 init absorbBlock squeeze streams
  | avx512 => exact runLaneBatched_eq_map_refSponge .avx512_8 init absorbBlock squeeze streams

/-- A deliberately buggy AVX2 backend that drops trailing streams not filling a 4-lane block. -/
def buggyAvx2DropTail {State Block Out : Type}
    (init : State) (absorbBlock : State → Block → State) (squeeze : State → Out)
    (streams : List (List Block)) : List Out :=
  ((chunkList 4 (by decide) streams).filter (fun g => decide (g.length == 4))).flatMap
    (runLaneGroup .avx2_4 init absorbBlock squeeze)

/-- **D1 Non-Vacuity Witness (CPUID Dispatch):**
    Proves (1) `selectBackend` actually reaches all three distinct backends, and
    (2) a concrete buggy backend (`buggyAvx2DropTail`) is distinguishable from
    `runScalarBackend` on an explicit 5-stream batch. -/
theorem d1_cpu_dispatch_distinguishes_mismatch :
    selectBackend ⟨false, false, false⟩ = .scalar ∧
    selectBackend ⟨true, false, false⟩ = .avx2 ∧
    selectBackend ⟨true, true, false⟩ = .avx512 ∧
    ∃ streams : List (List Nat),
      buggyAvx2DropTail (0 : Nat) (· + ·) id streams ≠
        runScalarBackend (0 : Nat) (· + ·) id streams := by
  refine ⟨rfl, rfl, rfl, [[1], [2], [3], [4], [5]], ?_⟩
  intro h
  have hlen := congrArg List.length h
  have hchunk : chunkList 4 (by decide) ([[1], [2], [3], [4], [5]] : List (List Nat)) =
      [[[1], [2], [3], [4]], [[5]]] := by
    rw [chunkList]; simp only [List.take, List.drop]
    rw [chunkList]; simp only [List.take, List.drop]
    rw [chunkList]
  have hlhs : (buggyAvx2DropTail (0 : Nat) (· + ·) id [[1], [2], [3], [4], [5]]).length = 4 := by
    unfold buggyAvx2DropTail
    rw [hchunk]
    simp only [List.filter_cons, List.filter_nil, List.length_cons, List.length_nil]
    have h4 : (4 == 4) = true := rfl
    have h1 : (1 == 4) = false := rfl
    simp only [h4, h1, decide_true, ↓reduceIte, List.flatMap_cons]
    rw [runLaneGroup_eq_map_refSponge .avx2_4 _ _ _ _ (by decide)]
    rfl
  have hrhs : (runScalarBackend (0 : Nat) (· + ·) id [[1], [2], [3], [4], [5]]).length = 5 := rfl
  omega

/-! ## Constant-Time Non-Interference: Expressive Trace Model, Static Checker & Witnesses -/

inductive TraceEvent where
  | branch (dir : Bool)
  | memAccess (addr : Nat)
  deriving DecidableEq, Repr

/-- Security taint level for registers (`pub` = attacker-known, `sec` = secret-dependent). -/
inductive SecLevel where
  | pub
  | sec
  deriving DecidableEq, Repr

def SecLevel.join : SecLevel → SecLevel → SecLevel
  | .pub, .pub => .pub
  | _, _ => .sec

/-- Constant-time-safe ALU operations (no secret-dependent timing variation). -/
inductive CtBinOp where
  | xor
  | lor
  | land
  | add
  | sub
  deriving DecidableEq, Repr

def evalBinOp : CtBinOp → Nat → Nat → Nat
  | .xor, a, b => a ^^^ b
  | .lor, a, b => a ||| b
  | .land, a, b => a &&& b
  | .add, a, b => a + b
  | .sub, a, b => a - b

/-- Expressive register/memory program syntax that CAN represent both constant-time
    programs and leaky programs (secret-dependent branches and secret-indexed loads/stores). -/
inductive CtInstr where
  | movConst (dst val : Nat)
  | binOp (op : CtBinOp) (dst lhs rhs : Nat)
  /-- Branchless constant-time conditional move (emits NO branch event). -/
  | cmov (dst cond a b : Nat)
  /-- Memory load from address in `addrReg` (emits `.memAccess`). -/
  | load (dst addrReg : Nat)
  /-- Memory store to address in `addrReg` (emits `.memAccess`). -/
  | store (addrReg valReg : Nat)
  /-- Conditional branch on `regs condReg == 0` (emits `.branch`). -/
  | branchZ (condReg : Nat) (tBranch fBranch : List CtInstr)
  deriving Repr

structure MachState where
  regs : Nat → Nat
  mem : Nat → UInt8

structure EvalOut where
  st : MachState
  trace : List TraceEvent

def updateReg (regs : Nat → Nat) (r v : Nat) : Nat → Nat :=
  fun k => if k = r then v else regs k

def updateMem (mem : Nat → UInt8) (addr : Nat) (v : UInt8) : Nat → UInt8 :=
  fun k => if k = addr then v else mem k

mutual
  def evalInstr (st : MachState) : CtInstr → EvalOut
    | .movConst dst val =>
      ⟨⟨updateReg st.regs dst val, st.mem⟩, []⟩
    | .binOp op dst lhs rhs =>
      ⟨⟨updateReg st.regs dst (evalBinOp op (st.regs lhs) (st.regs rhs)), st.mem⟩, []⟩
    | .cmov dst cond a b =>
      let v := if st.regs cond == 0 then st.regs a else st.regs b
      ⟨⟨updateReg st.regs dst v, st.mem⟩, []⟩
    | .load dst addrReg =>
      let addr := st.regs addrReg
      ⟨⟨updateReg st.regs dst (st.mem addr).toNat, st.mem⟩, [.memAccess addr]⟩
    | .store addrReg valReg =>
      let addr := st.regs addrReg
      let v := UInt8.ofNat (st.regs valReg)
      ⟨⟨st.regs, updateMem st.mem addr v⟩, [.memAccess addr]⟩
    | .branchZ condReg tBranch fBranch =>
      let dir := st.regs condReg == 0
      let r := if dir then evalProg tBranch st else evalProg fBranch st
      ⟨r.st, .branch dir :: r.trace⟩

  def evalProg : List CtInstr → MachState → EvalOut
    | [], st => ⟨st, []⟩
    | instr :: rest, st =>
      let r₁ := evalInstr st instr
      let r₂ := evalProg rest r₁.st
      ⟨r₂.st, r₁.trace ++ r₂.trace⟩
end

abbrev TaintEnv := Nat → SecLevel

def updateTaint (env : TaintEnv) (r : Nat) (lvl : SecLevel) : TaintEnv :=
  fun k => if k = r then lvl else env k

mutual
  /-- Computable static constant-time taint checker: rejects any memory access whose
      address register is `.sec` and any `branchZ` whose condition register is `.sec`.
      Memory loads conservatively taint the destination register as `.sec`. -/
  def checkInstr (env : TaintEnv) : CtInstr → Option TaintEnv
    | .movConst dst _ => some (updateTaint env dst .pub)
    | .binOp _ dst lhs rhs => some (updateTaint env dst (SecLevel.join (env lhs) (env rhs)))
    | .cmov dst cond a b =>
      some (updateTaint env dst (SecLevel.join (env cond) (SecLevel.join (env a) (env b))))
    | .load dst addrReg =>
      if env addrReg == .pub then some (updateTaint env dst .sec) else none
    | .store addrReg _ =>
      if env addrReg == .pub then some env else none
    | .branchZ condReg tBranch fBranch =>
      if env condReg == .pub then
        match checkCt env tBranch, checkCt env fBranch with
        | some et, some ef => some (fun r => SecLevel.join (et r) (ef r))
        | _, _ => none
      else none

  def checkCt (env : TaintEnv) : List CtInstr → Option TaintEnv
    | [] => some env
    | instr :: rest =>
      match checkInstr env instr with
      | some env' => checkCt env' rest
      | none => none
end

/-- Two machine states are public-equivalent under taint environment `env` when every
    `.pub` register holds the same value (memory and `.sec` registers may differ arbitrarily). -/
def pubEq (env : TaintEnv) (s₁ s₂ : MachState) : Prop :=
  ∀ r, env r = .pub → s₁.regs r = s₂.regs r

private theorem secLevel_join_eq_pub {a b : SecLevel} (h : SecLevel.join a b = .pub) :
    a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLevel.join] at h ⊢

mutual
  private theorem checkInstr_noninterference (env env' : TaintEnv) (instr : CtInstr)
      (hct : checkInstr env instr = some env') (s₁ s₂ : MachState) (hpub : pubEq env s₁ s₂) :
      (evalInstr s₁ instr).trace = (evalInstr s₂ instr).trace ∧
      pubEq env' (evalInstr s₁ instr).st (evalInstr s₂ instr).st := by
    cases instr with
    | movConst dst val =>
      simp only [checkInstr, Option.some.injEq] at hct
      subst hct
      refine ⟨rfl, fun r hr => ?_⟩
      simp only [evalInstr, updateReg, updateTaint] at hr ⊢
      split
      · rfl
      · next hne =>
        simp only [hne, ↓reduceIte] at hr
        exact hpub r hr
    | binOp op dst lhs rhs =>
      simp only [checkInstr, Option.some.injEq] at hct
      subst hct
      refine ⟨rfl, fun r hr => ?_⟩
      simp only [evalInstr, updateReg, updateTaint] at hr ⊢
      split
      · next heq =>
        simp only [heq, ↓reduceIte] at hr
        have ⟨hl, hrh⟩ := secLevel_join_eq_pub hr
        rw [hpub lhs hl, hpub rhs hrh]
      · next hne =>
        simp only [hne, ↓reduceIte] at hr
        exact hpub r hr
    | cmov dst cond a b =>
      simp only [checkInstr, Option.some.injEq] at hct
      subst hct
      refine ⟨rfl, fun r hr => ?_⟩
      simp only [evalInstr, updateReg, updateTaint] at hr ⊢
      split
      · next heq =>
        simp only [heq, ↓reduceIte] at hr
        have ⟨hc, hab⟩ := secLevel_join_eq_pub hr
        have ⟨ha, hb⟩ := secLevel_join_eq_pub hab
        rw [hpub cond hc, hpub a ha, hpub b hb]
      · next hne =>
        simp only [hne, ↓reduceIte] at hr
        exact hpub r hr
    | load dst addrReg =>
      simp only [checkInstr] at hct
      cases haddr : env addrReg with
      | sec => simp [haddr] at hct
      | pub =>
        simp only [haddr, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hct
        subst hct
        have haeq : s₁.regs addrReg = s₂.regs addrReg := hpub addrReg haddr
        refine ⟨by simp [evalInstr, haeq], fun r hr => ?_⟩
        simp only [evalInstr, updateReg, updateTaint] at hr ⊢
        split
        · next heq => simp [heq] at hr
        · next hne =>
          simp only [hne, ↓reduceIte] at hr
          exact hpub r hr
    | store addrReg valReg =>
      simp only [checkInstr] at hct
      cases haddr : env addrReg with
      | sec => simp [haddr] at hct
      | pub =>
        simp only [haddr, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hct
        subst hct
        have haeq : s₁.regs addrReg = s₂.regs addrReg := hpub addrReg haddr
        exact ⟨by simp [evalInstr, haeq], fun r hr => hpub r hr⟩
    | branchZ condReg tBranch fBranch =>
      simp only [checkInstr] at hct
      cases hcond : env condReg with
      | sec => simp [hcond] at hct
      | pub =>
        simp only [hcond, beq_self_eq_true, ↓reduceIte] at hct
        cases ht : checkCt env tBranch with
        | none => simp [ht] at hct
        | some et =>
          cases hf : checkCt env fBranch with
          | none => simp [ht, hf] at hct
          | some ef =>
            simp only [ht, hf, Option.some.injEq] at hct
            subst hct
            have hceq : s₁.regs condReg = s₂.regs condReg := hpub condReg hcond
            simp only [evalInstr, hceq]
            cases hdir : (s₂.regs condReg == 0) with
            | true =>
              simp only [↓reduceIte]
              have ⟨htr, hpe⟩ := checkCt_noninterference env et tBranch ht s₁ s₂ hpub
              exact ⟨congrArg (List.cons _) htr, fun r hr => hpe r (secLevel_join_eq_pub hr).1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ⟨htr, hpe⟩ := checkCt_noninterference env ef fBranch hf s₁ s₂ hpub
              exact ⟨congrArg (List.cons _) htr, fun r hr => hpe r (secLevel_join_eq_pub hr).2⟩

  private theorem checkCt_noninterference (env env' : TaintEnv) (prog : List CtInstr)
      (hct : checkCt env prog = some env') (s₁ s₂ : MachState) (hpub : pubEq env s₁ s₂) :
      (evalProg prog s₁).trace = (evalProg prog s₂).trace ∧
      pubEq env' (evalProg prog s₁).st (evalProg prog s₂).st := by
    cases prog with
    | nil =>
      simp only [checkCt, Option.some.injEq] at hct
      subst hct
      exact ⟨rfl, hpub⟩
    | cons instr rest =>
      simp only [checkCt] at hct
      cases h1 : checkInstr env instr with
      | none => simp [h1] at hct
      | some env₁ =>
        simp only [h1] at hct
        have ⟨ht₁, hp₁⟩ := checkInstr_noninterference env env₁ instr h1 s₁ s₂ hpub
        have ⟨ht₂, hp₂⟩ := checkCt_noninterference env₁ env' rest hct
          (evalInstr s₁ instr).st (evalInstr s₂ instr).st hp₁
        exact ⟨by simp [evalProg, ht₁, ht₂], hp₂⟩
end

/-- **SLH-DSA Constant-Time Non-Interference Theorem:**
    Every program accepted by the static taint checker `checkCt` produces identical
    branch and memory-access traces and identical public outputs across all secret inputs
    and secret memory contents. -/
theorem ct_prog_noninterference (env env' : TaintEnv) (prog : List CtInstr)
    (hct : checkCt env prog = some env') (s₁ s₂ : MachState) (hpub : pubEq env s₁ s₂) :
    (evalProg prog s₁).trace = (evalProg prog s₂).trace ∧
    pubEq env' (evalProg prog s₁).st (evalProg prog s₂).st :=
  checkCt_noninterference env env' prog hct s₁ s₂ hpub

/-- Unrolled constant-time byte-array equality loop over `[baseA..baseA+len)` and
    `[baseB..baseB+len)`, accumulating `r0 |= mem[baseA+i] ^ mem[baseB+i]` with zero
    secret-dependent branches or memory addresses. -/
def ctEqStep (baseA baseB i : Nat) : List CtInstr :=
  [ .movConst 1 (baseA + i),
    .load 2 1,
    .movConst 3 (baseB + i),
    .load 4 3,
    .binOp .xor 5 2 4,
    .binOp .lor 0 0 5 ]

def ctEqProg (baseA baseB len : Nat) : List CtInstr :=
  .movConst 0 0 :: ((List.range len).map (ctEqStep baseA baseB)).flatten

private theorem checkCt_append (env env₁ env₂ : TaintEnv) (p₁ p₂ : List CtInstr)
    (h₁ : checkCt env p₁ = some env₁) (h₂ : checkCt env₁ p₂ = some env₂) :
    checkCt env (p₁ ++ p₂) = some env₂ := by
  induction p₁ generalizing env with
  | nil =>
    simp only [checkCt, Option.some.injEq] at h₁
    subst h₁; exact h₂
  | cons i rest ih =>
    simp only [List.cons_append, checkCt] at h₁ ⊢
    cases hi : checkInstr env i with
    | none => simp [hi] at h₁
    | some env' =>
      simp only [hi] at h₁ ⊢
      exact ih env' h₁

private theorem evalProg_append (p₁ p₂ : List CtInstr) (st : MachState) :
    evalProg (p₁ ++ p₂) st =
      let r₁ := evalProg p₁ st
      let r₂ := evalProg p₂ r₁.st
      ⟨r₂.st, r₁.trace ++ r₂.trace⟩ := by
  induction p₁ generalizing st with
  | nil => simp [evalProg]
  | cons i rest ih =>
    simp only [List.cons_append, evalProg, ih, List.append_assoc]

/-- **SLH-DSA `ct_eq` Safety Witness:** `ctEqProg baseA baseB len` passes `checkCt` for
    every length `len`, so its branch/memory trace is independent of secret memory bytes. -/
theorem ct_eq_prog_ct_safe (baseA baseB len : Nat) :
    ∃ env', checkCt (fun _ => .pub) (ctEqProg baseA baseB len) = some env' := by
  unfold ctEqProg
  simp only [checkCt, checkInstr]
  have hloop : ∀ (idxs : List Nat) (env : TaintEnv),
      ∃ env', checkCt env ((idxs.map (ctEqStep baseA baseB)).flatten) = some env' := by
    intro idxs
    induction idxs with
    | nil => intro env; exact ⟨env, rfl⟩
    | cons i rest ih =>
      intro env
      simp only [List.map_cons, List.flatten_cons]
      have hstep : ∃ env₁, checkCt env (ctEqStep baseA baseB i) = some env₁ := by
        let e1 := updateTaint env 1 .pub
        let e2 := updateTaint e1 2 .sec
        let e3 := updateTaint e2 3 .pub
        let e4 := updateTaint e3 4 .sec
        let e5 := updateTaint e4 5 (SecLevel.join (e4 2) (e4 4))
        let e6 := updateTaint e5 0 (SecLevel.join (e5 0) (e5 5))
        refine ⟨e6, ?_⟩
        simp [ctEqStep, checkCt, checkInstr, e1, e2, e3, e4, e5, e6, updateTaint]
      rcases hstep with ⟨env₁, h₁⟩
      rcases ih env₁ with ⟨env₂, h₂⟩
      exact ⟨env₂, checkCt_append env env₁ env₂ _ _ h₁ h₂⟩
  exact hloop (List.range len) (updateTaint (fun _ => .pub) 0 .pub)

/-- **SLH-DSA `ct_eq` Functional Correctness:** Register 0 is 0 after `ctEqProg` iff
    every byte in `[baseA..baseA+len)` equals the corresponding byte in `[baseB..baseB+len)`. -/
theorem ct_eq_prog_correct (baseA baseB len : Nat) (st : MachState) :
    (evalProg (ctEqProg baseA baseB len) st).st.regs 0 = 0 ↔
    ∀ i < len, st.mem (baseA + i) = st.mem (baseB + i) := by
  unfold ctEqProg
  simp only [evalProg, evalInstr]
  have hstep : ∀ (i : Nat) (s : MachState),
      (evalProg (ctEqStep baseA baseB i) s).st.regs 0 =
        s.regs 0 ||| ((s.mem (baseA + i)).toNat ^^^ (s.mem (baseB + i)).toNat) ∧
      (evalProg (ctEqStep baseA baseB i) s).st.mem = s.mem := by
    intro i s
    simp [ctEqStep, evalProg, evalInstr, updateReg, evalBinOp]
  have hloop : ∀ (idxs : List Nat) (s : MachState),
      ((evalProg ((idxs.map (ctEqStep baseA baseB)).flatten) s).st.regs 0 = 0 ↔
        s.regs 0 = 0 ∧ ∀ i ∈ idxs, s.mem (baseA + i) = s.mem (baseB + i)) ∧
      (evalProg ((idxs.map (ctEqStep baseA baseB)).flatten) s).st.mem = s.mem := by
    intro idxs
    induction idxs with
    | nil =>
      intro s
      simp [evalProg]
    | cons i rest ih =>
      intro s
      simp only [List.map_cons, List.flatten_cons, evalProg_append]
      have ⟨hs0, hsmem⟩ := hstep i s
      have ⟨hrest_iff, hrest_mem⟩ := ih (evalProg (ctEqStep baseA baseB i) s).st
      refine ⟨?_, by rw [hrest_mem, hsmem]⟩
      rw [hrest_iff, hs0, hsmem]
      have hlor_zero : ∀ a b : Nat, a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
        intro a b
        constructor
        · intro h
          constructor
          · apply Nat.eq_of_testBit_eq; intro k
            have hk := congrArg (fun n => n.testBit k) h
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
            rw [Nat.zero_testBit]
            exact hk.1
          · apply Nat.eq_of_testBit_eq; intro k
            have hk := congrArg (fun n => n.testBit k) h
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
            rw [Nat.zero_testBit]
            exact hk.2
        · rintro ⟨rfl, rfl⟩; rfl
      have hxor_zero : ∀ x y : UInt8, x.toNat ^^^ y.toNat = 0 ↔ x = y := by
        intro x y
        constructor
        · intro h
          have hnat : x.toNat = y.toNat := by
            apply Nat.eq_of_testBit_eq; intro k
            have hk := congrArg (fun n => n.testBit k) h
            simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hk
            exact hk
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
        · rintro rfl
          exact Nat.xor_self _
      rw [hlor_zero, hxor_zero]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨⟨h0, hi⟩, hrest⟩
        exact ⟨h0, fun j hj => hj.elim (fun heq => heq ▸ hi) (hrest j)⟩
      · rintro ⟨h0, hall⟩
        exact ⟨⟨h0, hall i (Or.inl rfl)⟩, fun j hj => hall j (Or.inr hj)⟩
  have ⟨hres, _⟩ := hloop (List.range len) ⟨updateReg st.regs 0 0, st.mem⟩
  rw [hres]
  simp [updateReg, List.mem_range]

/-- Deliberately non-constant-time early-exit byte comparison (branches on secret XOR). -/
def nonCtEarlyExitEq : List CtInstr :=
  [ .movConst 1 0,
    .load 2 1,
    .movConst 3 1,
    .load 4 3,
    .binOp .xor 5 2 4,
    .branchZ 5 [.movConst 0 1] [.movConst 0 0] ]

/-- **CT Non-Vacuity Witness 1 (Leaky Branch):**
    `nonCtEarlyExitEq` is rejected by `checkCt` AND produces distinguishable execution
    traces on two public-equivalent states with differing secret memory bytes. -/
theorem ct_nonvacuity_leaky_branch :
    checkCt (fun _ => .pub) nonCtEarlyExitEq = none ∧
    ∃ s₁ s₂ : MachState,
      pubEq (fun _ => .pub) s₁ s₂ ∧
      (evalProg nonCtEarlyExitEq s₁).trace ≠ (evalProg nonCtEarlyExitEq s₂).trace := by
  constructor
  · decide
  · refine ⟨⟨fun _ => 0, fun _ => 0⟩,
            ⟨fun _ => 0, fun k => if k = 0 then 0 else 1⟩,
            fun _ _ => rfl, ?_⟩
    decide

/-- Deliberately non-constant-time secret-indexed table lookup (uses loaded secret as address). -/
def nonCtSecretLookup : List CtInstr :=
  [ .movConst 0 0,
    .load 1 0,
    .load 2 1 ]

/-- **CT Non-Vacuity Witness 2 (Leaky Memory Access):**
    `nonCtSecretLookup` is rejected by `checkCt` AND produces distinguishable memory
    access traces on two public-equivalent states with differing secret indices. -/
theorem ct_nonvacuity_leaky_mem :
    checkCt (fun _ => .pub) nonCtSecretLookup = none ∧
    ∃ s₁ s₂ : MachState,
      pubEq (fun _ => .pub) s₁ s₂ ∧
      (evalProg nonCtSecretLookup s₁).trace ≠ (evalProg nonCtSecretLookup s₂).trace := by
  constructor
  · decide
  · refine ⟨⟨fun _ => 0, fun _ => 5⟩,
            ⟨fun _ => 0, fun _ => 9⟩,
            fun _ _ => rfl, ?_⟩
    decide

end SlhDsaExtracted.StackEquiv
