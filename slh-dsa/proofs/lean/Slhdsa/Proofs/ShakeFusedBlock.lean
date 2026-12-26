import Spec.ShakeWords
import Spec.SlhDsa

/-!
# Equivalence of Fused Single-Block SHAKE, Lane-Sliced WOTS+ Chains, and Batched FORS/XMSS

Models and proves equivalence to the FIPS 205 specification (`Spec.shake256`, `Spec.chain`,
`Spec.wotsPkGen`, `Spec.forsNode`, `Spec.forsSign`, `Spec.xmssNode`)
for the `slh-dsa/shake-fused-block` optimizations in:
- `slh-dsa/src/hashes/shake.rs` (`template`, `Many::run`, `Chains::run`, `keccak::first_block`)
- `slh-dsa/src/wots.rs` (`wots_pk_gen_many`, `KEYS = 8`)
- `slh-dsa/src/fors.rs` (`fors_subtree`, `fors_node`, `fors_sign`)
- `slh-dsa/src/xmss.rs` (`xmss_subtree`, `xmss_node`)

All proofs are complete, kernel-checked, and depend only on standard Lean axioms.
-/

namespace slhdsa.ShakeFusedBlock

open Spec

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y)
    (hl : l.Nodup) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x (by simp), ih (fun y hy => hf y (by simp [hy]))
      (fun y hy w hw hne => hdisj y (by simp [hy]) w (by simp [hw]) hne) hl.2, ?_⟩
    intro a ha b hb heq
    subst heq
    rw [List.mem_flatMap] at hb
    obtain ⟨y, hy, hay⟩ := hb
    have hne : x ≠ y := fun hxy => hl.1 (hxy ▸ hy)
    exact hdisj x (by simp) y (by simp [hy]) hne a ha hay

/-! ## Section 1: Fused single-block SHAKE256 via `keccak::first_block` -/

/-- SHAKE256 rate in 64-bit words (`shake.rs::RATE`). -/
def RATE : Nat := 17

/-- Length of a FIPS 205 address in 64-bit words (`shake.rs::ADRS`). -/
def ADRS_WORDS : Nat := 4

/-- Read 8 bytes at word index `w` as a little-endian 64-bit lane (`shake.rs::load`). -/
def loadWord (bs : Bytes) (w : Nat) : Keccak.Lane :=
  Keccak.laneBytes 0 ((bs.drop (8 * w)).take 8)

/-- Write `w` little-endian 64-bit lanes to `8 * w` bytes (`shake.rs::store`). -/
def storeWords (lanes : Array Keccak.Lane) (w : Nat) : Bytes :=
  (List.range (8 * w)).map fun i =>
    (lanes[i / 8]! >>> (8 * (i % 8))).truncate 8

/-- Build the 25-lane Keccak state for a single-block SHAKE256 absorption of
`pkSeed || adrs || msg` (`shake.rs::template` + `load` of `adrs` and `msg`). -/
def singleBlockState (pkSeed adrs msg : Bytes) (nWords msgWords : Nat) : Keccak.State :=
  let total := nWords + ADRS_WORDS + msgWords
  Array.ofFn (n := 25) fun i =>
    let w := i.val
    let base : Keccak.Lane :=
      if w < nWords then loadWord pkSeed w
      else if w < nWords + ADRS_WORDS then loadWord adrs (w - nWords)
      else if w < total then loadWord msg (w - (nWords + ADRS_WORDS))
      else 0
    let pad1 : Keccak.Lane := if w = total then (0x1f : BitVec 64) else 0
    let pad2 : Keccak.Lane := if w = RATE - 1 then ((0x80 : BitVec 64) <<< 56) else 0
    base ^^^ pad1 ^^^ pad2

/-- Lane-sliced `first_block` permutation (`keccak::first_block`): given `P` independent
17-word rate blocks, extend each with 8 zero capacity words, permute with Keccak-f[1600],
and return the first `nWords` output words per lane. -/
def parFirstBlock (parSize nWords : Nat) (rateBlocks : Fin RATE → Fin parSize → Keccak.Lane) :
    Fin nWords → Fin parSize → Keccak.Lane :=
  fun k l =>
    let st : Keccak.State := Array.ofFn (n := 25) fun w =>
      if h : w.val < RATE then rateBlocks ⟨w.val, h⟩ l else 0
    (Keccak.permute st)[k.val]!

private theorem foldl_feed_words (a : Keccak.State) (offset : Nat) (bs : Bytes) (k : Nat)
    (ha : a.size = 25) (hlen : bs.length = 8 * k) (hbound : offset + k < 17) :
    bs.foldl Keccak.feed (a, 8 * offset) =
      (Array.ofFn (n := 25) fun i =>
        if offset ≤ i.val ∧ i.val < offset + k then
          a[i.val]! ^^^ loadWord bs (i.val - offset)
        else a[i.val]!,
       8 * (offset + k)) := by
  induction k generalizing a offset bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp only [List.foldl_nil, Nat.add_zero]
    apply Prod.ext
    · apply Keccak.ext25 _ _ ha (by simp)
      intro j hj
      rw [Keccak.ofFnAt _ _ hj]
      have : ¬ (offset ≤ j ∧ j < offset) := by omega
      simp [this]
    · rfl
  | succ k ih =>
    have hsplit : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
    have htake_len : (bs.take 8).length = 8 := by simp; omega
    have hdrop_len : (bs.drop 8).length = 8 * k := by simp; omega
    rw [hsplit, List.foldl_append]
    rw [Keccak.feedWord a offset (bs.take 8) htake_len (by omega) (by omega)]
    have hne : offset ≠ 16 := by omega
    simp only [hne, ↓reduceIte]
    let a1 := a.setIfInBounds offset (a[offset]! ^^^ Keccak.laneBytes 0 (bs.take 8))
    have ha1 : a1.size = 25 := by simp [a1, ha]
    have hnext : 8 * offset + 8 = 8 * (offset + 1) := by omega
    rw [hnext, ih a1 (offset + 1) (bs.drop 8) ha1 hdrop_len (by omega)]
    apply Prod.ext
    · apply Keccak.ext25 _ _ (by simp) (by simp)
      intro j hj
      rw [Keccak.ofFnAt _ _ hj, Keccak.ofFnAt _ _ hj]
      by_cases hjeq : j = offset
      · subst hjeq
        have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + k) := by omega
        have h2 : j ≤ j ∧ j < j + (k + 1) := by omega
        simp only [h1, ↓reduceIte, h2, Nat.sub_self, loadWord, Nat.mul_zero, List.drop_zero]
        simp [a1, getElem!_pos, ha, hj]
      · by_cases hrange : offset + 1 ≤ j ∧ j < offset + 1 + k
        · have hrange' : offset ≤ j ∧ j < offset + (k + 1) := by omega
          simp only [hrange, ↓reduceIte, hrange']
          have ha1j : a1[j]! = a[j]! := by
            simp [a1, getElem!_pos, ha, hj, Ne.symm hjeq]
          rw [ha1j]
          congr 1
          simp only [loadWord, List.drop_drop]
          have hsub : 8 + 8 * (j - (offset + 1)) = 8 * (j - offset) := by omega
          rw [hsub, ← hsplit]
        · have hrange' : ¬ (offset ≤ j ∧ j < offset + (k + 1)) := by omega
          simp only [hrange, ↓reduceIte, hrange']
          simp [a1, getElem!_pos, ha, hj, Ne.symm hjeq]
    · simp only; omega

private theorem squeeze_single_block (a : Keccak.State) (pos m : Nat) (h : pos + m ≤ 136) :
    Keccak.squeeze a pos m =
      (List.range m).map fun i => Keccak.extractByte a (pos + i) := by
  induction m generalizing pos with
  | zero => simp [Keccak.squeeze]
  | succ m ih =>
    have hne : pos ≠ 136 := by omega
    simp only [Keccak.squeeze, hne, ↓reduceIte, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero]
    rw [ih (pos + 1) (by omega)]
    congr 1
    apply List.map_congr_left
    intro i _
    congr 1
    omega

private theorem xorByte_aligned (a : Keccak.State) (w : Nat) (b : Byte)
    (ha : a.size = 25) (hw : w < 25) :
    Keccak.xorByte a (8 * w) b =
      Array.ofFn (n := 25) fun i =>
        a[i.val]! ^^^ (if i.val = w then b.zeroExtend 64 else 0) := by
  apply Keccak.ext25 _ _ (by simp [Keccak.xorByte, ha]) (by simp)
  intro j hj
  rw [Keccak.ofFnAt _ _ hj]
  have hdiv : (8 * w) / 8 = w := by omega
  have hmod : (8 * w) % 8 = 0 := by omega
  simp only [Keccak.xorByte, hdiv, hmod, Nat.mul_zero, BitVec.shiftLeft_zero]
  by_cases hjw : j = w
  · subst hjw
    simp [getElem!_pos, ha, hj]
  · simp [getElem!_pos, ha, hj, hjw, Ne.symm hjw]

private theorem xorByte_135 (a : Keccak.State) (ha : a.size = 25) :
    Keccak.xorByte a 135 0x80 =
      Array.ofFn (n := 25) fun i =>
        a[i.val]! ^^^ (if i.val = RATE - 1 then ((0x80 : BitVec 64) <<< 56) else 0) := by
  apply Keccak.ext25 _ _ (by simp [Keccak.xorByte, ha]) (by simp)
  intro j hj
  rw [Keccak.ofFnAt _ _ hj]
  simp only [Keccak.xorByte, RATE]
  by_cases hj16 : j = 16
  · subst hj16
    simp [getElem!_pos, ha, hj]
  · simp [getElem!_pos, ha, hj, hj16, Ne.symm hj16]

/-- **Theorem 1a (Fused single-block SHAKE256)**:
For any `pkSeed` of `nWords` words, 32-byte `adrs` (4 words), and `msg` of `msgWords` words
fitting in a single SHAKE256 rate block (`nWords + 4 + msgWords < 17`, `nWords ≤ 4`),
permuting `singleBlockState` once and storing the first `nWords` words in little-endian
produces the exact FIPS 202 `Spec.shake256 (pkSeed ++ adrs ++ msg) (8 * nWords)`. -/
theorem fusedFirstBlock_eq_shake256 (pkSeed adrs msg : Bytes) (nWords msgWords : Nat)
    (hpk : pkSeed.length = 8 * nWords)
    (hadrs : adrs.length = 32)
    (hmsg : msg.length = 8 * msgWords)
    (hfit : nWords + ADRS_WORDS + msgWords < RATE)
    (hn : nWords ≤ 4) :
    storeWords (Keccak.permute (singleBlockState pkSeed adrs msg nWords msgWords)) nWords =
      Spec.shake256 (pkSeed ++ adrs ++ msg) (8 * nWords) := by
  unfold Spec.shake256
  rw [List.foldl_append, List.foldl_append]
  have hinit_size : (Array.replicate 25 (0 : Keccak.Lane)).size = 25 := by simp
  have h0 : Keccak.initial = (Array.replicate 25 (0 : Keccak.Lane), 8 * 0) := rfl
  rw [h0]
  rw [foldl_feed_words _ 0 pkSeed nWords hinit_size hpk (by unfold ADRS_WORDS RATE at *; omega)]
  rw [Nat.zero_add]
  rw [foldl_feed_words _ nWords adrs ADRS_WORDS (by simp) (by unfold ADRS_WORDS; exact hadrs)
      (by unfold ADRS_WORDS RATE at *; omega)]
  rw [foldl_feed_words _ (nWords + ADRS_WORDS) msg msgWords (by simp) hmsg
      (by unfold ADRS_WORDS RATE at *; omega)]
  unfold Keccak.finalize
  rw [xorByte_aligned _ (nWords + ADRS_WORDS + msgWords) 0x1f (by simp)
      (by unfold ADRS_WORDS RATE at *; omega)]
  rw [xorByte_135 _ (by simp)]
  have hstate :
      (Array.ofFn (n := 25) fun i =>
        (Array.ofFn (n := 25) fun i =>
          (Array.ofFn (n := 25) fun i =>
            if nWords + ADRS_WORDS ≤ i.val ∧ i.val < nWords + ADRS_WORDS + msgWords then
              (Array.ofFn (n := 25) fun i =>
                if nWords ≤ i.val ∧ i.val < nWords + ADRS_WORDS then
                  (Array.ofFn (n := 25) fun i =>
                    if 0 ≤ i.val ∧ i.val < nWords then
                      (Array.replicate 25 (0 : Keccak.Lane))[i.val]! ^^^ loadWord pkSeed (i.val - 0)
                    else (Array.replicate 25 (0 : Keccak.Lane))[i.val]!)[i.val]! ^^^
                    loadWord adrs (i.val - nWords)
                else
                  (Array.ofFn (n := 25) fun i =>
                    if 0 ≤ i.val ∧ i.val < nWords then
                      (Array.replicate 25 (0 : Keccak.Lane))[i.val]! ^^^ loadWord pkSeed (i.val - 0)
                    else (Array.replicate 25 (0 : Keccak.Lane))[i.val]!)[i.val]!)[i.val]! ^^^
                loadWord msg (i.val - (nWords + ADRS_WORDS))
            else
              (Array.ofFn (n := 25) fun i =>
                if nWords ≤ i.val ∧ i.val < nWords + ADRS_WORDS then
                  (Array.ofFn (n := 25) fun i =>
                    if 0 ≤ i.val ∧ i.val < nWords then
                      (Array.replicate 25 (0 : Keccak.Lane))[i.val]! ^^^ loadWord pkSeed (i.val - 0)
                    else (Array.replicate 25 (0 : Keccak.Lane))[i.val]!)[i.val]! ^^^
                    loadWord adrs (i.val - nWords)
                else
                  (Array.ofFn (n := 25) fun i =>
                    if 0 ≤ i.val ∧ i.val < nWords then
                      (Array.replicate 25 (0 : Keccak.Lane))[i.val]! ^^^ loadWord pkSeed (i.val - 0)
                    else (Array.replicate 25 (0 : Keccak.Lane))[i.val]!)[i.val]!)[i.val]!)[i.val]! ^^^
          if i.val = nWords + ADRS_WORDS + msgWords then (0x1f : Byte).zeroExtend 64 else 0)[i.val]! ^^^
        if i.val = RATE - 1 then (0x80 : BitVec 64) <<< 56 else 0) =
      singleBlockState pkSeed adrs msg nWords msgWords := by
    apply Keccak.ext25 _ _ (by simp) (by simp [singleBlockState])
    intro j hj
    simp only [singleBlockState, Keccak.ofFnAt _ _ hj, Nat.zero_le, true_and, Nat.sub_zero]
    have hrep : (Array.replicate 25 (0 : Keccak.Lane))[j]! = 0 := by
      simp [getElem!_pos, hj]
    rw [hrep]
    by_cases h1 : j < nWords
    · have h2 : ¬ (nWords ≤ j ∧ j < nWords + ADRS_WORDS) := by omega
      have h3 : ¬ (nWords + ADRS_WORDS ≤ j ∧ j < nWords + ADRS_WORDS + msgWords) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j < nWords + ADRS_WORDS
      · have h2' : nWords ≤ j ∧ j < nWords + ADRS_WORDS := by omega
        have h3 : ¬ (nWords + ADRS_WORDS ≤ j ∧ j < nWords + ADRS_WORDS + msgWords) := by omega
        simp [h1, h2, h2', h3]
      · by_cases h3 : j < nWords + ADRS_WORDS + msgWords
        · have h3' : nWords + ADRS_WORDS ≤ j ∧ j < nWords + ADRS_WORDS + msgWords := by omega
          simp [h1, h2, h3, h3']
        · simp [h1, h2, h3]
  rw [hstate]
  rw [squeeze_single_block _ 0 (8 * nWords) (by omega)]
  simp only [storeWords, Keccak.extractByte, Nat.zero_add]

/-- The `l`-th lane of `parFirstBlock` matches permuting `singleBlockState` directly. -/
theorem parFirstBlock_lane_eq (parSize nWords msgWords : Nat) (l : Fin parSize)
    (pkSeed adrs msg : Bytes)
    (rateBlocks : Fin RATE → Fin parSize → Keccak.Lane)
    (hfit : nWords + ADRS_WORDS + msgWords < RATE)
    (hblocks : ∀ w : Fin RATE,
      rateBlocks w l = (singleBlockState pkSeed adrs msg nWords msgWords)[w.val]!) :
    ∀ k : Fin nWords,
      parFirstBlock parSize nWords rateBlocks k l =
        (Keccak.permute (singleBlockState pkSeed adrs msg nWords msgWords))[k.val]! := by
  intro k
  unfold parFirstBlock
  apply congrArg (fun s => (Keccak.permute s)[k.val]!)
  apply Keccak.ext25 _ _ (by simp) (by simp [singleBlockState])
  intro j hj
  rw [Keccak.ofFnAt _ _ hj]
  by_cases hlt : j < RATE
  · simp only [hlt, ↓reduceDIte]
    exact hblocks ⟨j, hlt⟩
  · simp only [hlt, ↓reduceDIte, singleBlockState, Keccak.ofFnAt _ _ hj]
    have h1 : ¬ j < nWords := by unfold ADRS_WORDS RATE at hfit hlt; omega
    have h2 : ¬ j < nWords + ADRS_WORDS := by unfold RATE at hfit hlt; omega
    have h3 : ¬ j < nWords + ADRS_WORDS + msgWords := by omega
    have h4 : ¬ j = nWords + ADRS_WORDS + msgWords := by omega
    have h5 : ¬ j = RATE - 1 := by unfold RATE at hlt ⊢; omega
    simp [h1, h2, h3, h4, h5]

/-- Model of `shake.rs::Many::run` for any input selector `msgOf : Nat → Bytes`,
processing `count` independent single-block hashes in lane-sliced groups of `parSize + 1`. -/
def manyRun (parSize nWords msgWords count : Nat) (pkSeed : Bytes)
    (adrsOf : Nat → Adrs) (msgOf : Nat → Bytes) : List Bytes :=
  (List.range count).map fun i =>
    let lane : Fin (parSize + 1) := ⟨i % (parSize + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let rateBlocks : Fin RATE → Fin (parSize + 1) → Keccak.Lane := fun w l =>
      let idx := (i / (parSize + 1)) * (parSize + 1) + l.val
      (singleBlockState pkSeed (adrsOf idx).bytes (msgOf idx) nWords msgWords)[w.val]!
    let digest := Array.ofFn (n := nWords) fun k =>
      parFirstBlock (parSize + 1) nWords rateBlocks k lane
    storeWords digest nWords

private theorem toByte_length (x n : Nat) : (Spec.toByte x n).length = n := by
  induction n generalizing x with
  | zero => simp [Spec.toByte]
  | succ n _ =>
    unfold Spec.toByte
    simp

theorem adrs_bytes_length (a : Adrs) : a.bytes.length = 32 := by
  simp [Adrs.bytes, toByte_length]

theorem manyRun_length (parSize nWords msgWords count : Nat) (pkSeed : Bytes)
    (adrsOf : Nat → Adrs) (msgOf : Nat → Bytes) :
    (manyRun parSize nWords msgWords count pkSeed adrsOf msgOf).length = count := by
  simp [manyRun]

/-- **Theorem 1b (`Many::run` equivalence)**:
Every slot `i < count` produced by `manyRun` equals
`Spec.shake256 (pkSeed ++ (adrsOf i).bytes ++ msgOf i) (8 * nWords)`. -/
theorem manyRun_getElem (parSize nWords msgWords count : Nat) (pkSeed : Bytes)
    (adrsOf : Nat → Adrs) (msgOf : Nat → Bytes)
    (hpk : pkSeed.length = 8 * nWords)
    (hmsg : ∀ i < count, (msgOf i).length = 8 * msgWords)
    (hfit : nWords + ADRS_WORDS + msgWords < RATE)
    (hn : nWords ≤ 4)
    (i : Nat) (hi : i < count) :
    (manyRun parSize nWords msgWords count pkSeed adrsOf msgOf)[i]! =
      Spec.shake256 (pkSeed ++ (adrsOf i).bytes ++ msgOf i) (8 * nWords) := by
  have hlen : (manyRun parSize nWords msgWords count pkSeed adrsOf msgOf).length = count :=
    manyRun_length ..
  rw [getElem!_pos _ i (by omega)]
  simp only [manyRun, List.getElem_map, List.getElem_range]
  have hidx : (i / (parSize + 1)) * (parSize + 1) + i % (parSize + 1) = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i (parSize + 1)
  have hdig :
      (Array.ofFn (n := nWords) fun k =>
        parFirstBlock (parSize + 1) nWords
          (fun w l =>
            (singleBlockState pkSeed (adrsOf ((i / (parSize + 1)) * (parSize + 1) + l.val)).bytes
              (msgOf ((i / (parSize + 1)) * (parSize + 1) + l.val)) nWords msgWords)[w.val]!)
          k ⟨i % (parSize + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) =
      Array.ofFn (n := nWords) fun k =>
        (Keccak.permute (singleBlockState pkSeed (adrsOf i).bytes (msgOf i) nWords msgWords))[k.val]! := by
    apply Array.ext (by simp)
    intro k hk _
    simp only [Array.getElem_ofFn]
    exact parFirstBlock_lane_eq (parSize + 1) nWords msgWords
      ⟨i % (parSize + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      pkSeed (adrsOf i).bytes (msgOf i)
      (fun w l =>
        (singleBlockState pkSeed (adrsOf ((i / (parSize + 1)) * (parSize + 1) + l.val)).bytes
          (msgOf ((i / (parSize + 1)) * (parSize + 1) + l.val)) nWords msgWords)[w.val]!)
      hfit (fun w => by simp [hidx]) ⟨k, by simpa using hk⟩
  rw [hdig]
  have hstore :
      storeWords (Array.ofFn (n := nWords) fun k =>
        (Keccak.permute (singleBlockState pkSeed (adrsOf i).bytes (msgOf i) nWords msgWords))[k.val]!) nWords =
      storeWords (Keccak.permute (singleBlockState pkSeed (adrsOf i).bytes (msgOf i) nWords msgWords)) nWords := by
    unfold storeWords
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hj8 : j / 8 < nWords := by omega
    rw [getElem!_pos _ (j / 8) (by simpa using hj8), Array.getElem_ofFn]
  rw [hstore]
  exact fusedFirstBlock_eq_shake256 pkSeed (adrsOf i).bytes (msgOf i) nWords msgWords
    hpk (adrs_bytes_length _) (hmsg i hi) hfit hn

/-- `Many::run` in `Input::InPlace` mode equals `Spec.F` on every slot (`f_many`). -/
theorem manyRun_inPlace_eq_F (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (pkSeed : Bytes) (hpk : pkSeed.length = p.n)
    (adrsOf : Nat → Adrs) (vals : List Bytes) (hvals : ∀ i < vals.length, vals[i]!.length = p.n)
    (i : Nat) (hi : i < vals.length) :
    (manyRun parSize (p.n / 8) (p.n / 8) vals.length pkSeed adrsOf (fun j => vals[j]!))[i]! =
      Spec.F p pkSeed (adrsOf i) vals[i]! := by
  have hn8 : 8 * (p.n / 8) = p.n := by rcases hval.n_cases with h | h | h <;> omega
  have hfit : p.n / 8 + ADRS_WORDS + p.n / 8 < RATE := by
    unfold ADRS_WORDS RATE; rcases hval.n_cases with h | h | h <;> omega
  have hn4 : p.n / 8 ≤ 4 := by rcases hval.n_cases with h | h | h <;> omega
  rw [manyRun_getElem parSize (p.n / 8) (p.n / 8) vals.length pkSeed adrsOf (fun j => vals[j]!)
      (by omega) (fun j hj => by rw [hn8]; exact hvals j hj) hfit hn4 i hi, hn8]
  simp [Spec.F, hfam]

/-- `Many::run` in `Input::Fixed` mode equals `Spec.PRF` on every slot (`prf_sk_many`). -/
theorem manyRun_fixed_eq_PRF (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize count : Nat) (pkSeed skSeed : Bytes)
    (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (adrsOf : Nat → Adrs) (i : Nat) (hi : i < count) :
    (manyRun parSize (p.n / 8) (p.n / 8) count pkSeed adrsOf (fun _ => skSeed))[i]! =
      Spec.PRF p pkSeed skSeed (adrsOf i) := by
  have hn8 : 8 * (p.n / 8) = p.n := by rcases hval.n_cases with h | h | h <;> omega
  have hfit : p.n / 8 + ADRS_WORDS + p.n / 8 < RATE := by
    unfold ADRS_WORDS RATE; rcases hval.n_cases with h | h | h <;> omega
  have hn4 : p.n / 8 ≤ 4 := by rcases hval.n_cases with h | h | h <;> omega
  rw [manyRun_getElem parSize (p.n / 8) (p.n / 8) count pkSeed adrsOf (fun _ => skSeed)
      (by omega) (fun _ _ => by omega) hfit hn4 i hi, hn8]
  simp [Spec.PRF, hfam]

/-- `Many::run` in `Input::Pairs` mode equals `Spec.H` on every slot (`h_many`). -/
theorem manyRun_pairs_eq_H (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize count : Nat) (pkSeed : Bytes) (hpk : pkSeed.length = p.n)
    (adrsOf : Nat → Adrs) (pairs : List Bytes)
    (hpairs : ∀ i < count, (pairs[2 * i]! ++ pairs[2 * i + 1]!).length = 2 * p.n)
    (i : Nat) (hi : i < count) :
    (manyRun parSize (p.n / 8) (2 * (p.n / 8)) count pkSeed adrsOf
      (fun j => pairs[2 * j]! ++ pairs[2 * j + 1]!))[i]! =
      Spec.H p pkSeed (adrsOf i) (pairs[2 * i]! ++ pairs[2 * i + 1]!) := by
  have hn8 : 8 * (p.n / 8) = p.n := by rcases hval.n_cases with h | h | h <;> omega
  have hfit : p.n / 8 + ADRS_WORDS + 2 * (p.n / 8) < RATE := by
    unfold ADRS_WORDS RATE; rcases hval.n_cases with h | h | h <;> omega
  have hn4 : p.n / 8 ≤ 4 := by rcases hval.n_cases with h | h | h <;> omega
  rw [manyRun_getElem parSize (p.n / 8) (2 * (p.n / 8)) count pkSeed adrsOf
      (fun j => pairs[2 * j]! ++ pairs[2 * j + 1]!)
      (by omega) (fun j hj => by have := hpairs j hj; omega) hfit hn4 i hi, hn8]
  simp [Spec.H, hfam]

/-! ## Section 2: 8-way lane-sliced WOTS+ chain batching and longest-first scheduling -/

private theorem mask32_bit_fin :
    ∀ j : Fin 64, (0xffff_ffff : BitVec 64)[j.val] = decide (j.val < 32) := by decide

private theorem mask32_bit (i : Nat) (hi : i < 64) :
    (0xffff_ffff : BitVec 64)[i] = decide (i < 32) :=
  mask32_bit_fin ⟨i, hi⟩

private theorem zeroExtend_byte_hi (b : Byte) (k : Nat) (hk : k < 64) (hge : 8 ≤ k) :
    (BitVec.zeroExtend 64 b)[k] = false := by
  have hb : b.toNat < 2 ^ 8 := b.isLt
  have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
  have hlt : b.toNat % 2 ^ 64 < 2 ^ k := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.zeroExtend, BitVec.toNat_setWidth]
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem bv_shl_shl (x : BitVec 64) (a b : Nat) : (x <<< a) <<< b = x <<< (a + b) := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft]
  by_cases h1 : i < b
  · have h3 : i < a + b := by omega
    simp [h1, h3]
  · by_cases h2 : i - b < a
    · have h3 : i < a + b := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (i < a + b) := by omega
      have hsub : i - b - a = i - (a + b) := by omega
      simp [h1, h2, h3, hsub]

private theorem laneBytes_four_lt (bs : Bytes) (h : bs.length = 4) :
    Keccak.laneBytes 0 bs &&& (0xffff_ffff : BitVec 64) = Keccak.laneBytes 0 bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp only [Keccak.laneBytes]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_shiftLeft, mask32_bit i hi]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, decide_false, Bool.and_false]
    have h0 := zeroExtend_byte_hi b0 i hi (by omega)
    have h1 := zeroExtend_byte_hi b1 (i - 8) (by omega) (by omega)
    have h2 := zeroExtend_byte_hi b2 (i - 16) (by omega) (by omega)
    have h3 := zeroExtend_byte_hi b3 (i - 24) (by omega) (by omega)
    simp [h0, h1, h2, h3]

private theorem laneBytes_four_high (bs : Bytes) (h : bs.length = 4) :
    Keccak.laneBytes 4 bs = (Keccak.laneBytes 0 bs) <<< 32 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp [Keccak.laneBytes, BitVec.shiftLeft_xor_distrib, bv_shl_shl]

private theorem laneBytes_append' (k : Nat) (xs ys : Bytes) :
    Keccak.laneBytes k (xs ++ ys) =
      Keccak.laneBytes k xs ^^^ Keccak.laneBytes (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [Keccak.laneBytes]
  | cons b xs ih =>
    simp [Keccak.laneBytes, ih, BitVec.xor_assoc, Nat.add_assoc, Nat.add_comm]

private theorem low32_xor_high32 (lo hi : BitVec 64)
    (hlo : lo &&& (0xffff_ffff : BitVec 64) = lo) :
    (lo ^^^ (hi <<< 32)) &&& (0xffff_ffff : BitVec 64) = lo := by
  ext i hi_lt
  have hlo_i := congrArg (fun v : BitVec 64 => v[i]) hlo
  simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_shiftLeft,
    mask32_bit i hi_lt] at hlo_i ⊢
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32] at hlo_i ⊢
    exact hlo_i

private theorem low32_or_eq_xor (lo hi : BitVec 64)
    (hlo : lo &&& (0xffff_ffff : BitVec 64) = lo) :
    lo ||| (hi <<< 32) = lo ^^^ (hi <<< 32) := by
  ext i hi_lt
  have hlo_i := congrArg (fun v : BitVec 64 => v[i]) hlo
  simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and,
    BitVec.getElem_shiftLeft, mask32_bit i hi_lt] at hlo_i ⊢
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32] at hlo_i
    rw [hlo_i]
    simp

/-- In-place hash-address patch on word 3 of `ADRS` (`shake.rs::Chains::run` lines 215–217):
`(word & 0xffff_ffff) | (loadWord(toByte(h, 4)) << 32)`. -/
def patchHashAdrs (word3 : Keccak.Lane) (h : Nat) : Keccak.Lane :=
  (word3 &&& (0xffff_ffff : BitVec 64)) ||| ((Keccak.laneBytes 0 (Spec.toByte h 4)) <<< 32)

private theorem adrs_word3_bytes (a : Adrs) :
    (a.bytes.drop 24).take 8 = Spec.toByte a.word2 4 ++ Spec.toByte a.word3 4 := by
  unfold Adrs.bytes
  have h4 : (Spec.toByte a.layer 4).length = 4 := toByte_length _ _
  have h12 : (Spec.toByte a.tree 12).length = 12 := toByte_length _ _
  have ht : (Spec.toByte a.typ 4).length = 4 := toByte_length _ _
  have hk : (Spec.toByte a.keypair 4).length = 4 := toByte_length _ _
  have hw2 : (Spec.toByte a.word2 4).length = 4 := toByte_length _ _
  have hw3 : (Spec.toByte a.word3 4).length = 4 := toByte_length _ _
  have hpre : (Spec.toByte a.layer 4 ++ Spec.toByte a.tree 12 ++
      Spec.toByte a.typ 4 ++ Spec.toByte a.keypair 4).length = 24 := by
    simp [h4, h12, ht, hk]
  have hassoc :
      Spec.toByte a.layer 4 ++ Spec.toByte a.tree 12 ++ Spec.toByte a.typ 4 ++
        Spec.toByte a.keypair 4 ++ Spec.toByte a.word2 4 ++ Spec.toByte a.word3 4 =
      (Spec.toByte a.layer 4 ++ Spec.toByte a.tree 12 ++ Spec.toByte a.typ 4 ++
        Spec.toByte a.keypair 4) ++ (Spec.toByte a.word2 4 ++ Spec.toByte a.word3 4) := by
    simp [List.append_assoc]
  rw [hassoc, List.drop_left' hpre, List.take_of_length_le (by simp [hw2, hw3])]

/-- **Theorem 2a (Hash-address in-place patch)**:
Patching the high 32 bits of word 3 of `a.bytes` with `h` produces the exact same word 3
as loading `{ a with word3 := h }.bytes`. -/
theorem patchHashAdrs_eq (a : Adrs) (h : Nat) :
    patchHashAdrs (loadWord a.bytes 3) h = loadWord ({ a with word3 := h }.bytes) 3 := by
  unfold patchHashAdrs loadWord
  change ((Keccak.laneBytes 0 ((a.bytes.drop 24).take 8)) &&& (0xffff_ffff : BitVec 64)) |||
      (Keccak.laneBytes 0 (Spec.toByte h 4) <<< 32) =
    Keccak.laneBytes 0 (({ a with word3 := h }.bytes.drop 24).take 8)
  rw [adrs_word3_bytes a, adrs_word3_bytes { a with word3 := h }]
  simp only [laneBytes_append', toByte_length, Nat.zero_add]
  rw [laneBytes_four_high _ (toByte_length _ 4), laneBytes_four_high _ (toByte_length _ 4)]
  have hlo := laneBytes_four_lt (Spec.toByte a.word2 4) (toByte_length _ 4)
  rw [low32_xor_high32 _ _ hlo, low32_or_eq_xor _ _ hlo]

/-- Step lemma for `Spec.chain`: advancing one step at hash address `i + k`. -/
theorem chain_step (p : Params) (x : Bytes) (i k : Nat) (pkSeed : Bytes) (adrs : Adrs) :
    Spec.F p pkSeed { adrs with word3 := i + k } (Spec.chain p x i k pkSeed adrs) =
      Spec.chain p x i (k + 1) pkSeed adrs := by
  simp [Spec.chain, List.range_succ, List.foldl_append]

/-- Longest-first queue of chain indices with `steps[c]! > 0`, matching the `want` / `next`
scan in `shake.rs::Chains::run` lines 179–196. -/
def longestFirstQueue (steps : List Nat) : List Nat :=
  let maxStep := steps.foldl max 0
  (List.range maxStep).reverse.flatMap fun d =>
    let want := d + 1
    (List.range steps.length).filter fun c => steps[c]! == want

private theorem le_foldl_max (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init x) (ih (max init x))

private theorem getElem_le_foldl_max (xs : List Nat) (init i : Nat) (hi : i < xs.length) :
    xs[i] ≤ xs.foldl max init := by
  induction xs generalizing init i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases i with
    | zero => exact Nat.le_trans (Nat.le_max_right init x) (le_foldl_max xs (max init x))
    | succ i => exact ih (max init x) i (by simpa using hi)

/-- Every chain index `c < steps.length` with `steps[c]! > 0` appears in `longestFirstQueue`. -/
theorem mem_longestFirstQueue_iff (steps : List Nat) (c : Nat) :
    c ∈ longestFirstQueue steps ↔ c < steps.length ∧ 0 < steps[c]! := by
  unfold longestFirstQueue
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨d, _, hc, hstep⟩
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hpos⟩
    have hle : steps[c]! ≤ steps.foldl max 0 := by
      rw [getElem!_pos steps c hc]
      exact getElem_le_foldl_max steps 0 c hc
    exact ⟨steps[c]! - 1, by omega, hc, by omega⟩

private theorem nodup_reverse {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, ?_⟩
    intro a ha b hb heq
    subst heq
    simp only [List.mem_singleton] at hb
    subst hb
    exact h.1 (List.mem_reverse.mp ha)

/-- `longestFirstQueue` contains no duplicate chain indices. -/
theorem longestFirstQueue_nodup (steps : List Nat) : (longestFirstQueue steps).Nodup := by
  unfold longestFirstQueue
  apply nodup_flatMap
  · intro d _
    exact List.nodup_range.sublist (List.filter_sublist)
  · intro d1 _ d2 _ hne c hc1 hc2
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hc1 hc2
    omega
  · exact nodup_reverse List.nodup_range

/-- State of one SIMD lane in `shake.rs::Chains::run`. -/
structure ChainLane where
  chain : Nat
  hash : Nat
  left : Nat
  val : Bytes

/-- Active chain IDs currently held in `lanes`. -/
def activeChains (lanes : List (Option ChainLane)) : List Nat :=
  lanes.filterMap (Option.map ChainLane.chain)

/-- Total remaining hash steps across the pending queue and all active SIMD lanes. -/
def totalStepsRemaining (steps : List Nat) (queue : List Nat)
    (lanes : List (Option ChainLane)) : Nat :=
  (queue.map fun c => steps[c]!).sum +
    (lanes.map fun | none => 0 | some ln => ln.left).sum

/-- Refill empty SIMD lanes from the front of `queue` (`shake.rs::Chains::run` lines 184–212). -/
def refillLanes (vals : List Bytes) (start steps : List Nat) :
    List (Option ChainLane) → List Nat → List (Option ChainLane) × List Nat
  | [], q => ([], q)
  | some ln :: rest, q =>
    let (rest', q') := refillLanes vals start steps rest q
    (some ln :: rest', q')
  | none :: rest, [] =>
    let (rest', q') := refillLanes vals start steps rest []
    (none :: rest', q')
  | none :: rest, c :: q =>
    let ln : ChainLane := { chain := c, hash := start[c]!, left := steps[c]!, val := vals[c]! }
    let (rest', q') := refillLanes vals start steps rest q
    (some ln :: rest', q')

/-- Advance every active SIMD lane by one fused `Spec.F` step and retire finished lanes into `vals`
(`shake.rs::Chains::run` lines 225–239). -/
def stepAndRetire (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs) :
    List (Option ChainLane) → List Bytes → List (Option ChainLane) × List Bytes
  | [], vals => ([], vals)
  | none :: rest, vals =>
    let (rest', vals') := stepAndRetire p pkSeed atAdrs rest vals
    (none :: rest', vals')
  | some ln :: rest, vals =>
    let v' := Spec.F p pkSeed { atAdrs ln.chain with word3 := ln.hash } ln.val
    let left' := ln.left - 1
    let (slot', vals1) :=
      if left' = 0 then (none, vals.set ln.chain v')
      else (some { ln with hash := ln.hash + 1, left := left', val := v' }, vals)
    let (rest', vals2) := stepAndRetire p pkSeed atAdrs rest vals1
    (slot' :: rest', vals2)

private theorem mem_activeChains_iff (lanes : List (Option ChainLane)) (c : Nat) :
    c ∈ activeChains lanes ↔ ∃ ln, some ln ∈ lanes ∧ ln.chain = c := by
  unfold activeChains
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨slot, hslot, ln, rfl, rfl⟩
    exact ⟨ln, hslot, rfl⟩
  · rintro ⟨ln, hln, rfl⟩
    exact ⟨some ln, hln, ln, rfl, rfl⟩

private theorem refillLanes_spec (vals : List Bytes) (start steps : List Nat)
    (lanes : List (Option ChainLane)) (q : List Nat) :
    let r := refillLanes vals start steps lanes q
    ∃ taken : List Nat,
      taken ++ r.2 = q ∧
      (∀ ln, some ln ∈ r.1 ↔
        some ln ∈ lanes ∨
        ∃ c ∈ taken, ln = { chain := c, hash := start[c]!, left := steps[c]!, val := vals[c]! }) ∧
      (activeChains r.1).Perm (activeChains lanes ++ taken) := by
  induction lanes generalizing q with
  | nil =>
    refine ⟨[], by simp [refillLanes], by simp [refillLanes], by simp [refillLanes, activeChains]⟩
  | cons slot rest ih =>
    cases slot with
    | some ln =>
      obtain ⟨taken, hq, hmem, hperm⟩ := ih q
      refine ⟨taken, hq, ?_, ?_⟩
      · intro l
        simp only [refillLanes, List.mem_cons, hmem]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · simp only [refillLanes, activeChains, List.filterMap_cons, Option.map_some, List.cons_append]
        exact List.Perm.cons ln.chain hperm
    | none =>
      cases q with
      | nil =>
        obtain ⟨taken, hq, hmem, hperm⟩ := ih []
        refine ⟨taken, hq, ?_, ?_⟩
        · intro l
          simp only [refillLanes, List.mem_cons, reduceCtorEq, false_or]
          exact hmem l
        · simp only [refillLanes, activeChains, List.filterMap_cons, Option.map_none]
          exact hperm
      | cons c q' =>
        obtain ⟨taken, hq, hmem, hperm⟩ := ih q'
        refine ⟨c :: taken, by simp [refillLanes, hq], ?_, ?_⟩
        · intro l
          simp only [refillLanes, List.mem_cons, reduceCtorEq, false_or, hmem]
          constructor
          · rintro (h | h | ⟨x, hx, rfl⟩)
            · injection h with h; subst h; exact Or.inr ⟨c, Or.inl rfl, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨x, Or.inr hx, rfl⟩
          · rintro (h | ⟨x, rfl | hx, rfl⟩)
            · exact Or.inr (Or.inl h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
        · simp only [refillLanes, activeChains, List.filterMap_cons, Option.map_some]
          exact (List.Perm.cons c hperm).trans List.perm_middle.symm

private theorem refillLanes_length (vals : List Bytes) (start steps : List Nat)
    (lanes : List (Option ChainLane)) (q : List Nat) :
    (refillLanes vals start steps lanes q).1.length = lanes.length := by
  induction lanes generalizing q with
  | nil => simp [refillLanes]
  | cons slot rest ih =>
    cases slot with
    | some ln => simp [refillLanes, ih]
    | none =>
      cases q with
      | nil => simp [refillLanes, ih]
      | cons c q' => simp [refillLanes, ih]

private theorem refillLanes_none_empty (vals : List Bytes) (start steps : List Nat)
    (lanes : List (Option ChainLane)) (q : List Nat)
    (hlen : 0 < lanes.length)
    (hnone : (refillLanes vals start steps lanes q).1.any Option.isSome = false) :
    (refillLanes vals start steps lanes q).2 = [] ∧
    ∀ ln, some ln ∉ (refillLanes vals start steps lanes q).1 := by
  have hall : ∀ ln, some ln ∉ (refillLanes vals start steps lanes q).1 := by
    intro ln hmem
    have : (refillLanes vals start steps lanes q).1.any Option.isSome = true :=
      List.any_eq_true.mpr ⟨some ln, hmem, rfl⟩
    rw [this] at hnone
    contradiction
  refine ⟨?_, hall⟩
  cases lanes with
  | nil => simp at hlen
  | cons slot rest =>
    cases slot with
    | some ln =>
      exfalso
      exact hall ln (by simp [refillLanes])
    | none =>
      cases q with
      | nil =>
        obtain ⟨taken, hq, _, _⟩ := refillLanes_spec vals start steps rest []
        simp only [refillLanes]
        exact (List.append_eq_nil_iff.mp hq).2
      | cons c q' =>
        exfalso
        exact hall { chain := c, hash := start[c]!, left := steps[c]!, val := vals[c]! }
          (by simp [refillLanes])

private theorem refillLanes_totalSteps (vals : List Bytes) (start steps : List Nat)
    (lanes : List (Option ChainLane)) (queue : List Nat) :
    let r := refillLanes vals start steps lanes queue
    totalStepsRemaining steps r.2 r.1 = totalStepsRemaining steps queue lanes := by
  induction lanes generalizing queue with
  | nil => simp [refillLanes, totalStepsRemaining]
  | cons slot rest ih =>
    cases slot with
    | some ln =>
      have h := ih queue
      simp only [refillLanes, totalStepsRemaining, List.map_cons, List.sum_cons] at h ⊢
      omega
    | none =>
      cases queue with
      | nil =>
        have h := ih []
        simp only [refillLanes, totalStepsRemaining, List.map_cons, List.sum_cons] at h ⊢
        omega
      | cons c q =>
        have h := ih q
        simp only [refillLanes, totalStepsRemaining, List.map_cons, List.sum_cons] at h ⊢
        omega

private theorem stepAndRetire_length (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) :
    (stepAndRetire p pkSeed atAdrs lanes vals).2.length = vals.length := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire]
  | cons slot rest ih =>
    cases slot with
    | none => exact ih vals
    | some ln =>
      simp only [stepAndRetire]
      split
      · rw [ih]; simp
      · exact ih vals

private theorem stepAndRetire_lanes_length (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) :
    (stepAndRetire p pkSeed atAdrs lanes vals).1.length = lanes.length := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire]
  | cons slot rest ih =>
    cases slot with
    | none => simp [stepAndRetire, ih]
    | some ln =>
      simp only [stepAndRetire]
      split <;> simp [ih]

private theorem stepAndRetire_lanes_mem (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) (ln' : ChainLane) :
    some ln' ∈ (stepAndRetire p pkSeed atAdrs lanes vals).1 ↔
      ∃ ln, some ln ∈ lanes ∧ 1 < ln.left ∧
        ln' = { ln with
          hash := ln.hash + 1,
          left := ln.left - 1,
          val := Spec.F p pkSeed { atAdrs ln.chain with word3 := ln.hash } ln.val } := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire]
  | cons slot rest ih =>
    cases slot with
    | none =>
      simp only [stepAndRetire, List.mem_cons, reduceCtorEq, false_or]
      exact ih vals
    | some ln =>
      simp only [stepAndRetire]
      by_cases h1 : ln.left - 1 = 0
      · simp only [h1, ↓reduceIte, List.mem_cons, reduceCtorEq, false_or, ih]
        constructor
        · rintro ⟨l, hl, hgt, rfl⟩; exact ⟨l, Or.inr hl, hgt, rfl⟩
        · rintro ⟨l, h | hl, hgt, rfl⟩
          · injection h with h; subst h; omega
          · exact ⟨l, hl, hgt, rfl⟩
      · simp only [h1, ↓reduceIte, List.mem_cons, Option.some.injEq, ih]
        constructor
        · rintro (rfl | ⟨l, hl, hgt, rfl⟩)
          · exact ⟨ln, Or.inl rfl, by omega, rfl⟩
          · exact ⟨l, Or.inr hl, hgt, rfl⟩
        · rintro ⟨l, h | hl, hgt, rfl⟩
          · subst h; exact Or.inl rfl
          · exact Or.inr ⟨l, hl, hgt, rfl⟩

private theorem stepAndRetire_activeChains_sublist (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) :
    (activeChains (stepAndRetire p pkSeed atAdrs lanes vals).1).Sublist (activeChains lanes) := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire, activeChains]
  | cons slot rest ih =>
    cases slot with
    | none =>
      simp only [stepAndRetire, activeChains, List.filterMap_cons, Option.map_none]
      exact ih vals
    | some ln =>
      simp only [stepAndRetire]
      split
      · simp only [activeChains, List.filterMap_cons, Option.map_none, Option.map_some]
        exact List.Sublist.cons ln.chain (ih _)
      · simp only [activeChains, List.filterMap_cons, Option.map_some]
        exact List.Sublist.cons_cons ln.chain (ih _)

private theorem stepAndRetire_vals_untouched (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) (c : Nat)
    (hnotin : ∀ ln, some ln ∈ lanes → ln.chain = c → ln.left - 1 ≠ 0) :
    (stepAndRetire p pkSeed atAdrs lanes vals).2[c]! = vals[c]! := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire]
  | cons slot rest ih =>
    cases slot with
    | none => exact ih vals (fun ln hl => hnotin ln (by simp [hl]))
    | some ln =>
      simp only [stepAndRetire]
      by_cases h1 : ln.left - 1 = 0
      · simp only [h1, ↓reduceIte]
        rw [ih _ (fun l hl => hnotin l (by simp [hl]))]
        have hne : ln.chain ≠ c := fun heq => hnotin ln (by simp) heq h1
        by_cases hc : c < vals.length
        · rw [getElem!_pos _ c (by simpa using hc), getElem!_pos _ c hc,
            List.getElem_set_ne (by omega)]
        · rw [getElem!_neg _ c (by simpa using hc), getElem!_neg _ c hc]
      · simp only [h1, ↓reduceIte]
        exact ih vals (fun l hl => hnotin l (by simp [hl]))

private theorem stepAndRetire_vals_retired (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) (ln : ChainLane)
    (hnodup : (activeChains lanes).Nodup)
    (hmem : some ln ∈ lanes)
    (hret : ln.left - 1 = 0)
    (hbound : ln.chain < vals.length) :
    (stepAndRetire p pkSeed atAdrs lanes vals).2[ln.chain]! =
      Spec.F p pkSeed { atAdrs ln.chain with word3 := ln.hash } ln.val := by
  induction lanes generalizing vals with
  | nil => simp at hmem
  | cons slot rest ih =>
    cases slot with
    | none =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
      simp only [activeChains, List.filterMap_cons, Option.map_none] at hnodup
      exact ih vals hnodup hmem hbound
    | some l =>
      simp only [activeChains, List.filterMap_cons, Option.map_some, List.nodup_cons] at hnodup
      simp only [List.mem_cons, Option.some.injEq] at hmem
      simp only [stepAndRetire]
      rcases hmem with rfl | hmem
      · simp only [hret, ↓reduceIte]
        rw [stepAndRetire_vals_untouched p pkSeed atAdrs rest _ ln.chain]
        · rw [getElem!_pos _ ln.chain (by simpa using hbound), List.getElem_set_self]
        · intro l' hl' heq
          exfalso
          exact hnodup.1 ((mem_activeChains_iff rest ln.chain).mpr ⟨l', hl', heq⟩)
      · split
        · exact ih _ hnodup.2 hmem (by simpa using hbound)
        · exact ih _ hnodup.2 hmem hbound

private theorem stepAndRetire_sum_le (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes) :
    ((stepAndRetire p pkSeed atAdrs lanes vals).1.map fun
      | none => 0 | some l => l.left).sum ≤
    (lanes.map fun | none => 0 | some l => l.left).sum := by
  induction lanes generalizing vals with
  | nil => simp [stepAndRetire]
  | cons slot rest ih =>
    cases slot with
    | none =>
      have := ih vals
      simp only [stepAndRetire, List.map_cons, List.sum_cons] at this ⊢
      omega
    | some l =>
      simp only [stepAndRetire]
      split
      · have := ih (vals.set l.chain (Spec.F p pkSeed { atAdrs l.chain with word3 := l.hash } l.val))
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega
      · have := ih vals
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega

private theorem stepAndRetire_sum_lt (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (lanes : List (Option ChainLane)) (vals : List Bytes)
    (hactive : ∃ ln, some ln ∈ lanes)
    (hpos : ∀ ln, some ln ∈ lanes → 0 < ln.left) :
    ((stepAndRetire p pkSeed atAdrs lanes vals).1.map fun
      | none => 0 | some ln => ln.left).sum <
      (lanes.map fun | none => 0 | some ln => ln.left).sum := by
  induction lanes generalizing vals with
  | nil => rcases hactive with ⟨_, h⟩; simp at h
  | cons slot rest ih =>
    cases slot with
    | none =>
      have hact' : ∃ ln, some ln ∈ rest := by
        rcases hactive with ⟨ln, h⟩
        simp at h
        exact ⟨ln, h⟩
      have hpos' : ∀ ln, some ln ∈ rest → 0 < ln.left := fun ln h => hpos ln (by simp [h])
      have h := ih vals hact' hpos'
      simp only [stepAndRetire, List.map_cons, List.sum_cons] at h ⊢
      omega
    | some ln =>
      have hln : 0 < ln.left := hpos ln (by simp)
      simp only [stepAndRetire]
      split
      · have := stepAndRetire_sum_le p pkSeed atAdrs rest
          (vals.set ln.chain (Spec.F p pkSeed { atAdrs ln.chain with word3 := ln.hash } ln.val))
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega
      · have := stepAndRetire_sum_le p pkSeed atAdrs rest vals
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega

/-- Loop invariant for `shake.rs::Chains::run`. -/
structure ChainsInv (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (initVals : List Bytes) (start steps : List Nat)
    (vals : List Bytes) (queue : List Nat) (lanes : List (Option ChainLane)) : Prop where
  vals_len : vals.length = initVals.length
  queue_nodup : queue.Nodup
  queue_bound : ∀ c ∈ queue, c < initVals.length ∧ 0 < steps[c]!
  lanes_nodup : (activeChains lanes).Nodup
  disjoint : ∀ ln, some ln ∈ lanes → ln.chain ∉ queue
  lane_valid : ∀ ln, some ln ∈ lanes →
    ln.chain < initVals.length ∧
    0 < ln.left ∧
    start[ln.chain]! ≤ ln.hash ∧
    ln.hash + ln.left = start[ln.chain]! + steps[ln.chain]! ∧
    ln.val = Spec.chain p initVals[ln.chain]! start[ln.chain]! (ln.hash - start[ln.chain]!)
      pkSeed (atAdrs ln.chain)
  queue_untouched : ∀ c ∈ queue, vals[c]! = initVals[c]!
  done_correct : ∀ c < initVals.length,
    c ∉ queue → (∀ ln, some ln ∈ lanes → ln.chain ≠ c) →
    vals[c]! = Spec.chain p initVals[c]! start[c]! steps[c]! pkSeed (atAdrs c)

private theorem refillLanes_preserves_inv (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (initVals : List Bytes) (start steps : List Nat)
    (vals : List Bytes) (queue : List Nat) (lanes : List (Option ChainLane))
    (hinv : ChainsInv p pkSeed atAdrs initVals start steps vals queue lanes) :
    let r := refillLanes vals start steps lanes queue
    ChainsInv p pkSeed atAdrs initVals start steps vals r.2 r.1 := by
  dsimp only
  obtain ⟨taken, hq, hmem, hperm⟩ := refillLanes_spec vals start steps lanes queue
  have hq_nodup : (taken ++ (refillLanes vals start steps lanes queue).2).Nodup := by
    rw [hq]; exact hinv.queue_nodup
  rw [List.nodup_append] at hq_nodup
  obtain ⟨htaken_nodup, hr2_nodup, htaken_disj⟩ := hq_nodup
  refine ⟨hinv.vals_len, hr2_nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact hinv.queue_bound c (hq ▸ List.mem_append_right taken hc)
  · rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hinv.lanes_nodup, htaken_nodup, ?_⟩
    intro c hc d hd heq
    subst heq
    obtain ⟨ln, hln, rfl⟩ := (mem_activeChains_iff lanes c).mp hc
    exact hinv.disjoint ln hln (hq ▸ List.mem_append_left _ hd)
  · intro ln hln hc
    rcases (hmem ln).mp hln with h1 | ⟨c, hc_taken, rfl⟩
    · exact hinv.disjoint ln h1 (hq ▸ List.mem_append_right taken hc)
    · exact htaken_disj c hc_taken c hc rfl
  · intro ln hln
    rcases (hmem ln).mp hln with h1 | ⟨c, hc_taken, rfl⟩
    · exact hinv.lane_valid ln h1
    · have hcb := hinv.queue_bound c (hq ▸ List.mem_append_left _ hc_taken)
      have hunt := hinv.queue_untouched c (hq ▸ List.mem_append_left _ hc_taken)
      refine ⟨hcb.1, hcb.2, Nat.le_refl _, rfl, ?_⟩
      simp [hunt, Spec.chain]
  · intro c hc
    exact hinv.queue_untouched c (hq ▸ List.mem_append_right taken hc)
  · intro c hc hnotq hnotl
    apply hinv.done_correct c hc
    · intro hcq
      rw [← hq, List.mem_append] at hcq
      rcases hcq with hct | hcr
      · exact hnotl { chain := c, hash := start[c]!, left := steps[c]!, val := vals[c]! }
          ((hmem _).mpr (Or.inr ⟨c, hct, rfl⟩)) rfl
      · exact hnotq hcr
    · intro ln hln
      exact hnotl ln ((hmem ln).mpr (Or.inl hln))

private theorem stepAndRetire_preserves_inv (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (initVals : List Bytes) (start steps : List Nat)
    (vals : List Bytes) (queue : List Nat) (lanes : List (Option ChainLane))
    (hinv : ChainsInv p pkSeed atAdrs initVals start steps vals queue lanes) :
    let r := stepAndRetire p pkSeed atAdrs lanes vals
    ChainsInv p pkSeed atAdrs initVals start steps r.2 queue r.1 := by
  dsimp only
  refine ⟨by rw [stepAndRetire_length, hinv.vals_len], hinv.queue_nodup, hinv.queue_bound, ?_, ?_, ?_, ?_, ?_⟩
  · exact hinv.lanes_nodup.sublist (stepAndRetire_activeChains_sublist p pkSeed atAdrs lanes vals)
  · intro ln' hln'
    obtain ⟨ln, hln, _, rfl⟩ := (stepAndRetire_lanes_mem p pkSeed atAdrs lanes vals ln').mp hln'
    exact hinv.disjoint ln hln
  · intro ln' hln'
    obtain ⟨ln, hln, hgt, rfl⟩ := (stepAndRetire_lanes_mem p pkSeed atAdrs lanes vals ln').mp hln'
    obtain ⟨hb, hpos, hle, hsum, hval⟩ := hinv.lane_valid ln hln
    refine ⟨hb, by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
    simp only
    have hsub : ln.hash + 1 - start[ln.chain]! = (ln.hash - start[ln.chain]!) + 1 := by omega
    have hadd : start[ln.chain]! + (ln.hash - start[ln.chain]!) = ln.hash := by omega
    rw [hsub, ← chain_step, hadd, hval]
  · intro c hc
    rw [stepAndRetire_vals_untouched p pkSeed atAdrs lanes vals c, hinv.queue_untouched c hc]
    intro ln hln heq
    exfalso
    exact hinv.disjoint ln hln (heq ▸ hc)
  · intro c hc hnotq hnotl
    by_cases hwas : ∃ ln, some ln ∈ lanes ∧ ln.chain = c
    · obtain ⟨ln, hln, rfl⟩ := hwas
      obtain ⟨hb, hpos, hle, hsum, hval⟩ := hinv.lane_valid ln hln
      have hret : ln.left - 1 = 0 := Classical.byContradiction fun hne => by
        have hgt : 1 < ln.left := by omega
        exact hnotl { ln with
          hash := ln.hash + 1,
          left := ln.left - 1,
          val := Spec.F p pkSeed { atAdrs ln.chain with word3 := ln.hash } ln.val }
          ((stepAndRetire_lanes_mem p pkSeed atAdrs lanes vals _).mpr ⟨ln, hln, hgt, rfl⟩) rfl
      rw [stepAndRetire_vals_retired p pkSeed atAdrs lanes vals ln hinv.lanes_nodup hln hret
          (by rw [hinv.vals_len]; exact hb)]
      have hsub : ln.hash - start[ln.chain]! + 1 = steps[ln.chain]! := by omega
      have hadd : start[ln.chain]! + (ln.hash - start[ln.chain]!) = ln.hash := by omega
      rw [← hsub, ← chain_step, hadd, hval]
    · rw [stepAndRetire_vals_untouched p pkSeed atAdrs lanes vals c]
      · exact hinv.done_correct c hc hnotq (fun ln hln heq => hwas ⟨ln, hln, heq⟩)
      · intro ln hln heq
        exact absurd ⟨ln, hln, heq⟩ hwas

/-- Model of the lane-sliced WOTS+ chain loop (`shake.rs::Chains::run`), parameterized by
SIMD width `parSize + 1 ≥ 1`. -/
def chainsLoop (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (start steps : List Nat) (vals : List Bytes)
    (queue : List Nat) (lanes : List (Option ChainLane))
    (fuel : Nat) : List Bytes :=
  match fuel with
  | 0 => vals
  | fuel + 1 =>
    let (lanes1, queue1) := refillLanes vals start steps lanes queue
    if lanes1.any Option.isSome then
      let (lanes2, vals2) := stepAndRetire p pkSeed atAdrs lanes1 vals
      chainsLoop p pkSeed atAdrs start steps vals2 queue1 lanes2 fuel
    else
      vals

private theorem chainsLoop_correct (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (initVals : List Bytes) (start steps : List Nat)
    (fuel : Nat) (vals : List Bytes) (queue : List Nat) (lanes : List (Option ChainLane))
    (hlanes_pos : 0 < lanes.length)
    (hinv : ChainsInv p pkSeed atAdrs initVals start steps vals queue lanes)
    (hfuel : totalStepsRemaining steps queue lanes < fuel) :
    ∀ c < initVals.length,
      (chainsLoop p pkSeed atAdrs start steps vals queue lanes fuel)[c]! =
        Spec.chain p initVals[c]! start[c]! steps[c]! pkSeed (atAdrs c) := by
  induction fuel generalizing vals queue lanes with
  | zero => omega
  | succ fuel ih =>
    unfold chainsLoop
    have hinv1 := refillLanes_preserves_inv p pkSeed atAdrs initVals start steps vals queue lanes hinv
    have hsteps1 := refillLanes_totalSteps vals start steps lanes queue
    cases hbusy : (refillLanes vals start steps lanes queue).1.any Option.isSome
    · simp only [hbusy, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hq_nil, hlanes_none⟩ :=
        refillLanes_none_empty vals start steps lanes queue hlanes_pos hbusy
      intro c hc
      exact hinv1.done_correct c hc (by simp [hq_nil]) (fun ln hln => absurd hln (hlanes_none ln))
    · simp only [hbusy, ↓reduceIte]
      have hact : ∃ ln, some ln ∈ (refillLanes vals start steps lanes queue).1 := by
        obtain ⟨slot, hmem, hsome⟩ := List.any_eq_true.mp hbusy
        cases slot with
        | none => simp at hsome
        | some ln => exact ⟨ln, hmem⟩
      have hpos : ∀ ln, some ln ∈ (refillLanes vals start steps lanes queue).1 → 0 < ln.left :=
        fun ln hln => (hinv1.lane_valid ln hln).2.1
      have hlt := stepAndRetire_sum_lt p pkSeed atAdrs
        (refillLanes vals start steps lanes queue).1 vals hact hpos
      have hinv2 := stepAndRetire_preserves_inv p pkSeed atAdrs initVals start steps vals
        (refillLanes vals start steps lanes queue).2 (refillLanes vals start steps lanes queue).1 hinv1
      have hlen2 : 0 < (stepAndRetire p pkSeed atAdrs
          (refillLanes vals start steps lanes queue).1 vals).1.length := by
        rw [stepAndRetire_lanes_length, refillLanes_length]; exact hlanes_pos
      have hfuel2 : totalStepsRemaining steps (refillLanes vals start steps lanes queue).2
          (stepAndRetire p pkSeed atAdrs (refillLanes vals start steps lanes queue).1 vals).1 < fuel := by
        unfold totalStepsRemaining at hsteps1 hfuel ⊢
        omega
      exact ih _ _ _ hlen2 hinv2 hfuel2

/-- Entry point for `shake.rs::Chains::run`: starts with `parSize + 1` empty lanes and
`longestFirstQueue steps`, with sufficient fuel `1 + totalStepsRemaining`. -/
def chainsRun (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (parSize : Nat) (vals : List Bytes) (start steps : List Nat) : List Bytes :=
  let q := longestFirstQueue steps
  let lanes := List.replicate (parSize + 1) none
  chainsLoop p pkSeed atAdrs start steps vals q lanes (1 + totalStepsRemaining steps q lanes)

/-- **Theorem 2b (Lane-sliced longest-first WOTS+ chain scheduler equivalence)**:
For any SIMD width `parSize + 1 ≥ 1`, `chainsRun` computes `Spec.chain` for every chain `c`. -/
theorem chainsRun_eq_spec (p : Params) (pkSeed : Bytes) (atAdrs : Nat → Adrs)
    (parSize : Nat) (vals : List Bytes) (start steps : List Nat)
    (hlen : steps.length = vals.length) :
    ∀ c < vals.length,
      (chainsRun p pkSeed atAdrs parSize vals start steps)[c]! =
        Spec.chain p vals[c]! start[c]! steps[c]! pkSeed (atAdrs c) := by
  unfold chainsRun
  apply chainsLoop_correct p pkSeed atAdrs vals start steps
  · simp
  · refine ⟨rfl, longestFirstQueue_nodup steps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have h := (mem_longestFirstQueue_iff steps c).mp hc
      exact ⟨by omega, h.2⟩
    · simp [activeChains]
    · intro ln hln; simp at hln
    · intro ln hln; simp at hln
    · intro _ _; rfl
    · intro c hc hnotq _
      have h0 : steps[c]! = 0 := Classical.byContradiction fun hne =>
        hnotq ((mem_longestFirstQueue_iff steps c).mpr ⟨by omega, by omega⟩)
      simp [h0, Spec.chain]
  · omega

/-- Model of `wots.rs::wots_pk_gen_many` (up to `KEYS = 8` keys):
batched `prf_sk_many` across `numKeys * p.len` chains, followed by lane-sliced `chainsRun`
for `p.w - 1` steps each, followed by per-key `T`. -/
def wotsPkGenMany (p : Params) (parSize : Nat) (skSeed pkSeed : Bytes) (adrs : Adrs)
    (first numKeys : Nat) : List Bytes :=
  let count := numKeys * p.len
  let sks := manyRun parSize (p.n / 8) (p.n / 8) count pkSeed
    (fun i => { wotsSkAdrs adrs with keypair := first + i / p.len, word2 := i % p.len })
    (fun _ => skSeed)
  let ends := chainsRun p pkSeed
    (fun i => { adrs with keypair := first + i / p.len, word2 := i % p.len })
    parSize sks (List.replicate count 0) (List.replicate count (p.w - 1))
  (List.range numKeys).map fun j =>
    let tmp := (List.range p.len).flatMap fun c => ends[j * p.len + c]!
    Spec.T p pkSeed { wotsPkAdrs adrs with keypair := first + j } tmp

/-- **Theorem 2c (8-way batched WOTS+ key generation equivalence)**:
Every key `j < numKeys` produced by `wotsPkGenMany` equals
`Spec.wotsPkGen p skSeed pkSeed { adrs with keypair := first + j }`. -/
theorem wotsPkGenMany_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (adrs : Adrs) (first numKeys : Nat)
    (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (j : Nat) (hj : j < numKeys) :
    (wotsPkGenMany p parSize skSeed pkSeed adrs first numKeys)[j]! =
      Spec.wotsPkGen p skSeed pkSeed { adrs with keypair := first + j } := by
  have hlen : (wotsPkGenMany p parSize skSeed pkSeed adrs first numKeys).length = numKeys := by
    simp [wotsPkGenMany]
  rw [getElem!_pos _ j (by omega)]
  simp only [wotsPkGenMany, List.getElem_map, List.getElem_range]
  unfold Spec.wotsPkGen
  have hpkAdrs : { wotsPkAdrs adrs with keypair := first + j } =
      wotsPkAdrs { adrs with keypair := first + j } := by
    simp [wotsPkAdrs, Adrs.setTypeAndClear]
  rw [hpkAdrs]
  congr 1
  apply flatMap_congr
  intro c hc
  rw [List.mem_range] at hc
  have hplen_pos : 0 < p.len := by omega
  have hidx_lt : j * p.len + c < numKeys * p.len := by
    calc j * p.len + c < j * p.len + p.len := by omega
      _ = (j + 1) * p.len := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ numKeys * p.len := Nat.mul_le_mul_right p.len (by omega)
  have hsks_len :
      (manyRun parSize (p.n / 8) (p.n / 8) (numKeys * p.len) pkSeed
        (fun i => { wotsSkAdrs adrs with keypair := first + i / p.len, word2 := i % p.len })
        (fun _ => skSeed)).length = numKeys * p.len := manyRun_length ..
  rw [chainsRun_eq_spec p pkSeed _ parSize _ _ _ (by simp [manyRun_length]) (j * p.len + c)
      (by rw [manyRun_length]; exact hidx_lt)]
  have hdiv : (j * p.len + c) / p.len = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hplen_pos, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (j * p.len + c) % p.len = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hstart : (List.replicate (numKeys * p.len) 0)[j * p.len + c]! = 0 := by
    rw [getElem!_pos _ _ (by simpa using hidx_lt), List.getElem_replicate]
  have hsteps : (List.replicate (numKeys * p.len) (p.w - 1))[j * p.len + c]! = p.w - 1 := by
    rw [getElem!_pos _ _ (by simpa using hidx_lt), List.getElem_replicate]
  rw [hstart, hsteps, hdiv, hmod]
  rw [manyRun_fixed_eq_PRF p hfam hval parSize (numKeys * p.len) pkSeed skSeed hpk hsk _ _ hidx_lt]
  rw [hdiv, hmod]
  have hskAdrs : { wotsSkAdrs adrs with keypair := first + j, word2 := c } =
      { wotsSkAdrs { adrs with keypair := first + j } with word2 := c } := by
    simp [wotsSkAdrs, Adrs.setTypeAndClear]
  rw [hskAdrs]

/-! ## Section 3: Batched FORS and XMSS tree hashing -/

/-- Height of batched FORS subtrees (`fors.rs::BATCH_HEIGHT = 7`). -/
def FORS_BATCH_HEIGHT : Nat := 7

/-- Height of batched XMSS subtrees (`xmss.rs::BATCH_HEIGHT = 3`). -/
def XMSS_BATCH_HEIGHT : Nat := 3

/-- One level of pairwise `h_many` reduction (`fors.rs::fors_subtree` / `xmss.rs::xmss_subtree`). -/
def reduceTreeLevel (p : Params) (parSize : Nat) (pkSeed : Bytes) (adrs : Adrs)
    (nodes : List Bytes) (level first : Nat) : List Bytes :=
  let count := nodes.length / 2
  manyRun parSize (p.n / 8) (2 * (p.n / 8)) count pkSeed
    (fun idx => { adrs with word2 := level, word3 := first + idx })
    (fun idx => nodes[2 * idx]! ++ nodes[2 * idx + 1]!)

/-- Iterative bottom-up reduction of `2^z` leaves over `z` levels via `reduceTreeLevel`. -/
def reduceTreeLevels (p : Params) (parSize : Nat) (pkSeed : Bytes) (adrs : Adrs)
    (i z : Nat) (leaves : List Bytes) : List Bytes :=
  (List.range z).foldl (fun nodes d =>
    let level := d + 1
    reduceTreeLevel p parSize pkSeed adrs nodes level (i * 2 ^ (z - level))) leaves

/-- Model of `fors.rs::fors_subtree`: computes `2^z` FORS leaves via `prf_sk_many` + `f_many`,
then reduces `z` levels via `h_many`. -/
def forsSubtree (p : Params) (parSize : Nat) (skSeed pkSeed : Bytes)
    (i z : Nat) (adrs : Adrs) : Bytes :=
  let leaves := 2 ^ z
  let first := i * leaves
  let sks := manyRun parSize (p.n / 8) (p.n / 8) leaves pkSeed
    (fun leaf => { adrs.setTypeAndClear FORS_PRF with keypair := adrs.keypair, word3 := first + leaf })
    (fun _ => skSeed)
  let lvl0 := manyRun parSize (p.n / 8) (p.n / 8) leaves pkSeed
    (fun leaf => { adrs with word2 := 0, word3 := first + leaf })
    (fun leaf => sks[leaf]!)
  (reduceTreeLevels p parSize pkSeed adrs i z lvl0)[0]!

/-- Model of `fors.rs::fors_node`: uses `forsSubtree` when `z ≤ FORS_BATCH_HEIGHT`, else recurses. -/
def forsNodeBatched (p : Params) (parSize : Nat) (skSeed pkSeed : Bytes)
    (i : Nat) (z : Nat) (adrs : Adrs) : Bytes :=
  match z with
  | 0 => forsSubtree p parSize skSeed pkSeed i 0 adrs
  | z + 1 =>
    if z + 1 ≤ FORS_BATCH_HEIGHT then
      forsSubtree p parSize skSeed pkSeed i (z + 1) adrs
    else
      let lnode := forsNodeBatched p parSize skSeed pkSeed (2 * i) z adrs
      let rnode := forsNodeBatched p parSize skSeed pkSeed (2 * i + 1) z adrs
      Spec.H p pkSeed { adrs with word2 := z + 1, word3 := i } (lnode ++ rnode)

/-- Model of `fors.rs::fors_sign` using `forsNodeBatched`. -/
def forsSignBatched (p : Params) (parSize : Nat) (md skSeed pkSeed : Bytes) (adrs : Adrs) : Bytes :=
  let indices := base2b md p.a p.k
  (List.range p.k).flatMap fun i =>
    forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + indices[i]!) ++
      (List.range p.a).flatMap fun j =>
        let s := (indices[i]! / 2 ^ j) ^^^ 1
        forsNodeBatched p parSize skSeed pkSeed (i * 2 ^ (p.a - j) + s) j adrs

private theorem prf_shake_length (p : Params) (hfam : p.family = .shake)
    (pkSeed skSeed : Bytes) (adrs : Adrs) :
    (Spec.PRF p pkSeed skSeed adrs).length = p.n := by
  simp [Spec.PRF, hfam]

private theorem forsNode_length (p : Params) (hfam : p.family = .shake)
    (skSeed pkSeed : Bytes) (i z : Nat) (adrs : Adrs) :
    (Spec.forsNode p skSeed i z pkSeed adrs).length = p.n := by
  cases z with
  | zero => simp [Spec.forsNode, Spec.F, hfam]
  | succ z => simp [Spec.forsNode, Spec.H, hfam]

private theorem reduceTreeLevels_fors (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (adrs : Adrs)
    (hpk : pkSeed.length = p.n) (i z : Nat) (lvl0 : List Bytes)
    (hlen0 : lvl0.length = 2 ^ z)
    (hval0 : ∀ idx < 2 ^ z, lvl0[idx]! = Spec.forsNode p skSeed (i * 2 ^ z + idx) 0 pkSeed adrs) :
    ∀ k ≤ z,
      let nodes := (List.range k).foldl (fun nodes d =>
        reduceTreeLevel p parSize pkSeed adrs nodes (d + 1) (i * 2 ^ (z - (d + 1)))) lvl0
      nodes.length = 2 ^ (z - k) ∧
      ∀ idx < 2 ^ (z - k),
        nodes[idx]! = Spec.forsNode p skSeed (i * 2 ^ (z - k) + idx) k pkSeed adrs := by
  intro k hk
  induction k with
  | zero =>
    simpa [Nat.sub_zero] using And.intro hlen0 hval0
  | succ k ih =>
    obtain ⟨hlen_k, hval_k⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let nodes := (List.range k).foldl (fun nodes d =>
      reduceTreeLevel p parSize pkSeed adrs nodes (d + 1) (i * 2 ^ (z - (d + 1)))) lvl0
    change (reduceTreeLevel p parSize pkSeed adrs nodes (k + 1) (i * 2 ^ (z - (k + 1)))).length =
        2 ^ (z - (k + 1)) ∧
      ∀ idx < 2 ^ (z - (k + 1)),
        (reduceTreeLevel p parSize pkSeed adrs nodes (k + 1) (i * 2 ^ (z - (k + 1))))[idx]! =
          Spec.forsNode p skSeed (i * 2 ^ (z - (k + 1)) + idx) (k + 1) pkSeed adrs
    have hpow : 2 ^ (z - k) = 2 * 2 ^ (z - (k + 1)) := by
      have hsub : z - k = (z - (k + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hnodes_len : nodes.length = 2 ^ (z - k) := hlen_k
    have hdiv : nodes.length / 2 = 2 ^ (z - (k + 1)) := by rw [hnodes_len, hpow]; omega
    refine ⟨by simp [reduceTreeLevel, manyRun_length, hdiv], ?_⟩
    intro idx hidx
    unfold reduceTreeLevel
    rw [hdiv]
    have hpairs : ∀ j < 2 ^ (z - (k + 1)),
        (nodes[2 * j]! ++ nodes[2 * j + 1]!).length = 2 * p.n := by
      intro j hj
      rw [List.length_append, hval_k (2 * j) (by omega), hval_k (2 * j + 1) (by omega),
          forsNode_length p hfam, forsNode_length p hfam]
      omega
    rw [manyRun_pairs_eq_H p hfam hval parSize (2 ^ (z - (k + 1))) pkSeed hpk _ nodes hpairs idx hidx]
    rw [hval_k (2 * idx) (by omega), hval_k (2 * idx + 1) (by omega)]
    have hmul : i * 2 ^ (z - k) = 2 * (i * 2 ^ (z - (k + 1))) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm i 2, Nat.mul_assoc]
    have hleft : i * 2 ^ (z - k) + 2 * idx = 2 * (i * 2 ^ (z - (k + 1)) + idx) := by
      rw [hmul]; omega
    have hright : i * 2 ^ (z - k) + (2 * idx + 1) = 2 * (i * 2 ^ (z - (k + 1)) + idx) + 1 := by
      rw [hmul]; omega
    rw [hleft, hright]
    rfl

/-- **Theorem 3a (Batched FORS subtree equivalence)**:
`forsSubtree` equals `Spec.forsNode` for any height `z`. -/
theorem forsSubtree_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (i z : Nat) (adrs : Adrs) :
    forsSubtree p parSize skSeed pkSeed i z adrs = Spec.forsNode p skSeed i z pkSeed adrs := by
  unfold forsSubtree reduceTreeLevels
  let sks := manyRun parSize (p.n / 8) (p.n / 8) (2 ^ z) pkSeed
    (fun leaf => { adrs.setTypeAndClear FORS_PRF with keypair := adrs.keypair, word3 := i * 2 ^ z + leaf })
    (fun _ => skSeed)
  let lvl0 := manyRun parSize (p.n / 8) (p.n / 8) (2 ^ z) pkSeed
    (fun leaf => { adrs with word2 := 0, word3 := i * 2 ^ z + leaf })
    (fun leaf => sks[leaf]!)
  have hsks_len : sks.length = 2 ^ z := manyRun_length ..
  have hsks_val : ∀ leaf < 2 ^ z, sks[leaf]! = Spec.forsSkGen p skSeed pkSeed adrs (i * 2 ^ z + leaf) := by
    intro leaf hleaf
    exact manyRun_fixed_eq_PRF p hfam hval parSize (2 ^ z) pkSeed skSeed hpk hsk _ leaf hleaf
  have hsks_item_len : ∀ leaf < sks.length, sks[leaf]!.length = p.n := by
    intro leaf hleaf
    rw [hsks_val leaf (by omega)]
    exact prf_shake_length p hfam pkSeed skSeed _
  have hlvl0_len : lvl0.length = 2 ^ z := manyRun_length ..
  have hlvl0_val : ∀ leaf < 2 ^ z,
      lvl0[leaf]! = Spec.forsNode p skSeed (i * 2 ^ z + leaf) 0 pkSeed adrs := by
    intro leaf hleaf
    have h := manyRun_inPlace_eq_F p hfam hval parSize pkSeed hpk
      (fun l => { adrs with word2 := 0, word3 := i * 2 ^ z + l }) sks hsks_item_len leaf (by omega)
    rw [hsks_len] at h
    rw [h, hsks_val leaf hleaf]
    rfl
  obtain ⟨_, hroot⟩ := reduceTreeLevels_fors p hfam hval parSize skSeed pkSeed adrs hpk i z lvl0
    hlvl0_len hlvl0_val z (Nat.le_refl z)
  have h0 := hroot 0 (by simp)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h0
  exact h0

/-- **Theorem 3b (Batched `fors_node` equivalence)**:
`forsNodeBatched` equals `Spec.forsNode` for every height `z`. -/
theorem forsNodeBatched_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (i z : Nat) (adrs : Adrs) :
    forsNodeBatched p parSize skSeed pkSeed i z adrs = Spec.forsNode p skSeed i z pkSeed adrs := by
  induction z generalizing i with
  | zero => exact forsSubtree_eq_spec p hfam hval parSize skSeed pkSeed hpk hsk i 0 adrs
  | succ z ih =>
    unfold forsNodeBatched
    split
    · exact forsSubtree_eq_spec p hfam hval parSize skSeed pkSeed hpk hsk i (z + 1) adrs
    · rw [ih (2 * i), ih (2 * i + 1)]
      rfl

/-- **Theorem 3c (Batched `fors_sign` equivalence)**:
`forsSignBatched` equals `Spec.forsSign`. -/
theorem forsSignBatched_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (md skSeed pkSeed : Bytes) (adrs : Adrs)
    (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n) :
    forsSignBatched p parSize md skSeed pkSeed adrs = Spec.forsSign p md skSeed pkSeed adrs := by
  unfold forsSignBatched Spec.forsSign
  apply flatMap_congr
  intro i _
  congr 1
  apply flatMap_congr
  intro j _
  exact forsNodeBatched_eq_spec p hfam hval parSize skSeed pkSeed hpk hsk _ j adrs

/-- Model of `xmss.rs::xmss_subtree`: computes `2^height` WOTS+ public keys via `wotsPkGenMany`,
then reduces `height` levels via `h_many`. -/
def xmssSubtree (p : Params) (parSize : Nat) (skSeed pkSeed : Bytes)
    (node height : Nat) (adrs : Adrs) : Bytes :=
  let leaves := 2 ^ height
  let lvl0 := wotsPkGenMany p parSize skSeed pkSeed
    (adrs.setTypeAndClear WOTS_HASH) (node * leaves) leaves
  (reduceTreeLevels p parSize pkSeed (adrs.setTypeAndClear TREE) node height lvl0)[0]!

/-- Model of `xmss.rs::xmss_node`: uses `xmssSubtree` when `height ≤ XMSS_BATCH_HEIGHT`,
else recurses. -/
def xmssNodeBatched (p : Params) (parSize : Nat) (skSeed pkSeed : Bytes)
    (node height : Nat) (adrs : Adrs) : Bytes :=
  match height with
  | 0 => xmssSubtree p parSize skSeed pkSeed node 0 adrs
  | height + 1 =>
    if height + 1 ≤ XMSS_BATCH_HEIGHT then
      xmssSubtree p parSize skSeed pkSeed node (height + 1) adrs
    else
      let lnode := xmssNodeBatched p parSize skSeed pkSeed (2 * node) height adrs
      let rnode := xmssNodeBatched p parSize skSeed pkSeed (2 * node + 1) height adrs
      Spec.H p pkSeed { adrs.setTypeAndClear TREE with word2 := height + 1, word3 := node }
        (lnode ++ rnode)

private theorem xmssNode_length (p : Params) (hfam : p.family = .shake)
    (skSeed pkSeed : Bytes) (i z : Nat) (adrs : Adrs) :
    (Spec.xmssNode p skSeed i z pkSeed adrs).length = p.n := by
  cases z with
  | zero => simp [Spec.xmssNode, Spec.wotsPkGen, Spec.T, hfam]
  | succ z => simp [Spec.xmssNode, Spec.H, hfam]

private theorem reduceTreeLevels_xmss (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (adrs : Adrs)
    (hpk : pkSeed.length = p.n) (node height : Nat) (lvl0 : List Bytes)
    (hlen0 : lvl0.length = 2 ^ height)
    (hval0 : ∀ idx < 2 ^ height,
      lvl0[idx]! = Spec.xmssNode p skSeed (node * 2 ^ height + idx) 0 pkSeed adrs) :
    ∀ k ≤ height,
      let nodes := (List.range k).foldl (fun nodes d =>
        reduceTreeLevel p parSize pkSeed (adrs.setTypeAndClear TREE) nodes (d + 1)
          (node * 2 ^ (height - (d + 1)))) lvl0
      nodes.length = 2 ^ (height - k) ∧
      ∀ idx < 2 ^ (height - k),
        nodes[idx]! = Spec.xmssNode p skSeed (node * 2 ^ (height - k) + idx) k pkSeed adrs := by
  intro k hk
  induction k with
  | zero =>
    simpa [Nat.sub_zero] using And.intro hlen0 hval0
  | succ k ih =>
    obtain ⟨hlen_k, hval_k⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let nodes := (List.range k).foldl (fun nodes d =>
      reduceTreeLevel p parSize pkSeed (adrs.setTypeAndClear TREE) nodes (d + 1)
        (node * 2 ^ (height - (d + 1)))) lvl0
    change (reduceTreeLevel p parSize pkSeed (adrs.setTypeAndClear TREE) nodes (k + 1)
        (node * 2 ^ (height - (k + 1)))).length = 2 ^ (height - (k + 1)) ∧
      ∀ idx < 2 ^ (height - (k + 1)),
        (reduceTreeLevel p parSize pkSeed (adrs.setTypeAndClear TREE) nodes (k + 1)
          (node * 2 ^ (height - (k + 1))))[idx]! =
          Spec.xmssNode p skSeed (node * 2 ^ (height - (k + 1)) + idx) (k + 1) pkSeed adrs
    have hpow : 2 ^ (height - k) = 2 * 2 ^ (height - (k + 1)) := by
      have hsub : height - k = (height - (k + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hnodes_len : nodes.length = 2 ^ (height - k) := hlen_k
    have hdiv : nodes.length / 2 = 2 ^ (height - (k + 1)) := by rw [hnodes_len, hpow]; omega
    refine ⟨by simp [reduceTreeLevel, manyRun_length, hdiv], ?_⟩
    intro idx hidx
    unfold reduceTreeLevel
    rw [hdiv]
    have hpairs : ∀ j < 2 ^ (height - (k + 1)),
        (nodes[2 * j]! ++ nodes[2 * j + 1]!).length = 2 * p.n := by
      intro j hj
      rw [List.length_append, hval_k (2 * j) (by omega), hval_k (2 * j + 1) (by omega),
          xmssNode_length p hfam, xmssNode_length p hfam]
      omega
    rw [manyRun_pairs_eq_H p hfam hval parSize (2 ^ (height - (k + 1))) pkSeed hpk _ nodes hpairs idx hidx]
    rw [hval_k (2 * idx) (by omega), hval_k (2 * idx + 1) (by omega)]
    have hmul : node * 2 ^ (height - k) = 2 * (node * 2 ^ (height - (k + 1))) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm node 2, Nat.mul_assoc]
    have hleft : node * 2 ^ (height - k) + 2 * idx = 2 * (node * 2 ^ (height - (k + 1)) + idx) := by
      rw [hmul]; omega
    have hright : node * 2 ^ (height - k) + (2 * idx + 1) =
        2 * (node * 2 ^ (height - (k + 1)) + idx) + 1 := by
      rw [hmul]; omega
    rw [hleft, hright]
    rfl

/-- **Theorem 3d (Batched XMSS subtree equivalence)**:
`xmssSubtree` equals `Spec.xmssNode` for any `height`. -/
theorem xmssSubtree_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (node height : Nat) (adrs : Adrs) :
    xmssSubtree p parSize skSeed pkSeed node height adrs =
      Spec.xmssNode p skSeed node height pkSeed adrs := by
  unfold xmssSubtree reduceTreeLevels
  let lvl0 := wotsPkGenMany p parSize skSeed pkSeed
    (adrs.setTypeAndClear WOTS_HASH) (node * 2 ^ height) (2 ^ height)
  have hlvl0_len : lvl0.length = 2 ^ height := by simp [lvl0, wotsPkGenMany]
  have hlvl0_val : ∀ idx < 2 ^ height,
      lvl0[idx]! = Spec.xmssNode p skSeed (node * 2 ^ height + idx) 0 pkSeed adrs := by
    intro idx hidx
    rw [wotsPkGenMany_eq_spec p hfam hval parSize skSeed pkSeed
        (adrs.setTypeAndClear WOTS_HASH) (node * 2 ^ height) (2 ^ height) hpk hsk idx hidx]
    rfl
  obtain ⟨_, hroot⟩ := reduceTreeLevels_xmss p hfam hval parSize skSeed pkSeed adrs hpk node height
    lvl0 hlvl0_len hlvl0_val height (Nat.le_refl height)
  have h0 := hroot 0 (by simp)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h0
  exact h0

/-- **Theorem 3e (Batched `xmss_node` equivalence)**:
`xmssNodeBatched` equals `Spec.xmssNode` for every `height`. -/
theorem xmssNodeBatched_eq_spec (p : Params) (hfam : p.family = .shake) (hval : p.Valid)
    (parSize : Nat) (skSeed pkSeed : Bytes) (hpk : pkSeed.length = p.n) (hsk : skSeed.length = p.n)
    (node height : Nat) (adrs : Adrs) :
    xmssNodeBatched p parSize skSeed pkSeed node height adrs =
      Spec.xmssNode p skSeed node height pkSeed adrs := by
  induction height generalizing node with
  | zero => exact xmssSubtree_eq_spec p hfam hval parSize skSeed pkSeed hpk hsk node 0 adrs
  | succ height ih =>
    unfold xmssNodeBatched
    split
    · exact xmssSubtree_eq_spec p hfam hval parSize skSeed pkSeed hpk hsk node (height + 1) adrs
    · rw [ih (2 * node), ih (2 * node + 1)]
      rfl

end slhdsa.ShakeFusedBlock
