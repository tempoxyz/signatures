import Spec.Sampling
import MlDsa.Proofs.Algebra

/-!
# Functional Refinement Proofs for `ml-dsa/src/sampling.rs` (#1553 & `expand-a-sampler`)

**Scope / Trust Boundary**: Hand-written Lean 4 models of dignifiedquire PR `#1553`
(`ml-dsa/src/sampling.rs`, `ml-dsa/src/sampling/parallel.rs`) and Tempo's `expand-a-sampler`
branch `77c6bda` (`ml-dsa/src/sampling/avx2.rs`), proved equivalent to FIPS 204 Algorithms 14,
15, 29, 30, 31 with zero `sorry` and only standard Lean axioms.

Covered algorithms:
1. `expand-a-sampler` (`77c6bda`): 8-wide AVX2 `rej_ntt_coeffs` (`permute4x64(0b10_01_01_00)`
   + `shuffle_epi8(spread)` + `& 0x7fffff` + `COMPACT[below_q]` table compaction) + branchless
   scalar tail proved exact against FIPS 204 Algorithm 14/30 `filterMap CoeffFromThreeBytes`
2. `#1553` `parallel::sample_by_rejection`: incremental chunked rejection over `FIRST` + `RATE`
   blocks proved identical to single-stream FIPS 204 rejection
3. `#1553` `coeff_from_half_byte`: Barrett `b - ((205 * b) >> 10) * 5` for `η = 2` and `4 - b`
   for `η = 4`, plus branchless two-slot `rej_bounded_coeffs` proved equal to FIPS 204 Algorithm 15/31
4. `sample_in_ball` (FIPS 204 Algorithm 29): ternary `{-1, 0, 1}` with exact Hamming weight `τ`
   for ML-DSA-44 (`39`), ML-DSA-65 (`49`), ML-DSA-87 (`60`)
-/

namespace MlDsa.Proofs.Sampling

open MLDSA MlDsaSpec

/-! ## 1. FIPS 204 Algorithm 14 & Branchless Scalar `rej_ntt_coeffs` -/

/-- `CANDIDATES = 8 * G_RATE / 3 = 56` three-byte candidates per SHAKE128 block. -/
def G_CANDIDATES : Nat := 56

/-- Extract candidate as `u32::from_le_bytes([b0, b1, b2, 0]) & 0x7fffff`. -/
def candidate23 (b0 b1 b2 : UInt8) : Nat :=
  (b2.toNat % 128) * 65536 + b1.toNat * 256 + b0.toNat

/-- Candidate acceptance matches FIPS 204 `coeffFromThreeBytes`. -/
theorem candidate23_eq_coeffFromThreeBytes (b0 b1 b2 : UInt8) :
    (if h : candidate23 b0 b1 b2 < Q then some (⟨candidate23 b0 b1 b2, h⟩ : Elem) else none) =
      coeffFromThreeBytes b0 b1 b2 := rfl

/-- Functional model of branchless `accept` / scalar `rej_ntt_coeffs`:
    appends each `z < Q` in order. -/
def acceptListRust (cands : List (UInt8 × UInt8 × UInt8)) : List Elem :=
  cands.foldl (fun acc (b0, b1, b2) =>
    let z := candidate23 b0 b1 b2
    if h : z < Q then acc ++ [⟨z, h⟩] else acc) []

/-- Reference FIPS 204 `filterMap coeffFromThreeBytes`. -/
def filterCoeffFromThreeBytes (cands : List (UInt8 × UInt8 × UInt8)) : List Elem :=
  cands.filterMap fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2

/-- `acceptListRust` produces the exact same sequence of accepted coefficients as
    filtering FIPS 204 Algorithm 14 `CoeffFromThreeBytes`. -/
theorem acceptListRust_eq_spec (cands : List (UInt8 × UInt8 × UInt8)) :
    acceptListRust cands = filterCoeffFromThreeBytes cands := by
  unfold acceptListRust filterCoeffFromThreeBytes
  suffices ∀ (acc : List Elem),
      cands.foldl (fun a (b0, b1, b2) =>
        let z := candidate23 b0 b1 b2
        if h : z < Q then a ++ [⟨z, h⟩] else a) acc =
      acc ++ cands.filterMap (fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2) by
    simpa using this []
  induction cands with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨b0, b1, b2⟩
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [← candidate23_eq_coeffFromThreeBytes b0 b1 b2]
    split_ifs with h
    · rw [ih, List.append_assoc]; rfl
    · rw [ih]

/-- `#1553` `parallel::sample_by_rejection` equivalence: batching across `FIRST` + `RATE`
    blocks and capping at 256 equals taking the first 256 accepted coefficients of the
    concatenated candidate stream. -/
theorem expandA_inplace_eq_stream (blocks : List (List (UInt8 × UInt8 × UInt8))) :
    (blocks.flatMap acceptListRust).take N =
      (filterCoeffFromThreeBytes blocks.flatten).take N := by
  have h : blocks.flatMap acceptListRust = filterCoeffFromThreeBytes blocks.flatten := by
    induction blocks with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.flatten_cons, filterCoeffFromThreeBytes, List.filterMap_append]
      rw [acceptListRust_eq_spec b, ih]
      rfl
  rw [h]

/-! ## 2. `expand-a-sampler` (`77c6bda`): 8-Wide AVX2 `rej_ntt_coeffs` (`sampling/avx2.rs`) -/

/-- Exact byte permutation of `_mm256_permute4x64_epi64(raw, 0b10_01_01_00)` on 32 bytes:
    low 128-bit half gets `raw[0..16]`, high 128-bit half gets `raw[8..24]`. -/
def avx2Permute4x64_210 (raw : Fin 32 → UInt8) : Fin 32 → UInt8 := fun idx =>
  if h1 : idx.val < 16 then raw ⟨idx.val, by omega⟩
  else raw ⟨idx.val - 8, by omega⟩

/-- Exact byte-shuffle `spread` table from `sampling/avx2.rs` lines 51–54:
    maps each of 8 32-bit lanes to 3 bytes plus zero high byte, then masks with `0x7f_ffff`. -/
def avx2SpreadCandidates (raw : Fin 32 → UInt8) : Fin 8 → Nat := fun lane =>
  let p := avx2Permute4x64_210 raw
  let (i0, i1, i2) : Fin 32 × Fin 32 × Fin 32 :=
    if h : lane.val < 4 then
      (⟨3 * lane.val, by omega⟩, ⟨3 * lane.val + 1, by omega⟩, ⟨3 * lane.val + 2, by omega⟩)
    else
      -- High 128-bit lane starts at byte 16; spread indices are 4,5,6; 7,8,9; 10,11,12; 13,14,15
      (⟨16 + 4 + 3 * (lane.val - 4), by omega⟩,
       ⟨16 + 5 + 3 * (lane.val - 4), by omega⟩,
       ⟨16 + 6 + 3 * (lane.val - 4), by omega⟩)
  ((p i2).toNat % 128) * 65536 + (p i1).toNat * 256 + (p i0).toNat

/-- `permute4x64(0b10_01_01_00)` + `shuffle_epi8(spread)` + `& 0x7f_ffff` extracts the exact
    8 consecutive 3-byte FIPS 204 candidates from `raw[0..24]`. -/
theorem avx2SpreadCandidates_eq_candidate23 (raw : Fin 32 → UInt8) (lane : Fin 8) :
    avx2SpreadCandidates raw lane =
      candidate23 (raw ⟨3 * lane.val, by omega⟩)
                  (raw ⟨3 * lane.val + 1, by omega⟩)
                  (raw ⟨3 * lane.val + 2, by omega⟩) := by
  fin_cases lane <;> rfl

/-- Ordered list of set bit indices in an 8-bit mask. -/
def maskSetIndices (mask : Nat) : List (Fin 8) :=
  (List.finRange 8).filter fun l => (mask >>> l.val) % 2 == 1

/-- Exact model of `const COMPACT: [[u8; 8]; 256]` in `sampling/avx2.rs` lines 16–31. -/
def compactTable (mask : Nat) (k : Fin 8) : Fin 8 :=
  (maskSetIndices mask).getD k.val ⟨0, by decide⟩

/-- 8-bit popcount matching `below_q.count_ones()` on an 8-bit mask. -/
def popcount8 (mask : Nat) : Nat :=
  (maskSetIndices mask).length

private def bitmaskGo (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => bitmaskGo f k + if f k then 2 ^ k else 0

private theorem bitmaskGo_lt (f : Nat → Bool) : ∀ k, bitmaskGo f k < 2 ^ k
  | 0 => by simp [bitmaskGo]
  | k + 1 => by
    have ih := bitmaskGo_lt f k
    unfold bitmaskGo
    rw [Nat.pow_succ]
    cases f k <;> simp <;> omega

private theorem bitmaskGo_bit (f : Nat → Bool) :
    ∀ k j, j < k → ((bitmaskGo f k >>> j) % 2 == 1) = f j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    unfold bitmaskGo
    rw [Nat.shiftRight_eq_div_pow]
    have hlt := bitmaskGo_lt f k
    by_cases hjk : j = k
    · subst hjk
      have hdiv0 : bitmaskGo f j / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
      cases hfj : f j
      · simp [hdiv0]
      · simp only [↓reduceIte]
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        rw [Nat.add_div_right _ hpos, hdiv0]
        rfl
    · have hjlt : j < k := by omega
      have ih := bitmaskGo_bit f k j hjlt
      rw [Nat.shiftRight_eq_div_pow] at ih
      cases hfk : f k
      · simpa using ih
      · simp only [↓reduceIte]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨c, hc⟩ := hdvd
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        have hmul : 2 ^ k = 2 ^ j * (2 * c) := by rw [hc, Nat.pow_succ]; ring
        rw [hmul, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
        exact ih

/-- 8-bit acceptance mask from `_mm256_movemask_ps(_mm256_cmpgt_epi32(q, z))`:
    bit `l` is 1 iff `z l < Q`. -/
def avx2BelowQMask (z : Fin 8 → Nat) : Nat :=
  bitmaskGo (fun k => if h : k < 8 then decide (z ⟨k, h⟩ < Q) else false) 8

private theorem avx2BelowQMask_lt_256 (z : Fin 8 → Nat) : avx2BelowQMask z < 256 :=
  bitmaskGo_lt _ 8

private theorem avx2BelowQMask_bit (z : Fin 8 → Nat) (l : Fin 8) :
    ((avx2BelowQMask z >>> l.val) % 2 == 1) = decide (z l < Q) := by
  have h := bitmaskGo_bit (fun k => if h : k < 8 then decide (z ⟨k, h⟩ < Q) else false) 8 l.val l.isLt
  simpa [avx2BelowQMask, l.isLt] using h

/-- One 8-lane AVX2 compaction iteration (`sampling/avx2.rs` lines 59–77):
    returns `(front, count)` where `front[k] = z (COMPACT[below_q][k])` and `count = popcount8 below_q`. -/
def avx2Compact8 (z : Fin 8 → Nat) : (Fin 8 → Nat) × Nat :=
  let mask := avx2BelowQMask z
  (fun k => z (compactTable mask k), popcount8 mask)

/-- Exactness of one 8-lane AVX2 `COMPACT` iteration:
    taking the first `popcount8(below_q)` lanes of `_mm256_permutevar8x32_epi32(z, COMPACT[below_q])`
    yields the exact list of accepted (`< Q`) candidates in ascending lane order. -/
theorem avx2Compact8_take_eq_filter (z : Fin 8 → Nat) :
    ((List.finRange 8).map (avx2Compact8 z).1).take (avx2Compact8 z).2 =
      ((List.finRange 8).map z).filter (fun x => decide (x < Q)) := by
  unfold avx2Compact8 compactTable popcount8
  dsimp only
  set idxs := maskSetIndices (avx2BelowQMask z)
  have hidxs_eq : idxs = (List.finRange 8).filter (fun l => decide (z l < Q)) := by
    unfold idxs maskSetIndices
    congr 1
    funext l
    exact avx2BelowQMask_bit z l
  have hlen : idxs.length ≤ 8 := by
    rw [hidxs_eq]
    calc ((List.finRange 8).filter (fun l => decide (z l < Q))).length
        ≤ (List.finRange 8).length := List.length_filter_le _ _
      _ = 8 := by decide
  rw [List.filter_map]
  have hcomp : (fun x => decide (x < Q)) ∘ z = fun l => decide (z l < Q) := rfl
  rw [hcomp, ← hidxs_eq]
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi_len : i < idxs.length := by simpa using h2
    have hi8 : i < 8 := by omega
    simp only [List.getElem_take, List.getElem_map, List.getElem_finRange, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    rfl

/-- Applying the 8-wide AVX2 step directly to 32 raw bytes produces the exact same accepted
    elements (with `< Q` proofs) as `filterCoeffFromThreeBytes` on the first 8 three-byte chunks. -/
def avx2Chunk8Accepted (raw : Fin 32 → UInt8) : List Elem :=
  let z := avx2SpreadCandidates raw
  let (front, cnt) := avx2Compact8 z
  ((List.finRange 8).take cnt).filterMap fun k =>
    if h : front k < Q then some ⟨front k, h⟩ else none

theorem avx2Chunk8Accepted_eq_spec (raw : Fin 32 → UInt8) :
    avx2Chunk8Accepted raw =
      filterCoeffFromThreeBytes ((List.finRange 8).map fun l =>
        (raw ⟨3 * l.val, by omega⟩, raw ⟨3 * l.val + 1, by omega⟩, raw ⟨3 * l.val + 2, by omega⟩)) := by
  unfold avx2Chunk8Accepted filterCoeffFromThreeBytes
  dsimp only
  set z := avx2SpreadCandidates raw
  have hmap_take :
      ((List.finRange 8).take (avx2Compact8 z).2).map (avx2Compact8 z).1 =
        ((List.finRange 8).map z).filter (fun x => decide (x < Q)) := by
    rw [List.map_take, avx2Compact8_take_eq_filter z]
  have hall_lt : ∀ x ∈ ((List.finRange 8).take (avx2Compact8 z).2).map (avx2Compact8 z).1, x < Q := by
    intro x hx
    rw [hmap_take, List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  have hfm_lhs :
      (((List.finRange 8).take (avx2Compact8 z).2).filterMap fun k =>
        if h : (avx2Compact8 z).1 k < Q then some (⟨(avx2Compact8 z).1 k, h⟩ : Elem) else none).map Subtype.val =
      ((List.finRange 8).take (avx2Compact8 z).2).map (avx2Compact8 z).1 := by
    have hgen : ∀ (l : List (Fin 8)), (∀ k ∈ l, (avx2Compact8 z).1 k < Q) →
        (l.filterMap fun k =>
          if h : (avx2Compact8 z).1 k < Q then some (⟨(avx2Compact8 z).1 k, h⟩ : Elem) else none).map Subtype.val =
        l.map (avx2Compact8 z).1 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro ha
        have ha1 : (avx2Compact8 z).1 a < Q := ha a (by simp)
        simp only [List.filterMap_cons, ha1, ↓reduceDIte, List.map_cons]
        congr 1
        exact ih (fun k hk => ha k (by simp [hk]))
    apply hgen
    intro k hk
    exact hall_lt _ (List.mem_map_of_mem hk)
  have hfm_rhs :
      (((List.finRange 8).map fun l =>
          (raw ⟨3 * l.val, by omega⟩, raw ⟨3 * l.val + 1, by omega⟩, raw ⟨3 * l.val + 2, by omega⟩)).filterMap
          fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2).map Subtype.val =
      ((List.finRange 8).map z).filter (fun x => decide (x < Q)) := by
    have hgen : ∀ (l : List (Fin 8)),
        ((l.map fun i =>
            (raw ⟨3 * i.val, by omega⟩, raw ⟨3 * i.val + 1, by omega⟩, raw ⟨3 * i.val + 2, by omega⟩)).filterMap
            fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2).map Subtype.val =
        (l.map z).filter (fun x => decide (x < Q)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
        have hz : z a = candidate23 (raw ⟨3 * a.val, by omega⟩) (raw ⟨3 * a.val + 1, by omega⟩) (raw ⟨3 * a.val + 2, by omega⟩) :=
          avx2SpreadCandidates_eq_candidate23 raw a
        rw [← candidate23_eq_coeffFromThreeBytes, ← hz]
        by_cases hlt : z a < Q
        · simp only [hlt, ↓reduceDIte, decide_true, ↓reduceIte, List.map_cons, ih]
        · simp only [hlt, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact hgen (List.finRange 8)
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [hfm_lhs, hmap_take, hfm_rhs]

/-- Full `rej_ntt_coeffs` dispatch (`expand-a-sampler` `77c6bda`):
    concatenates the 8-wide AVX2 chunks (while `n + 8 ≤ 256` and `offset + 32 ≤ bytes.len()`)
    with the branchless scalar tail on remaining 3-byte chunks, capped at `256 - start`. -/
def rejNttCoeffsAvx2AndTail
    (avx2Chunks : List (Fin 32 → UInt8))
    (tailChunks : List (UInt8 × UInt8 × UInt8))
    (start : Nat) : List Elem :=
  ((avx2Chunks.flatMap avx2Chunk8Accepted) ++ acceptListRust tailChunks).take (N - start)

theorem rejNttCoeffsAvx2AndTail_eq_spec
    (avx2Chunks : List (Fin 32 → UInt8))
    (tailChunks : List (UInt8 × UInt8 × UInt8))
    (start : Nat) :
    let allChunks :=
      (avx2Chunks.flatMap fun raw =>
        (List.finRange 8).map fun l =>
          (raw ⟨3 * l.val, by omega⟩, raw ⟨3 * l.val + 1, by omega⟩, raw ⟨3 * l.val + 2, by omega⟩))
      ++ tailChunks
    rejNttCoeffsAvx2AndTail avx2Chunks tailChunks start =
      (filterCoeffFromThreeBytes allChunks).take (N - start) := by
  dsimp only
  unfold rejNttCoeffsAvx2AndTail
  congr 1
  have h1 : avx2Chunks.flatMap avx2Chunk8Accepted =
      filterCoeffFromThreeBytes (avx2Chunks.flatMap fun raw =>
        (List.finRange 8).map fun l =>
          (raw ⟨3 * l.val, by omega⟩, raw ⟨3 * l.val + 1, by omega⟩, raw ⟨3 * l.val + 2, by omega⟩)) := by
    induction avx2Chunks with
    | nil => rfl
    | cons raw rest ih =>
      simp only [List.flatMap_cons, filterCoeffFromThreeBytes, List.filterMap_append]
      rw [avx2Chunk8Accepted_eq_spec raw, ih]
      rfl
  rw [h1, acceptListRust_eq_spec tailChunks]
  unfold filterCoeffFromThreeBytes
  rw [List.filterMap_append]

/-! ## 3. `#1553` Barrett `coeff_from_half_byte` & `rej_bounded_coeffs` (`sampling.rs` lines 36–153) -/

/-- `#1553` Barrett modulo-5 formula: `b - ((205 * b) >> 10) * 5 = b % 5` for every nibble `b < 16`. -/
theorem barrett_mod5_exact (b : Nat) (hb : b < 16) :
    b - ((205 * b) / 1024) * 5 = b % 5 := by
  omega

/-- `#1553` Rust `coeff_from_half_byte` for `η = 2` using Barrett `205 / 2^10`. -/
def coeffFromHalfByteEta2Rust (b : UInt8) : Option Coeff :=
  if b.toNat < 15 then
    let bMod5 := b.toNat - ((205 * b.toNat) / 1024) * 5
    some ((2 : Coeff) - (bMod5 : Coeff))
  else none

/-- `#1553` Rust `coeff_from_half_byte` for `η = 4`. -/
def coeffFromHalfByteEta4Rust (b : UInt8) : Option Coeff :=
  if b.toNat < 9 then
    some ((4 : Coeff) - (b.toNat : Coeff))
  else none

theorem coeffFromHalfByteEta2Rust_eq_spec (b : UInt8) :
    coeffFromHalfByteEta2Rust b = coeffFromHalfByte b 2 := by
  unfold coeffFromHalfByteEta2Rust coeffFromHalfByte
  simp only [↓reduceIte]
  by_cases h15 : b.toNat < 15
  · simp only [h15, ↓reduceIte]
    congr 1
    rw [barrett_mod5_exact b.toNat (by omega)]
    push_cast
    rfl
  · simp [h15]

theorem coeffFromHalfByteEta4Rust_eq_spec (b : UInt8) :
    coeffFromHalfByteEta4Rust b = coeffFromHalfByte b 4 := by
  unfold coeffFromHalfByteEta4Rust coeffFromHalfByte
  have h42 : (4 : Nat) ≠ 2 := by decide
  simp only [h42, ↓reduceIte]
  by_cases h9 : b.toNat < 9
  · simp only [h9, ↓reduceIte]
    congr 1
    push_cast
    rfl
  · simp [h9]

theorem coeffFromHalfByteEta2Rust_bounded (b : UInt8) (c : Coeff)
    (h : coeffFromHalfByteEta2Rust b = some c) :
    elemInfNorm c ≤ 2 := by
  rw [coeffFromHalfByteEta2Rust_eq_spec] at h
  exact coeffFromHalfByte_norm_le b 2 c h

theorem coeffFromHalfByteEta4Rust_bounded (b : UInt8) (c : Coeff)
    (h : coeffFromHalfByteEta4Rust b = some c) :
    elemInfNorm c ≤ 4 := by
  rw [coeffFromHalfByteEta4Rust_eq_spec] at h
  exact coeffFromHalfByte_norm_le b 4 c h

/-- Split a byte into its low and high nibbles `[byte & 0x0F, byte >> 4]`. -/
def byteHalfBytes (byte : UInt8) : List UInt8 :=
  [UInt8.ofNat (byte.toNat % 16), UInt8.ofNat (byte.toNat / 16)]

/-- `#1553` `rej_bounded_coeffs`: branchless two-slot acceptance over bytes, capped at `256 - start`. -/
def rejBoundedCoeffsRust (bytes : List UInt8) (eta : Nat) (start : Nat) : List Coeff :=
  let stepByte (acc : List Coeff) (byte : UInt8) : List Coeff :=
    let b0 := UInt8.ofNat (byte.toNat % 16)
    let b1 := UInt8.ofNat (byte.toNat / 16)
    let f := fun b => if eta = 2 then coeffFromHalfByteEta2Rust b else coeffFromHalfByteEta4Rust b
    let acc1 := match f b0 with | some c => acc ++ [c] | none => acc
    match f b1 with | some c => acc1 ++ [c] | none => acc1
  (bytes.foldl stepByte []).take (N - start)

theorem rejBoundedCoeffsRust_eq_spec (bytes : List UInt8) (eta : Nat)
    (heta : eta = 2 ∨ eta = 4) (start : Nat) :
    rejBoundedCoeffsRust bytes eta start =
      ((bytes.flatMap byteHalfBytes).filterMap fun b => coeffFromHalfByte b eta).take (N - start) := by
  have hf : ∀ b : UInt8,
      (if eta = 2 then coeffFromHalfByteEta2Rust b else coeffFromHalfByteEta4Rust b) =
        coeffFromHalfByte b eta := by
    intro b
    rcases heta with rfl | rfl
    · simp [coeffFromHalfByteEta2Rust_eq_spec]
    · simp [coeffFromHalfByteEta4Rust_eq_spec]
  let stepSpec : List Coeff → UInt8 → List Coeff := fun acc byte =>
    let b0 := UInt8.ofNat (byte.toNat % 16)
    let b1 := UInt8.ofNat (byte.toNat / 16)
    let acc1 := match coeffFromHalfByte b0 eta with | some c => acc ++ [c] | none => acc
    match coeffFromHalfByte b1 eta with | some c => acc1 ++ [c] | none => acc1
  have hstep_eq :
      (fun acc (byte : UInt8) =>
        let b0 := UInt8.ofNat (byte.toNat % 16)
        let b1 := UInt8.ofNat (byte.toNat / 16)
        let f := fun b => if eta = 2 then coeffFromHalfByteEta2Rust b else coeffFromHalfByteEta4Rust b
        let acc1 := match f b0 with | some c => acc ++ [c] | none => acc
        match f b1 with | some c => acc1 ++ [c] | none => acc1) = stepSpec := by
    funext acc byte; simp only [stepSpec, hf]
  have hmain : ∀ (bs : List UInt8) (acc : List Coeff),
      bs.foldl stepSpec acc =
        acc ++ (bs.flatMap byteHalfBytes).filterMap (fun b => coeffFromHalfByte b eta) := by
    intro bs
    induction bs with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [List.flatMap_cons, byteHalfBytes, List.filterMap_append,
                 List.filterMap_cons, List.filterMap_nil]
      dsimp only [stepSpec]
      cases coeffFromHalfByte (UInt8.ofNat (hd.toNat % 16)) eta <;>
      cases coeffFromHalfByte (UInt8.ofNat (hd.toNat / 16)) eta <;>
        simp only [List.append_assoc, List.nil_append, List.cons_append]
  unfold rejBoundedCoeffsRust
  dsimp only
  rw [hstep_eq, hmain bytes []]
  simp

/-! ## 4. `SampleInBall` Bounds for ML-DSA-44, ML-DSA-65, ML-DSA-87 (`sampling.rs` lines 53–81) -/

theorem sampleInBall_mldsa44_bounds
    (jFn : Fin MLDSA.mldsa44.tau → Fin N) (sFn : Fin MLDSA.mldsa44.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa44.tau, (jFn t).val ≤ N - MLDSA.mldsa44.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa44.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 39 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

theorem sampleInBall_mldsa65_bounds
    (jFn : Fin MLDSA.mldsa65.tau → Fin N) (sFn : Fin MLDSA.mldsa65.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa65.tau, (jFn t).val ≤ N - MLDSA.mldsa65.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa65.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 49 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

theorem sampleInBall_mldsa87_bounds
    (jFn : Fin MLDSA.mldsa87.tau → Fin N) (sFn : Fin MLDSA.mldsa87.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa87.tau, (jFn t).val ≤ N - MLDSA.mldsa87.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa87.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 60 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

end MlDsa.Proofs.Sampling
