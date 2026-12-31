import MlDsaGateA.Params

/-!
# Gate A — Strict Canonical Byte Decoding (decode_strict)

Exact byte-level models of ML-DSA-44/65/87 decoding from:
- ml-dsa/src/hint.rs (Hint::bit_pack, Hint::bit_unpack)
- ml-dsa/src/encode.rs (unpack_z_coeffs_inline, decode_t1_poly_inline, BitPack)
- ml-dsa/src/lib.rs (Signature::encode, Signature::decode)
- ml-dsa/src/verifying.rs & ml-dsa/src/param.rs (VerifyingKey::encode, VerifyingKey::decode)

Proves canonical strictness / bijectivity for hints, z vectors, full signatures,
and public keys across all three FIPS 204 parameter sets (ML-DSA-44, ML-DSA-65, ML-DSA-87).
-/

namespace MlDsaGateA.DecodeStrict

/-! ## Section 1: Little-Endian Byte-Nat Bijection & 4-Coefficient Bit-Packing -/

/-- Little-endian natural number decoded from a byte list. -/
def bytesToNatLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToNatLE bs

/-- Little-endian encoding of a natural number into m bytes. -/
def natToBytesLE : Nat → Nat → List UInt8
  | 0, _ => []
  | m + 1, n => UInt8.ofNat (n % 256) :: natToBytesLE m (n / 256)

theorem natToBytesLE_length (m n : Nat) : (natToBytesLE m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [natToBytesLE, ih]

theorem bytesToNatLE_lt (bs : List UInt8) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [bytesToNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    omega

theorem uint8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  have hlt : n % 256 < 256 := Nat.mod_lt n (by decide)
  change (n % 256) % 256 = n % 256
  exact Nat.mod_eq_of_lt hlt

theorem uint8_ofNat_toNat_eq (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      simp [UInt8.ofNat, UInt8.toNat, BitVec.ofNat, Fin.ofNat, Nat.mod_eq_of_lt f.isLt]

theorem bytesToNatLE_natToBytesLE (m n : Nat) (hn : n < 256 ^ m) :
    bytesToNatLE (natToBytesLE m n) = n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    simp [natToBytesLE, bytesToNatLE]
    omega
  | succ m ih =>
    simp only [natToBytesLE, bytesToNatLE, uint8_ofNat_toNat_mod]
    have hdiv : n / 256 < 256 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hn
      exact Nat.div_lt_of_lt_mul hn
    rw [ih (n / 256) hdiv]
    omega

theorem natToBytesLE_bytesToNatLE (bs : List UInt8) :
    natToBytesLE bs.length (bytesToNatLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toBitVec.isLt
    simp only [List.length_cons, bytesToNatLE, natToBytesLE]
    have hmod : (b.toNat + 256 * bytesToNatLE bs) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toNat + 256 * bytesToNatLE bs) / 256 = bytesToNatLE bs := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, uint8_ofNat_toNat_eq, ih]

theorem bytesToNatLE_append (a b : List UInt8) :
    bytesToNatLE (a ++ b) = bytesToNatLE a + 256 ^ a.length * bytesToNatLE b := by
  induction a with
  | nil => simp [bytesToNatLE]
  | cons x xs ih =>
    simp only [List.cons_append, bytesToNatLE, List.length_cons, ih, Nat.pow_succ, Nat.mul_add]
    have hmul : 256 * (256 ^ xs.length * bytesToNatLE b) = 256 ^ xs.length * 256 * bytesToNatLE b := by
      rw [← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ xs.length)]
    rw [hmul, Nat.add_assoc]

/-- Pack 4 coefficients of bits width each in little-endian Horner form. -/
def pack4 (bits c0 c1 c2 c3 : Nat) : Nat :=
  c0 + 2 ^ bits * (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3))

/-- Unpack 4 coefficients of bits width each from a little-endian word. -/
def unpack4 (bits w : Nat) : Nat × Nat × Nat × Nat :=
  let B := 2 ^ bits
  (w % B, (w / B) % B, (w / (B * B)) % B, (w / (B * B * B)) % B)

theorem pack4_lt (bits c0 c1 c2 c3 : Nat)
    (h0 : c0 < 2 ^ bits) (h1 : c1 < 2 ^ bits) (h2 : c2 < 2 ^ bits) (h3 : c3 < 2 ^ bits) :
    pack4 bits c0 c1 c2 c3 < (2 ^ bits) ^ 4 := by
  unfold pack4
  let B := 2 ^ bits
  have hstep : ∀ (a b m : Nat), a < B → b < m → a + B * b < B * m := by
    intro a b m ha hb
    have h1 : a + B * b ≤ (B - 1) + B * (m - 1) :=
      Nat.add_le_add (Nat.le_sub_one_of_lt ha) (Nat.mul_le_mul_left B (Nat.le_sub_one_of_lt hb))
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
    have h2 : B * m = B + B * (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    omega
  have h23 : c2 + B * c3 < B * B := hstep c2 c3 B h2 h3
  have h123 : c1 + B * (c2 + B * c3) < B * (B * B) := hstep c1 _ (B * B) h1 h23
  have h0123 : c0 + B * (c1 + B * (c2 + B * c3)) < B * (B * (B * B)) := hstep c0 _ (B * (B * B)) h0 h123
  have hpow : B ^ 4 = B * (B * (B * B)) := by
    simp [Nat.pow_succ, Nat.mul_comm]
  change c0 + B * (c1 + B * (c2 + B * c3)) < B ^ 4
  rw [hpow]
  exact h0123

theorem unpack4_pack4 (bits c0 c1 c2 c3 : Nat)
    (h0 : c0 < 2 ^ bits) (h1 : c1 < 2 ^ bits) (h2 : c2 < 2 ^ bits) (h3 : c3 < 2 ^ bits) :
    unpack4 bits (pack4 bits c0 c1 c2 c3) = (c0, c1, c2, c3) := by
  unfold unpack4 pack4
  dsimp only
  have hB : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hw0 : (c0 + 2 ^ bits * (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3))) % 2 ^ bits = c0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hd1 : (c0 + 2 ^ bits * (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3))) / 2 ^ bits =
      c1 + 2 ^ bits * (c2 + 2 ^ bits * c3) := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, Nat.zero_add]
  have hw1 : (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3)) % 2 ^ bits = c1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hd2 : (c0 + 2 ^ bits * (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3))) / (2 ^ bits * 2 ^ bits) =
      c2 + 2 ^ bits * c3 := by
    rw [← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h1, Nat.zero_add]
  have hw2 : (c2 + 2 ^ bits * c3) % 2 ^ bits = c2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hd3 : (c0 + 2 ^ bits * (c1 + 2 ^ bits * (c2 + 2 ^ bits * c3))) /
      (2 ^ bits * 2 ^ bits * 2 ^ bits) = c3 := by
    rw [← Nat.div_div_eq_div_mul, hd2, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h2, Nat.zero_add]
  have hw3 : c3 % 2 ^ bits = c3 := Nat.mod_eq_of_lt h3
  rw [hw0, hd1, hw1, hd2, hw2, hd3, hw3]

theorem pack4_unpack4 (bits w : Nat) (hw : w < (2 ^ bits) ^ 4) :
    let t := unpack4 bits w
    pack4 bits t.1 t.2.1 t.2.2.1 t.2.2.2 = w := by
  dsimp only [unpack4, pack4]
  have hpow : (2 ^ bits) ^ 4 = 2 ^ bits * 2 ^ bits * 2 ^ bits * 2 ^ bits := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  have hlt3 : w / (2 ^ bits * 2 ^ bits * 2 ^ bits) < 2 ^ bits := by
    rw [hpow] at hw
    exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hw)
  rw [Nat.mod_eq_of_lt hlt3]
  have h3 : (w / (2 ^ bits * 2 ^ bits)) % 2 ^ bits +
      2 ^ bits * (w / (2 ^ bits * 2 ^ bits * 2 ^ bits)) = w / (2 ^ bits * 2 ^ bits) := by
    have hd : w / (2 ^ bits * 2 ^ bits * 2 ^ bits) = (w / (2 ^ bits * 2 ^ bits)) / 2 ^ bits :=
      (Nat.div_div_eq_div_mul w (2 ^ bits * 2 ^ bits) (2 ^ bits)).symm
    rw [hd, Nat.mod_add_div]
  rw [h3]
  have h2 : (w / 2 ^ bits) % 2 ^ bits + 2 ^ bits * (w / (2 ^ bits * 2 ^ bits)) = w / 2 ^ bits := by
    rw [← Nat.div_div_eq_div_mul, Nat.mod_add_div]
  rw [h2]
  exact Nat.mod_add_div w (2 ^ bits)

/-- Exact arithmetic model of Rust unpack_z_coeffs_inline (ml-dsa/src/encode.rs:22-35)
    splitting a 9-byte (18-bit) or 10-byte (20-bit) chunk at byte 8 into (lo, hi). -/
def unpack4RustSplit8 (bits : Nat) (chunk : List UInt8) : Nat × Nat × Nat × Nat :=
  let lo := bytesToNatLE (chunk.take 8)
  let hi := bytesToNatLE (chunk.drop 8)
  let B := 2 ^ bits
  (lo % B,
   (lo / B) % B,
   (lo / (B * B)) % B,
   ((lo / (B * B * B)) + hi * 2 ^ (64 - 3 * bits)) % B)

theorem unpack4RustSplit8_eq_unpack4 (bits : Nat) (chunk : List UInt8)
    (hbits : bits = 18 ∨ bits = 20) (hlen : chunk.length = bits / 2) :
    unpack4RustSplit8 bits chunk = unpack4 bits (bytesToNatLE chunk) := by
  have h8le : 8 ≤ chunk.length := by rcases hbits with rfl | rfl <;> omega
  have htake : (chunk.take 8).length = 8 := by simp [h8le]
  have hW : bytesToNatLE chunk =
      bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8) := by
    have hsplit : chunk.take 8 ++ chunk.drop 8 = chunk := List.take_append_drop 8 chunk
    have h1 := bytesToNatLE_append (chunk.take 8) (chunk.drop 8)
    rw [hsplit, htake] at h1
    exact h1
  unfold unpack4RustSplit8 unpack4
  dsimp only
  rw [hW]
  rcases hbits with rfl | rfl
  · have c0 : (bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) % 2 ^ 18 =
              bytesToNatLE (chunk.take 8) % 2 ^ 18 := by omega
    have c1 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / 2 ^ 18) % 2 ^ 18 =
              (bytesToNatLE (chunk.take 8) / 2 ^ 18) % 2 ^ 18 := by omega
    have c2 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / (2 ^ 18 * 2 ^ 18)) % 2 ^ 18 =
              (bytesToNatLE (chunk.take 8) / (2 ^ 18 * 2 ^ 18)) % 2 ^ 18 := by omega
    have c3 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / (2 ^ 18 * 2 ^ 18 * 2 ^ 18)) % 2 ^ 18 =
              ((bytesToNatLE (chunk.take 8) / (2 ^ 18 * 2 ^ 18 * 2 ^ 18)) + bytesToNatLE (chunk.drop 8) * 2 ^ (64 - 3 * 18)) % 2 ^ 18 := by omega
    rw [c0, c1, c2, c3]
  · have c0 : (bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) % 2 ^ 20 =
              bytesToNatLE (chunk.take 8) % 2 ^ 20 := by omega
    have c1 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / 2 ^ 20) % 2 ^ 20 =
              (bytesToNatLE (chunk.take 8) / 2 ^ 20) % 2 ^ 20 := by omega
    have c2 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / (2 ^ 20 * 2 ^ 20)) % 2 ^ 20 =
              (bytesToNatLE (chunk.take 8) / (2 ^ 20 * 2 ^ 20)) % 2 ^ 20 := by omega
    have c3 : ((bytesToNatLE (chunk.take 8) + 2 ^ 64 * bytesToNatLE (chunk.drop 8)) / (2 ^ 20 * 2 ^ 20 * 2 ^ 20)) % 2 ^ 20 =
              ((bytesToNatLE (chunk.take 8) / (2 ^ 20 * 2 ^ 20 * 2 ^ 20)) + bytesToNatLE (chunk.drop 8) * 2 ^ (64 - 3 * 20)) % 2 ^ 20 := by omega
    rw [c0, c1, c2, c3]

/-! ## Section 2: Fixed-Size Chunk Splitting & Concatenation -/

/-- Split a list into count consecutive chunks of length sz. -/
def splitChunks {α : Type} : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | count + 1, sz, bs => bs.take sz :: splitChunks count sz (bs.drop sz)

theorem splitChunks_length {α : Type} (count sz : Nat) (bs : List α) :
    (splitChunks count sz bs).length = count := by
  induction count generalizing bs with
  | zero => rfl
  | succ count ih => simp [splitChunks, ih]

theorem splitChunks_mem_length {α : Type} (count sz : Nat) (bs : List α)
    (hlen : bs.length = count * sz) :
    ∀ c ∈ splitChunks count sz bs, c.length = sz := by
  induction count generalizing bs with
  | zero => simp [splitChunks]
  | succ count ih =>
    intro c hc
    simp only [splitChunks, List.mem_cons] at hc
    have hsz : sz ≤ bs.length := by
      rw [hlen, Nat.succ_mul]
      omega
    rcases hc with rfl | hc
    · simp [hsz]
    · apply ih (bs.drop sz)
      · simp [hlen, Nat.succ_mul]
      · exact hc

theorem flatten_splitChunks {α : Type} (count sz : Nat) (bs : List α)
    (hlen : bs.length = count * sz) :
    (splitChunks count sz bs).flatten = bs := by
  induction count generalizing bs with
  | zero =>
    simp only [Nat.zero_mul] at hlen
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ count ih =>
    simp only [splitChunks, List.flatten_cons]
    have hdrop : (bs.drop sz).length = count * sz := by
      simp [hlen, Nat.succ_mul]
    rw [ih (bs.drop sz) hdrop, List.take_append_drop]

theorem splitChunks_flatten {α : Type} (count sz : Nat) (chunks : List (List α))
    (hclen : chunks.length = count) (hmem : ∀ c ∈ chunks, c.length = sz) :
    splitChunks count sz chunks.flatten = chunks := by
  induction count generalizing chunks with
  | zero =>
    cases chunks with
    | nil => rfl
    | cons _ _ => simp at hclen
  | succ count ih =>
    cases chunks with
    | nil => simp at hclen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hclen
      have hc : c.length = sz := hmem c (List.mem_cons_self ..)
      have hcs : ∀ x ∈ cs, x.length = sz := fun x hx => hmem x (List.mem_cons_of_mem c hx)
      simp only [List.flatten_cons, splitChunks]
      rw [List.take_left' hc, List.drop_left' hc, ih cs hclen hcs]

theorem flatten_length_uniform {α : Type} (chunks : List (List α)) (sz : Nat)
    (hmem : ∀ c ∈ chunks, c.length = sz) :
    chunks.flatten.length = chunks.length * sz := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    have hc : c.length = sz := hmem c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x.length = sz := fun x hx => hmem x (List.mem_cons_of_mem c hx)
    simp only [List.flatten_cons, List.length_append, List.length_cons, hc, ih hcs, Nat.succ_mul]
    omega

theorem flatMap_eq_flatten_map {α β : Type} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

/-! ## Section 3: Hint Decoding Strictness (decode_hint_strict) -/

/-- Decoded Hint: k polynomials, each mapping coefficient index j : Fin 256 to Bool. -/
abbrev Hint (k : Nat) := Fin k → Fin 256 → Bool

/-- Check adjacent pairs in a list (models Rust .windows(2).all(p)). -/
def windowsAll {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => p a b && windowsAll p (b :: rest)

theorem windowsAll_iff_pairwise_le (xs : List Nat) :
    windowsAll (fun a b => decide (a ≤ b)) xs = true ↔ List.Pairwise (· ≤ ·) xs := by
  induction xs with
  | nil => simp [windowsAll]
  | cons a rest ih =>
    cases rest with
    | nil => simp [windowsAll]
    | cons b tail =>
      simp only [windowsAll, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons]
      constructor
      · rintro ⟨hab, hb_tail, htail⟩
        refine ⟨?_, hb_tail, htail⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hab
        · exact Nat.le_trans hab (hb_tail y hy)
      · rintro ⟨ha, hb_tail, htail⟩
        exact ⟨ha b (List.mem_cons_self ..), hb_tail, htail⟩

theorem windowsAll_iff_pairwise_lt (xs : List Nat) :
    windowsAll (fun a b => decide (a < b)) xs = true ↔ List.Pairwise (· < ·) xs := by
  induction xs with
  | nil => simp [windowsAll]
  | cons a rest ih =>
    cases rest with
    | nil => simp [windowsAll]
    | cons b tail =>
      simp only [windowsAll, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons]
      constructor
      · rintro ⟨hab, hb_tail, htail⟩
        refine ⟨?_, hb_tail, htail⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hab
        · exact Nat.lt_trans hab (hb_tail y hy)
      · rintro ⟨ha, hb_tail, htail⟩
        exact ⟨ha b (List.mem_cons_self ..), hb_tail, htail⟩

/-- Two strictly increasing lists with identical membership are identical. -/
theorem pairwise_lt_eq_of_mem_iff {l1 l2 : List Nat}
    (h1 : List.Pairwise (· < ·) l1) (h2 : List.Pairwise (· < ·) l2)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l2 with
    | nil =>
      have : a ∈ ([] : List Nat) := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with h | h
        · exact h
        · rcases hb_in with h' | h'
          · exact h'.symm
          · have hlt1 : b < a := h2.1 a h
            have hlt2 : a < b := h1.1 b h'
            omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hax : a < x := h1.1 x hx
        have hx_in : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx_in
        rcases hx_in with rfl | hx'
        · omega
        · exact hx'
      · intro hx
        have hax : a < x := h2.1 x hx
        have hx_in : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx_in
        rcases hx_in with rfl | hx'
        · omega
        · exact hx'

/-- Sorted list of true indices for one hint polynomial (matching for j in 0..256 in hint.rs:340). -/
def hintPolyTrueIndices (row : Fin 256 → Bool) : List Nat :=
  (List.range 256).filter (fun j => if h : j < 256 then row ⟨j, h⟩ else false)

/-- Total Hamming weight of a Hint (Hint::hamming_weight). -/
def hintWeight {k : Nat} (h : Hint k) : Nat :=
  ((List.finRange k).map (fun i => (hintPolyTrueIndices (h i)).length)).sum

/-- Cumulative cut list for Hint::bit_pack (hint.rs:338-348). -/
def hintCuts {k : Nat} (h : Hint k) : List Nat :=
  (List.range k).map (fun i =>
    ((List.range (i + 1)).map (fun r =>
      if hr : r < k then (hintPolyTrueIndices (h ⟨r, hr⟩)).length else 0)).sum)

/-- Exact model of Hint::bit_pack (ml-dsa/src/hint.rs:334-351). -/
def encodeHint (omega k : Nat) (h : Hint k) : List UInt8 :=
  let flat := (List.finRange k).flatMap (fun i => hintPolyTrueIndices (h i))
  let padded := flat ++ List.replicate (omega - flat.length) 0
  (padded.take omega).map UInt8.ofNat ++ (hintCuts h).map UInt8.ofNat

/-- Index segment for polynomial i given indices and cuts. -/
def hintSegment (indices cuts : List Nat) (i : Nat) : List Nat :=
  let start := if i = 0 then 0 else cuts.getD (i - 1) 0
  let stop := cuts.getD i 0
  (indices.drop start).take (stop - start)

/-- Exact model of Hint::bit_unpack (ml-dsa/src/hint.rs:353-386). -/
def decodeHint (omega k : Nat) (bytes : List UInt8) : Option (Hint k) :=
  if k == 0 then none
  else if bytes.length != omega + k then none
  else
    let indices := (bytes.take omega).map UInt8.toNat
    let cuts := (bytes.drop omega).map UInt8.toNat
    let maxCut := cuts.foldl Nat.max 0
    if !windowsAll (fun a b => decide (a ≤ b)) cuts
       || decide (omega < maxCut)
       || (indices.drop maxCut).any (fun x => decide (0 < x)) then
      none
    else
      let allStrict := (List.range k).all (fun i =>
        windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i))
      if !allStrict then
        none
      else
        some (fun i j => (hintSegment indices cuts i.val).contains j.val)

/-- Canonical acceptance specification for Hint byte encodings. -/
def HintCanonical (omega k : Nat) (bytes : List UInt8) : Prop :=
  0 < k ∧
  bytes.length = omega + k ∧
  let indices := (bytes.take omega).map UInt8.toNat
  let cuts := (bytes.drop omega).map UInt8.toNat
  List.Pairwise (· ≤ ·) cuts ∧
  cuts.getD (k - 1) 0 ≤ omega ∧
  (∀ t, cuts.getD (k - 1) 0 ≤ t → t < omega → indices.getD t 0 = 0) ∧
  (∀ i, i < k → List.Pairwise (· < ·) (hintSegment indices cuts i))

theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : a.max b = b := by
  unfold Nat.max
  simp [h]

theorem foldl_max_eq_last_of_pairwise_le (xs : List Nat) (h : List.Pairwise (· ≤ ·) xs)
    (hne : xs ≠ []) (init : Nat) (hinit : ∀ x ∈ xs, init ≤ x) :
    xs.foldl Nat.max init = xs.getD (xs.length - 1) 0 := by
  induction xs generalizing init with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
        Nat.sub_self, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have ha : init ≤ a := hinit a (List.mem_cons_self ..)
      exact nat_max_eq_right ha
    | cons b bs =>
      rw [List.pairwise_cons] at h
      have ha : init ≤ a := hinit a (List.mem_cons_self ..)
      rw [List.foldl_cons, nat_max_eq_right ha]
      have h' := ih h.2 (by simp) a (fun x hx => h.1 x hx)
      rw [h']
      simp only [List.length_cons, Nat.add_sub_cancel, List.getD]
      cases hlen : bs.length with
      | zero =>
        cases bs with
        | nil => simp
        | cons _ _ => simp at hlen
      | succ m =>
        simp [hlen]

theorem any_pos_drop_eq_false_iff (xs : List Nat) (m : Nat) :
    (xs.drop m).any (fun x => decide (0 < x)) = false ↔
    (∀ t, m ≤ t → t < xs.length → xs.getD t 0 = 0) := by
  constructor
  · intro h t hmt ht
    have hmem : xs[t]'ht ∈ xs.drop m := by
      have hlt : t - m < (xs.drop m).length := by simp; omega
      have heq : (xs.drop m)[t - m]'hlt = xs[t]'ht := by
        simp [List.getElem_drop, Nat.add_sub_cancel' hmt]
      rw [← heq]
      exact List.getElem_mem hlt
    have hfalse : decide (0 < xs[t]'ht) = false := by
      cases hc : decide (0 < xs[t]'ht) with
      | false => rfl
      | true =>
        have hany : (xs.drop m).any (fun x => decide (0 < x)) = true :=
          List.any_eq_true.mpr ⟨xs[t]'ht, hmem, hc⟩
        rw [h] at hany
        cases hany
    simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at hfalse
    simp [List.getD, ht, hfalse]
  · intro hall
    rw [List.any_eq_false]
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hlt : m + j < xs.length := by
      simp only [List.length_drop] at hj
      omega
    have h0 := hall (m + j) (Nat.le_add_right m j) hlt
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h0
    simp [List.getElem_drop, h0]

/-- decodeHint accepts a byte array iff HintCanonical holds (count <= omega,
    monotone cuts, strictly increasing indices per poly, and zero trailing padding). -/
theorem decode_hint_accepts_iff (omega k : Nat) (bytes : List UInt8) :
    (decodeHint omega k bytes).isSome ↔ HintCanonical omega k bytes := by
  unfold decodeHint HintCanonical
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    simp only [beq_iff_eq, hk, ↓reduceIte]
    by_cases hlen : bytes.length = omega + k
    · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte]
      let indices := (bytes.take omega).map UInt8.toNat
      let cuts := (bytes.drop omega).map UInt8.toNat
      have hilen : indices.length = omega := by simp [indices, hlen]
      have hclen : cuts.length = k := by simp [cuts, hlen]
      have hcne : cuts ≠ [] := by
        intro hemp
        rw [hemp] at hclen
        simp at hclen
        omega
      change (if !windowsAll (fun a b => decide (a ≤ b)) cuts ||
                 decide (omega < cuts.foldl Nat.max 0) ||
                 (indices.drop (cuts.foldl Nat.max 0)).any (fun x => decide (0 < x)) then
                none
              else if !((List.range k).all fun i =>
                  windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i)) then
                none
              else some fun (i : Fin k) (j : Fin 256) => (hintSegment indices cuts i.val).contains j.val).isSome = true ↔
             0 < k ∧ True ∧ List.Pairwise (· ≤ ·) cuts ∧ cuts.getD (k - 1) 0 ≤ omega ∧
             (∀ t, cuts.getD (k - 1) 0 ≤ t → t < omega → indices.getD t 0 = 0) ∧
             (∀ i, i < k → List.Pairwise (· < ·) (hintSegment indices cuts i))
      by_cases hmono : windowsAll (fun a b => decide (a ≤ b)) cuts = true
      · have hpw : List.Pairwise (· ≤ ·) cuts := (windowsAll_iff_pairwise_le cuts).mp hmono
        have hmax : cuts.foldl Nat.max 0 = cuts.getD (k - 1) 0 := by
          rw [← hclen]
          exact foldl_max_eq_last_of_pairwise_le cuts hpw hcne 0 (fun _ _ => Nat.zero_le _)
        simp only [hmono, Bool.not_true, Bool.false_or, hmax]
        by_cases hle : cuts.getD (k - 1) 0 ≤ omega
        · have hnotlt : decide (omega < cuts.getD (k - 1) 0) = false :=
            decide_eq_false (Nat.not_lt.mpr hle)
          simp only [hnotlt, Bool.false_or]
          by_cases hpad : (indices.drop (cuts.getD (k - 1) 0)).any (fun x => decide (0 < x)) = false
          · simp only [hpad, Bool.false_eq_true, ↓reduceIte]
            have hpadProp : ∀ t, cuts.getD (k - 1) 0 ≤ t → t < omega → indices.getD t 0 = 0 := by
              rw [← hilen]
              exact (any_pos_drop_eq_false_iff indices (cuts.getD (k - 1) 0)).mp hpad
            by_cases hstrict : (List.range k).all (fun i =>
                windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i)) = true
            · simp only [hstrict, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_iff]
              refine ⟨hkpos, trivial, hpw, hle, hpadProp, ?_⟩
              intro i hi
              have hi' : windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i) = true :=
                List.all_eq_true.mp hstrict i (List.mem_range.mpr hi)
              exact (windowsAll_iff_pairwise_lt _).mp hi'
            · have hsf : (List.range k).all (fun i =>
                  windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i)) = false := by
                cases hc : (List.range k).all (fun i =>
                  windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i)) with
                | false => rfl
                | true => exact absurd hc hstrict
              simp only [hsf, Bool.not_false, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
              rintro ⟨_, _, _, _, _, hall⟩
              have ht : (List.range k).all (fun i =>
                  windowsAll (fun a b => decide (a < b)) (hintSegment indices cuts i)) = true := by
                rw [List.all_eq_true]
                intro i hi
                exact (windowsAll_iff_pairwise_lt _).mpr (hall i (List.mem_range.mp hi))
              rw [hsf] at ht
              cases ht
          · have hpt : (indices.drop (cuts.getD (k - 1) 0)).any (fun x => decide (0 < x)) = true := by
              cases hc : (indices.drop (cuts.getD (k - 1) 0)).any (fun x => decide (0 < x)) with
              | true => rfl
              | false => exact absurd hc hpad
            simp only [hpt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
            rintro ⟨_, _, _, _, hpadProp, _⟩
            have hpf := (any_pos_drop_eq_false_iff indices (cuts.getD (k - 1) 0)).mpr (by
              rw [hilen]; exact hpadProp)
            rw [hpt] at hpf
            cases hpf
        · have hlt : decide (omega < cuts.getD (k - 1) 0) = true :=
            decide_eq_true (Nat.lt_of_not_le hle)
          simp only [hlt, Bool.true_or, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, hle', _, _⟩
          exact hle hle'
      · have hmf : windowsAll (fun a b => decide (a ≤ b)) cuts = false := by
          cases hc : windowsAll (fun a b => decide (a ≤ b)) cuts with
          | false => rfl
          | true => exact absurd hc hmono
        simp only [hmf, Bool.not_false, Bool.true_or, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨_, _, hpw, _, _, _⟩
        have ht := (windowsAll_iff_pairwise_le cuts).mpr hpw
        rw [hmf] at ht
        cases ht
    · simp only [bne_iff_ne, ne_eq, hlen, not_false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨_, hlen', _⟩
      exact hlen'

theorem pairwise_le_getD_mono {xs : List Nat} (hpw : List.Pairwise (· ≤ ·) xs)
    {i j : Nat} (hij : i ≤ j) (hj : j < xs.length) :
    xs.getD i 0 ≤ xs.getD j 0 := by
  have hi : i < xs.length := Nat.lt_of_le_of_lt hij hj
  simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt

theorem list_take_slice_append {α : Type} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : xs.drop b = (xs.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1]
  have h2 : (xs.drop a).take (b - a) ++ ((xs.drop a).drop (b - a)).take (c - b) =
            (xs.drop a).take ((b - a) + (c - b)) := by
    rw [List.take_add]
  rw [h2]
  congr 1
  omega

theorem flatMap_hintSegment_eq_take (indices cuts : List Nat)
    (hpw : List.Pairwise (· ≤ ·) cuts) (m : Nat) (hm : m ≤ cuts.length) :
    ((List.range m).flatMap (fun i => hintSegment indices cuts i)) =
    indices.take (if m = 0 then 0 else cuts.getD (m - 1) 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_succ_le hm)]
    cases m with
    | zero =>
      simp [hintSegment]
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      unfold hintSegment
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hle : cuts.getD m' 0 ≤ cuts.getD (m' + 1) 0 :=
        pairwise_le_getD_mono hpw (Nat.le_succ m') hm
      have hzero : indices.take (cuts.getD m' 0) = (indices.drop 0).take (cuts.getD m' 0 - 0) := by
        simp
      rw [hzero, list_take_slice_append indices (Nat.zero_le _) hle]
      simp

theorem list_eq_of_map_toNat_eq {b1 b2 : List UInt8}
    (h : b1.map UInt8.toNat = b2.map UInt8.toNat) : b1 = b2 := by
  induction b1 generalizing b2 with
  | nil =>
    cases b2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hxy : x = y := by
        rw [← uint8_ofNat_toNat_eq x, ← uint8_ofNat_toNat_eq y, h.1]
      rw [hxy, ih h.2]

theorem list_eq_replicate_zero_of_all_zero (xs : List Nat)
    (hz : ∀ t, t < xs.length → xs.getD t 0 = 0) :
    xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := by
      have := hz 0 (by simp)
      simpa [List.getD] using this
    subst ha
    simp only [List.length_cons, List.replicate_succ]
    congr 1
    apply ih
    intro t ht
    have := hz (t + 1) (by simp; omega)
    simpa [List.getD] using this

/-- Canonical injectivity of Hint decoding (decode_hint_strict):
    Any two byte strings decoding to the same accepted Hint are byte-for-byte equal. -/
theorem decode_hint_strict (omega k : Nat) (b1 b2 : List UInt8) (h : Hint k)
    (h1 : decodeHint omega k b1 = some h)
    (h2 : decodeHint omega k b2 = some h) :
    b1 = b2 := by
  have hc1 : HintCanonical omega k b1 := (decode_hint_accepts_iff omega k b1).mp (by simp [h1])
  have hc2 : HintCanonical omega k b2 := (decode_hint_accepts_iff omega k b2).mp (by simp [h2])
  rcases hc1 with ⟨hkpos, hlen1, hpw1, hle1, hpad1, hseg1⟩
  rcases hc2 with ⟨_, hlen2, hpw2, hle2, hpad2, hseg2⟩
  let idx1 := (b1.take omega).map UInt8.toNat
  let cuts1 := (b1.drop omega).map UInt8.toNat
  let idx2 := (b2.take omega).map UInt8.toNat
  let cuts2 := (b2.drop omega).map UInt8.toNat
  have hilen1 : idx1.length = omega := by simp [idx1, hlen1]
  have hilen2 : idx2.length = omega := by simp [idx2, hlen2]
  have hclen1 : cuts1.length = k := by simp [cuts1, hlen1]
  have hclen2 : cuts2.length = k := by simp [cuts2, hlen2]
  have hval1 : ∀ (i : Fin k) (j : Fin 256), (hintSegment idx1 cuts1 i.val).contains j.val = h i j := by
    intro i j
    unfold decodeHint at h1
    have hk0 : (k == 0) = false := by simp [Nat.ne_of_gt hkpos]
    have hl0 : (b1.length != omega + k) = false := by simp [hlen1]
    simp only [hk0, Bool.false_eq_true, ↓reduceIte, hl0] at h1
    split at h1
    · cases h1
    · split at h1
      · cases h1
      · cases h1
        rfl
  have hval2 : ∀ (i : Fin k) (j : Fin 256), (hintSegment idx2 cuts2 i.val).contains j.val = h i j := by
    intro i j
    unfold decodeHint at h2
    have hk0 : (k == 0) = false := by simp [Nat.ne_of_gt hkpos]
    have hl0 : (b2.length != omega + k) = false := by simp [hlen2]
    simp only [hk0, Bool.false_eq_true, ↓reduceIte, hl0] at h2
    split at h2
    · cases h2
    · split at h2
      · cases h2
      · cases h2
        rfl
  have hlt1 : ∀ x ∈ idx1, x < 256 := by
    intro x hx
    simp only [idx1, List.mem_map] at hx
    rcases hx with ⟨u, _, rfl⟩
    exact u.toBitVec.isLt
  have hlt2 : ∀ x ∈ idx2, x < 256 := by
    intro x hx
    simp only [idx2, List.mem_map] at hx
    rcases hx with ⟨u, _, rfl⟩
    exact u.toBitVec.isLt
  have hsegEq : ∀ i, i < k → hintSegment idx1 cuts1 i = hintSegment idx2 cuts2 i := by
    intro i hi
    apply pairwise_lt_eq_of_mem_iff (hseg1 i hi) (hseg2 i hi)
    intro x
    have hxlt1 : x ∈ hintSegment idx1 cuts1 i → x < 256 := fun hx =>
      hlt1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hxlt2 : x ∈ hintSegment idx2 cuts2 i → x < 256 := fun hx =>
      hlt2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    constructor
    · intro hx
      have hlt := hxlt1 hx
      have hc : (hintSegment idx1 cuts1 i).contains x = true := List.contains_iff_mem.mpr hx
      have hc' : (hintSegment idx2 cuts2 i).contains x = true := by
        rw [hval2 ⟨i, hi⟩ ⟨x, hlt⟩, ← hval1 ⟨i, hi⟩ ⟨x, hlt⟩]
        exact hc
      exact List.contains_iff_mem.mp hc'
    · intro hx
      have hlt := hxlt2 hx
      have hc : (hintSegment idx2 cuts2 i).contains x = true := List.contains_iff_mem.mpr hx
      have hc' : (hintSegment idx1 cuts1 i).contains x = true := by
        rw [hval1 ⟨i, hi⟩ ⟨x, hlt⟩, ← hval2 ⟨i, hi⟩ ⟨x, hlt⟩]
        exact hc
      exact List.contains_iff_mem.mp hc'
  have hsegLen1 : ∀ i, i < k →
      (hintSegment idx1 cuts1 i).length =
      cuts1.getD i 0 - (if i = 0 then 0 else cuts1.getD (i - 1) 0) := by
    intro i hi
    unfold hintSegment
    have hstop : cuts1.getD i 0 ≤ omega :=
      Nat.le_trans (pairwise_le_getD_mono hpw1 (Nat.le_sub_one_of_lt hi) (by rw [hclen1]; omega)) hle1
    simp only [List.length_take, List.length_drop, hilen1]
    omega
  have hsegLen2 : ∀ i, i < k →
      (hintSegment idx2 cuts2 i).length =
      cuts2.getD i 0 - (if i = 0 then 0 else cuts2.getD (i - 1) 0) := by
    intro i hi
    unfold hintSegment
    have hstop : cuts2.getD i 0 ≤ omega :=
      Nat.le_trans (pairwise_le_getD_mono hpw2 (Nat.le_sub_one_of_lt hi) (by rw [hclen2]; omega)) hle2
    simp only [List.length_take, List.length_drop, hilen2]
    omega
  have hcutsGetD : ∀ i, i < k → cuts1.getD i 0 = cuts2.getD i 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hlenEq := congrArg List.length (hsegEq 0 hi)
      rw [hsegLen1 0 hi, hsegLen2 0 hi] at hlenEq
      simpa using hlenEq
    | succ i ih =>
      intro hi
      have hi' : i < k := Nat.lt_of_succ_lt hi
      have hprev := ih hi'
      have hlenEq := congrArg List.length (hsegEq (i + 1) hi)
      rw [hsegLen1 (i + 1) hi, hsegLen2 (i + 1) hi] at hlenEq
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlenEq
      have hmono1 : cuts1.getD i 0 ≤ cuts1.getD (i + 1) 0 :=
        pairwise_le_getD_mono hpw1 (Nat.le_succ i) (by rw [hclen1]; exact hi)
      have hmono2 : cuts2.getD i 0 ≤ cuts2.getD (i + 1) 0 :=
        pairwise_le_getD_mono hpw2 (Nat.le_succ i) (by rw [hclen2]; exact hi)
      omega
  have hcutsEq : cuts1 = cuts2 := by
    apply List.ext_getElem (by rw [hclen1, hclen2])
    intro i h1' h2'
    have hi : i < k := by rw [hclen1] at h1'; exact h1'
    have hgd := hcutsGetD i hi
    simpa [List.getD, h1', h2'] using hgd
  have hlastEq : cuts1.getD (k - 1) 0 = cuts2.getD (k - 1) 0 := by rw [hcutsEq]
  have hflatEq : (List.range k).flatMap (fun i => hintSegment idx1 cuts1 i) =
                 (List.range k).flatMap (fun i => hintSegment idx2 cuts2 i) := by
    have hcongr : ∀ {α β : Type} (l : List α) (f g : α → List β),
        (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
      intro α β l f g hfg
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.flatMap_cons, hfg a (List.mem_cons_self ..),
          ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
    apply hcongr
    intro i hi
    exact hsegEq i (List.mem_range.mp hi)
  have htakeEq : idx1.take (cuts1.getD (k - 1) 0) = idx2.take (cuts1.getD (k - 1) 0) := by
    have hf1 := flatMap_hintSegment_eq_take idx1 cuts1 hpw1 k (by rw [hclen1]; exact Nat.le_refl k)
    have hf2 := flatMap_hintSegment_eq_take idx2 cuts2 hpw2 k (by rw [hclen2]; exact Nat.le_refl k)
    have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
    simp only [hk0, ↓reduceIte] at hf1 hf2
    rw [← hf1, hflatEq, hf2, ← hlastEq]
  have hdrop1 : idx1.drop (cuts1.getD (k - 1) 0) =
      List.replicate (omega - cuts1.getD (k - 1) 0) 0 := by
    have hlen : (idx1.drop (cuts1.getD (k - 1) 0)).length = omega - cuts1.getD (k - 1) 0 := by
      simp [hilen1]
    rw [← hlen]
    apply list_eq_replicate_zero_of_all_zero
    intro t ht
    have ht' : t < omega - cuts1.getD (k - 1) 0 := by rwa [hlen] at ht
    have hlt : cuts1.getD (k - 1) 0 + t < omega := by omega
    have hz := hpad1 (cuts1.getD (k - 1) 0 + t) (Nat.le_add_right _ _) hlt
    rw [List.getD, List.getElem?_drop]
    exact hz
  have hdrop2 : idx2.drop (cuts1.getD (k - 1) 0) =
      List.replicate (omega - cuts1.getD (k - 1) 0) 0 := by
    rw [hlastEq]
    have hlen : (idx2.drop (cuts2.getD (k - 1) 0)).length = omega - cuts2.getD (k - 1) 0 := by
      simp [hilen2]
    rw [← hlen]
    apply list_eq_replicate_zero_of_all_zero
    intro t ht
    have ht' : t < omega - cuts2.getD (k - 1) 0 := by rwa [hlen] at ht
    have hlt : cuts2.getD (k - 1) 0 + t < omega := by omega
    have hz := hpad2 (cuts2.getD (k - 1) 0 + t) (Nat.le_add_right _ _) hlt
    rw [List.getD, List.getElem?_drop]
    exact hz
  have hidxEq : idx1 = idx2 := by
    rw [← List.take_append_drop (cuts1.getD (k - 1) 0) idx1,
        ← List.take_append_drop (cuts1.getD (k - 1) 0) idx2,
        htakeEq, hdrop1, hdrop2]
  have htakeB : b1.take omega = b2.take omega := list_eq_of_map_toNat_eq hidxEq
  have hdropB : b1.drop omega = b2.drop omega := list_eq_of_map_toNat_eq hcutsEq
  rw [← List.take_append_drop omega b1, ← List.take_append_drop omega b2, htakeB, hdropB]

/-! ## Section 4: z Vector Bit-Unpacking Bijection (decode_z_strict) -/

/-- Exact coefficient range predicate for z: in Z_q, representing [-(gamma1 - 1), gamma1]. -/
def inZRange (gamma1 x : Nat) : Prop :=
  x ≤ gamma1 ∨ (Q - (gamma1 - 1) ≤ x ∧ x < Q)

def inZRangeBool (gamma1 x : Nat) : Bool :=
  decide (x ≤ gamma1) || (decide (Q - (gamma1 - 1) ≤ x) && decide (x < Q))

theorem inZRangeBool_eq_true_iff (gamma1 x : Nat) :
    inZRangeBool gamma1 x = true ↔ inZRange gamma1 x := by
  unfold inZRangeBool inZRange
  simp [Bool.or_eq_true, Bool.and_eq_true]

/-- Centered integer representation of a Z_q element in [-(gamma1 - 1), gamma1]. -/
def centeredZ (gamma1 x : Nat) : Int :=
  if x ≤ gamma1 then (x : Int) else (x : Int) - (Q : Int)

theorem inZRange_iff_centered (gamma1 x : Nat) (h2g : 2 * gamma1 < Q) (hg : 0 < gamma1) :
    inZRange gamma1 x ↔
      x < Q ∧ -((gamma1 - 1 : Nat) : Int) ≤ centeredZ gamma1 x ∧ centeredZ gamma1 x ≤ (gamma1 : Int) := by
  unfold inZRange centeredZ
  by_cases hx : x ≤ gamma1
  · simp only [hx, ↓reduceIte, true_or, true_iff]
    omega
  · simp only [hx, ↓reduceIte, false_or]
    omega

/-- Map an unpacked bits-bit unsigned value val in [0, 2*gamma1 - 1] into Z_q
    matching ml-dsa/src/encode.rs:36-44 (diff = gamma1 - val; if diff < 0 then diff + Q). -/
def decodeZCoeff (gamma1 val : Nat) : Nat :=
  if val ≤ gamma1 then gamma1 - val else Q + gamma1 - val

/-- Inverse map from Z_q coefficient in [-(gamma1 - 1), gamma1] to [0, 2*gamma1 - 1],
    matching ml-dsa/src/encode.rs:449 (sub_from(b, to_encode)). -/
def encodeZCoeff (gamma1 x : Nat) : Nat :=
  if x ≤ gamma1 then gamma1 - x else Q + gamma1 - x

theorem decodeZCoeff_inRange (gamma1 val : Nat) (h2g : 2 * gamma1 < Q) (hval : val < 2 * gamma1) :
    inZRange gamma1 (decodeZCoeff gamma1 val) := by
  unfold inZRange decodeZCoeff
  by_cases hv : val ≤ gamma1
  · simp only [hv, ↓reduceIte]
    left; omega
  · simp only [hv, ↓reduceIte]
    right; omega

theorem encodeZCoeff_lt (gamma1 x : Nat) (hg : 0 < gamma1) (_h2g : 2 * gamma1 < Q)
    (hx : inZRange gamma1 x) :
    encodeZCoeff gamma1 x < 2 * gamma1 := by
  unfold inZRange at hx
  unfold encodeZCoeff
  by_cases hle : x ≤ gamma1
  · simp only [hle, ↓reduceIte]; omega
  · simp only [hle, ↓reduceIte]
    rcases hx with h | ⟨h1, h2⟩
    · exact absurd h hle
    · omega

theorem encodeZCoeff_decodeZCoeff (gamma1 val : Nat) (h2g : 2 * gamma1 < Q)
    (hval : val < 2 * gamma1) :
    encodeZCoeff gamma1 (decodeZCoeff gamma1 val) = val := by
  unfold decodeZCoeff encodeZCoeff
  by_cases hv : val ≤ gamma1
  · simp only [hv, ↓reduceIte]
    have hle : gamma1 - val ≤ gamma1 := by omega
    simp only [hle, ↓reduceIte]
    omega
  · simp only [hv, ↓reduceIte]
    have hgt : ¬ (Q + gamma1 - val ≤ gamma1) := by omega
    simp only [hgt, ↓reduceIte]
    omega

theorem decodeZCoeff_encodeZCoeff (gamma1 x : Nat) (_h2g : 2 * gamma1 < Q)
    (hx : inZRange gamma1 x) :
    decodeZCoeff gamma1 (encodeZCoeff gamma1 x) = x := by
  unfold inZRange at hx
  unfold encodeZCoeff decodeZCoeff
  by_cases hle : x ≤ gamma1
  · simp only [hle, ↓reduceIte]
    have hv : gamma1 - x ≤ gamma1 := by omega
    simp only [hv, ↓reduceIte]
    omega
  · simp only [hle, ↓reduceIte]
    rcases hx with h | ⟨h1, h2⟩
    · exact absurd h hle
    · have hv : ¬ (Q + gamma1 - x ≤ gamma1) := by omega
      simp only [hv, ↓reduceIte]
      omega

/-- Decode 4 z-coefficients from one p.zChunkBytes-byte chunk (encode.rs:15-44). -/
def decodeZChunk (p : ParamSet) (chunk : List UInt8) : List Nat :=
  let (v0, v1, v2, v3) := unpack4 p.zBits (bytesToNatLE chunk)
  [decodeZCoeff p.gamma1 v0, decodeZCoeff p.gamma1 v1,
   decodeZCoeff p.gamma1 v2, decodeZCoeff p.gamma1 v3]

/-- Encode 4 z-coefficients into one p.zChunkBytes-byte chunk. -/
def encodeZChunk (p : ParamSet) (coeffs : List Nat) : Option (List UInt8) :=
  match coeffs with
  | [c0, c1, c2, c3] =>
    if inZRangeBool p.gamma1 c0 && inZRangeBool p.gamma1 c1 &&
       inZRangeBool p.gamma1 c2 && inZRangeBool p.gamma1 c3 then
      let w := pack4 p.zBits
        (encodeZCoeff p.gamma1 c0) (encodeZCoeff p.gamma1 c1)
        (encodeZCoeff p.gamma1 c2) (encodeZCoeff p.gamma1 c3)
      some (natToBytesLE p.zChunkBytes w)
    else none
  | _ => none

/-- Decode one z polynomial (64 chunks of p.zChunkBytes -> 256 coefficients). -/
def decodeZPoly (p : ParamSet) (bytes : List UInt8) : Option (List Nat) :=
  if bytes.length != p.zPolyBytes then none
  else some ((splitChunks GROUPS p.zChunkBytes bytes).flatMap (decodeZChunk p))

/-- Encode one z polynomial (256 coefficients in [-(gamma1-1), gamma1] -> p.zPolyBytes bytes). -/
def tryEncodeZPoly (p : ParamSet) (poly : List Nat) : Option (List UInt8) :=
  if poly.length != N then none
  else
    let rec go : List (List Nat) → Option (List UInt8)
      | [] => some []
      | c :: cs =>
        match encodeZChunk p c, go cs with
        | some bs, some rest => some (bs ++ rest)
        | _, _ => none
    go (splitChunks GROUPS 4 poly)

/-- Decode the full z vector (p.l polynomials) from p.zBytes bytes. -/
def decodeZ (p : ParamSet) (bytes : List UInt8) : Option (List (List Nat)) :=
  if bytes.length != p.zBytes then none
  else
    let rec go : List (List UInt8) → Option (List (List Nat))
      | [] => some []
      | pb :: pbs =>
        match decodeZPoly p pb, go pbs with
        | some poly, some rest => some (poly :: rest)
        | _, _ => none
    go (splitChunks p.l p.zPolyBytes bytes)

/-- Encode the full z vector (p.l polynomials of 256 in-range coeffs) to p.zBytes bytes. -/
def tryEncodeZ (p : ParamSet) (z : List (List Nat)) : Option (List UInt8) :=
  if z.length != p.l then none
  else
    let rec go : List (List Nat) → Option (List UInt8)
      | [] => some []
      | poly :: polys =>
        match tryEncodeZPoly p poly, go polys with
        | some bs, some rest => some (bs ++ rest)
        | _, _ => none
    go z

/-- Canonical validity predicate for a decoded z vector. -/
def ZVecCanonical (p : ParamSet) (z : List (List Nat)) : Prop :=
  z.length = p.l ∧
  ∀ poly ∈ z, poly.length = N ∧ ∀ c ∈ poly, inZRange p.gamma1 c

theorem pow_zBits_eq_two_gamma1 (p : ParamSet) : 2 ^ p.zBits = 2 * p.gamma1 := by
  unfold ParamSet.zBits ParamSet.gamma1
  rw [Nat.pow_succ, Nat.mul_comm]

theorem gamma1_pos (p : ParamSet) : 0 < p.gamma1 :=
  Nat.two_pow_pos p.gamma1Bits

theorem pow_four_zBits_eq_256_chunk (p : ParamSet) (hp : p.Valid) :
    (2 ^ p.zBits) ^ 4 = 256 ^ p.zChunkBytes := by
  unfold ParamSet.zChunkBytes
  rcases hp.zBitsValid with h | h <;> rw [h] <;> decide

theorem decodeZChunk_length (p : ParamSet) (chunk : List UInt8) :
    (decodeZChunk p chunk).length = 4 := by
  simp [decodeZChunk]

theorem decodeZChunk_inRange (p : ParamSet) (hp : p.Valid) (chunk : List UInt8) :
    ∀ c ∈ decodeZChunk p chunk, inZRange p.gamma1 c := by
  unfold decodeZChunk unpack4
  dsimp only
  have hB : 2 ^ p.zBits = 2 * p.gamma1 := pow_zBits_eq_two_gamma1 p
  have hBpos : 0 < 2 ^ p.zBits := Nat.two_pow_pos p.zBits
  have h0 : bytesToNatLE chunk % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h1 : (bytesToNatLE chunk / 2 ^ p.zBits) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h2 : (bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h3 : (bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h0
  · exact decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h1
  · exact decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h2
  · exact decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h3

theorem encodeZChunk_decodeZChunk (p : ParamSet) (hp : p.Valid) (chunk : List UInt8)
    (hlen : chunk.length = p.zChunkBytes) :
    encodeZChunk p (decodeZChunk p chunk) = some chunk := by
  unfold decodeZChunk encodeZChunk unpack4
  dsimp only
  have hB : 2 ^ p.zBits = 2 * p.gamma1 := pow_zBits_eq_two_gamma1 p
  have hBpos : 0 < 2 ^ p.zBits := Nat.two_pow_pos p.zBits
  have h0 : bytesToNatLE chunk % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h1 : (bytesToNatLE chunk / 2 ^ p.zBits) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h2 : (bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have h3 : (bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits < 2 * p.gamma1 := by rw [← hB]; exact Nat.mod_lt _ hBpos
  have hr0 : inZRangeBool p.gamma1 (decodeZCoeff p.gamma1 (bytesToNatLE chunk % 2 ^ p.zBits)) = true :=
    (inZRangeBool_eq_true_iff _ _).mpr (decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h0)
  have hr1 : inZRangeBool p.gamma1 (decodeZCoeff p.gamma1 ((bytesToNatLE chunk / 2 ^ p.zBits) % 2 ^ p.zBits)) = true :=
    (inZRangeBool_eq_true_iff _ _).mpr (decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h1)
  have hr2 : inZRangeBool p.gamma1 (decodeZCoeff p.gamma1 ((bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits)) = true :=
    (inZRangeBool_eq_true_iff _ _).mpr (decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h2)
  have hr3 : inZRangeBool p.gamma1 (decodeZCoeff p.gamma1 ((bytesToNatLE chunk / (2 ^ p.zBits * 2 ^ p.zBits * 2 ^ p.zBits)) % 2 ^ p.zBits)) = true :=
    (inZRangeBool_eq_true_iff _ _).mpr (decodeZCoeff_inRange p.gamma1 _ hp.twoGamma1LtQ h3)
  simp only [hr0, hr1, hr2, hr3, Bool.and_self, ↓reduceIte]
  rw [encodeZCoeff_decodeZCoeff p.gamma1 _ hp.twoGamma1LtQ h0,
      encodeZCoeff_decodeZCoeff p.gamma1 _ hp.twoGamma1LtQ h1,
      encodeZCoeff_decodeZCoeff p.gamma1 _ hp.twoGamma1LtQ h2,
      encodeZCoeff_decodeZCoeff p.gamma1 _ hp.twoGamma1LtQ h3]
  have hwlt : bytesToNatLE chunk < (2 ^ p.zBits) ^ 4 := by
    rw [pow_four_zBits_eq_256_chunk p hp, ← hlen]
    exact bytesToNatLE_lt chunk
  have hpu := pack4_unpack4 p.zBits (bytesToNatLE chunk) hwlt
  dsimp only [unpack4] at hpu
  rw [hpu, ← hlen, natToBytesLE_bytesToNatLE]

theorem decodeZChunk_encodeZChunk (p : ParamSet) (hp : p.Valid) (coeffs : List Nat) (bs : List UInt8)
    (heq : encodeZChunk p coeffs = some bs) :
    bs.length = p.zChunkBytes ∧ decodeZChunk p bs = coeffs := by
  unfold encodeZChunk at heq
  split at heq
  · rename_i c0 c1 c2 c3
    split at heq
    · rename_i hcond
      cases heq
      have h0 : inZRange p.gamma1 c0 := by
        simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff] at hcond; exact hcond.1.1.1
      have h1 : inZRange p.gamma1 c1 := by
        simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff] at hcond; exact hcond.1.1.2
      have h2 : inZRange p.gamma1 c2 := by
        simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff] at hcond; exact hcond.1.2
      have h3 : inZRange p.gamma1 c3 := by
        simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff] at hcond; exact hcond.2
      have hB : 2 ^ p.zBits = 2 * p.gamma1 := pow_zBits_eq_two_gamma1 p
      have e0 : encodeZCoeff p.gamma1 c0 < 2 ^ p.zBits := by
        rw [hB]; exact encodeZCoeff_lt p.gamma1 c0 (gamma1_pos p) hp.twoGamma1LtQ h0
      have e1 : encodeZCoeff p.gamma1 c1 < 2 ^ p.zBits := by
        rw [hB]; exact encodeZCoeff_lt p.gamma1 c1 (gamma1_pos p) hp.twoGamma1LtQ h1
      have e2 : encodeZCoeff p.gamma1 c2 < 2 ^ p.zBits := by
        rw [hB]; exact encodeZCoeff_lt p.gamma1 c2 (gamma1_pos p) hp.twoGamma1LtQ h2
      have e3 : encodeZCoeff p.gamma1 c3 < 2 ^ p.zBits := by
        rw [hB]; exact encodeZCoeff_lt p.gamma1 c3 (gamma1_pos p) hp.twoGamma1LtQ h3
      have hwlt : pack4 p.zBits (encodeZCoeff p.gamma1 c0) (encodeZCoeff p.gamma1 c1)
          (encodeZCoeff p.gamma1 c2) (encodeZCoeff p.gamma1 c3) < 256 ^ p.zChunkBytes := by
        rw [← pow_four_zBits_eq_256_chunk p hp]
        exact pack4_lt p.zBits _ _ _ _ e0 e1 e2 e3
      refine ⟨natToBytesLE_length _ _, ?_⟩
      unfold decodeZChunk
      rw [bytesToNatLE_natToBytesLE _ _ hwlt, unpack4_pack4 p.zBits _ _ _ _ e0 e1 e2 e3]
      dsimp only
      rw [decodeZCoeff_encodeZCoeff p.gamma1 c0 hp.twoGamma1LtQ h0,
          decodeZCoeff_encodeZCoeff p.gamma1 c1 hp.twoGamma1LtQ h1,
          decodeZCoeff_encodeZCoeff p.gamma1 c2 hp.twoGamma1LtQ h2,
          decodeZCoeff_encodeZCoeff p.gamma1 c3 hp.twoGamma1LtQ h3]
    · cases heq
  · cases heq

theorem encodeZChunk_isSome_iff (p : ParamSet) (coeffs : List Nat) :
    (encodeZChunk p coeffs).isSome ↔
      coeffs.length = 4 ∧ ∀ c ∈ coeffs, inZRange p.gamma1 c := by
  unfold encodeZChunk
  match coeffs with
  | [c0, c1, c2, c3] =>
    simp only [List.length_cons, List.length_nil, true_and, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h : (inZRangeBool p.gamma1 c0 && inZRangeBool p.gamma1 c1 &&
                  inZRangeBool p.gamma1 c2 && inZRangeBool p.gamma1 c3) = true
    · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff] at h
      intro c hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    · have hf : (inZRangeBool p.gamma1 c0 && inZRangeBool p.gamma1 c1 &&
                 inZRangeBool p.gamma1 c2 && inZRangeBool p.gamma1 c3) = false := by
        cases hc : (inZRangeBool p.gamma1 c0 && inZRangeBool p.gamma1 c1 &&
                    inZRangeBool p.gamma1 c2 && inZRangeBool p.gamma1 c3) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hall
      apply h
      simp only [Bool.and_eq_true, inZRangeBool_eq_true_iff]
      exact ⟨⟨⟨hall c0 (Or.inl rfl), hall c1 (Or.inr (Or.inl rfl))⟩,
              hall c2 (Or.inr (Or.inr (Or.inl rfl)))⟩,
             hall c3 (Or.inr (Or.inr (Or.inr rfl)))⟩
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | [_, _, _] => simp
  | _ :: _ :: _ :: _ :: _ :: _ => simp

theorem tryEncodeZPoly_go_decode (p : ParamSet) (hp : p.Valid) (chunks : List (List UInt8))
    (hmem : ∀ c ∈ chunks, c.length = p.zChunkBytes) :
    tryEncodeZPoly.go p (chunks.map (decodeZChunk p)) = some chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.length = p.zChunkBytes := hmem c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x.length = p.zChunkBytes := fun x hx => hmem x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, List.flatten_cons, tryEncodeZPoly.go,
      encodeZChunk_decodeZChunk p hp c hc, ih hcs]

theorem tryEncodeZPoly_decodeZPoly (p : ParamSet) (hp : p.Valid)
    (bytes : List UInt8) (poly : List Nat)
    (h : decodeZPoly p bytes = some poly) :
    tryEncodeZPoly p poly = some bytes := by
  unfold decodeZPoly at h
  by_cases hlen : bytes.length = p.zPolyBytes
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    let chunks := splitChunks GROUPS p.zChunkBytes bytes
    have hclen : chunks.length = GROUPS := splitChunks_length GROUPS p.zChunkBytes bytes
    have hcmem : ∀ c ∈ chunks, c.length = p.zChunkBytes :=
      splitChunks_mem_length GROUPS p.zChunkBytes bytes hlen
    have hpolyLen : (chunks.flatMap (decodeZChunk p)).length = N := by
      have h1 : chunks.flatMap (decodeZChunk p) = (chunks.map (decodeZChunk p)).flatten := by
        rw [flatMap_eq_flatten_map]
      rw [h1, flatten_length_uniform (chunks.map (decodeZChunk p)) 4]
      · simp [hclen, GROUPS, N]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact decodeZChunk_length p c
    unfold tryEncodeZPoly
    change (if (chunks.flatMap (decodeZChunk p)).length != N then none
            else tryEncodeZPoly.go p (splitChunks GROUPS 4 (chunks.flatMap (decodeZChunk p)))) = some bytes
    simp only [bne_iff_ne, ne_eq, hpolyLen, not_true_eq_false, ↓reduceIte]
    have hsplit : splitChunks GROUPS 4 (chunks.flatMap (decodeZChunk p)) =
                  chunks.map (decodeZChunk p) := by
      rw [flatMap_eq_flatten_map]
      apply splitChunks_flatten GROUPS 4 (chunks.map (decodeZChunk p))
      · simp [hclen]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact decodeZChunk_length p c
    rw [hsplit, tryEncodeZPoly_go_decode p hp chunks hcmem, flatten_splitChunks GROUPS p.zChunkBytes bytes hlen]
  · simp [hlen] at h

theorem tryEncodeZPoly_go_isSome_iff (p : ParamSet) (chunks : List (List Nat)) :
    (tryEncodeZPoly.go p chunks).isSome ↔
      ∀ c ∈ chunks, c.length = 4 ∧ ∀ x ∈ c, inZRange p.gamma1 x := by
  induction chunks with
  | nil => simp [tryEncodeZPoly.go]
  | cons c cs ih =>
    simp only [tryEncodeZPoly.go, List.mem_cons]
    cases hc : encodeZChunk p c with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hall
      have hsome := (encodeZChunk_isSome_iff p c).mpr (hall c (Or.inl rfl))
      rw [hc] at hsome
      cases hsome
    | some bs =>
      have hcProp := (encodeZChunk_isSome_iff p c).mp (by simp [hc])
      cases hcs : tryEncodeZPoly.go p cs with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have hsome := ih.mpr (fun x hx => hall x (Or.inr hx))
        rw [hcs] at hsome
        cases hsome
      | some rest =>
        simp only [Option.isSome_some, true_iff]
        have hcsProp := ih.mp (by simp [hcs])
        intro x hx
        rcases hx with rfl | hx
        · exact hcProp
        · exact hcsProp x hx

theorem tryEncodeZPoly_accepts_iff (p : ParamSet) (poly : List Nat) :
    (tryEncodeZPoly p poly).isSome ↔
      poly.length = N ∧ ∀ x ∈ poly, inZRange p.gamma1 x := by
  unfold tryEncodeZPoly
  by_cases hlen : poly.length = N
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte, tryEncodeZPoly_go_isSome_iff,
      true_and]
    have hsplitLen : poly.length = GROUPS * 4 := by simpa [GROUPS, N] using hlen
    have hflat : (splitChunks GROUPS 4 poly).flatten = poly :=
      flatten_splitChunks GROUPS 4 poly hsplitLen
    constructor
    · intro hall x hx
      rw [← hflat, List.mem_flatten] at hx
      rcases hx with ⟨c, hc, hxc⟩
      exact (hall c hc).2 x hxc
    · intro hall c hc
      refine ⟨splitChunks_mem_length GROUPS 4 poly hsplitLen c hc, fun x hxc => ?_⟩
      apply hall x
      rw [← hflat, List.mem_flatten]
      exact ⟨c, hc, hxc⟩
  · simp [hlen]

theorem decodeZPoly_tryEncodeZPoly_go (p : ParamSet) (hp : p.Valid)
    (chunks : List (List Nat)) (bs : List UInt8)
    (h : tryEncodeZPoly.go p chunks = some bs) :
    bs.length = chunks.length * p.zChunkBytes ∧
    (splitChunks chunks.length p.zChunkBytes bs).flatMap (decodeZChunk p) = chunks.flatten := by
  induction chunks generalizing bs with
  | nil =>
    simp [tryEncodeZPoly.go] at h
    subst h
    simp [splitChunks]
  | cons c cs ih =>
    simp only [tryEncodeZPoly.go] at h
    cases hc : encodeZChunk p c with
    | none => simp [hc] at h
    | some b =>
      cases hcs : tryEncodeZPoly.go p cs with
      | none => simp [hc, hcs] at h
      | some rest =>
        simp only [hc, hcs, Option.some.injEq] at h
        subst h
        obtain ⟨hblen, hbdec⟩ := decodeZChunk_encodeZChunk p hp c b hc
        obtain ⟨hrlen, hrdec⟩ := ih rest hcs
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_cons, hblen, hrlen, Nat.succ_mul]
          omega
        · simp only [List.length_cons, splitChunks, List.take_left' hblen, List.drop_left' hblen,
            List.flatMap_cons, List.flatten_cons, hbdec, hrdec]

theorem decodeZPoly_tryEncodeZPoly (p : ParamSet) (hp : p.Valid)
    (poly : List Nat) (bytes : List UInt8)
    (h : tryEncodeZPoly p poly = some bytes) :
    decodeZPoly p bytes = some poly := by
  unfold tryEncodeZPoly at h
  by_cases hlen : poly.length = N
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    obtain ⟨hblen, hdec⟩ := decodeZPoly_tryEncodeZPoly_go p hp (splitChunks GROUPS 4 poly) bytes h
    have hsl : (splitChunks GROUPS 4 poly).length = GROUPS := splitChunks_length GROUPS 4 poly
    rw [hsl] at hblen hdec
    have hflat : (splitChunks GROUPS 4 poly).flatten = poly :=
      flatten_splitChunks GROUPS 4 poly (by simpa [GROUPS, N] using hlen)
    unfold decodeZPoly
    have hzb : bytes.length = p.zPolyBytes := by simpa [ParamSet.zPolyBytes] using hblen
    simp only [bne_iff_ne, ne_eq, hzb, not_true_eq_false, ↓reduceIte, hdec, hflat]
  · simp [hlen] at h

theorem tryEncodeZ_go_decodeZ_go (p : ParamSet) (hp : p.Valid)
    (polyChunks : List (List UInt8)) (z : List (List Nat))
    (h : decodeZ.go p polyChunks = some z) :
    tryEncodeZ.go p z = some polyChunks.flatten := by
  induction polyChunks generalizing z with
  | nil =>
    simp [decodeZ.go] at h
    subst h
    rfl
  | cons pb pbs ih =>
    simp only [decodeZ.go] at h
    cases hpb : decodeZPoly p pb with
    | none => simp [hpb] at h
    | some poly =>
      cases hpbs : decodeZ.go p pbs with
      | none => simp [hpb, hpbs] at h
      | some rest =>
        simp only [hpb, hpbs, Option.some.injEq] at h
        subst h
        simp only [tryEncodeZ.go, tryEncodeZPoly_decodeZPoly p hp pb poly hpb,
          ih rest hpbs, List.flatten_cons]

theorem decodeZ_go_length (p : ParamSet) (polyChunks : List (List UInt8)) (z : List (List Nat))
    (h : decodeZ.go p polyChunks = some z) : z.length = polyChunks.length := by
  induction polyChunks generalizing z with
  | nil => simp [decodeZ.go] at h; subst h; rfl
  | cons pb pbs ih =>
    simp only [decodeZ.go] at h
    cases hpb : decodeZPoly p pb <;> cases hpbs : decodeZ.go p pbs <;> simp_all
    subst h; simp [ih]

theorem tryEncodeZ_decodeZ (p : ParamSet) (hp : p.Valid) (bytes : List UInt8) (z : List (List Nat))
    (h : decodeZ p bytes = some z) :
    tryEncodeZ p z = some bytes := by
  unfold decodeZ at h
  by_cases hlen : bytes.length = p.zBytes
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    have hzlen : z.length = p.l := by
      rw [decodeZ_go_length p _ z h, splitChunks_length]
    unfold tryEncodeZ
    simp only [bne_iff_ne, ne_eq, hzlen, not_true_eq_false, ↓reduceIte]
    rw [tryEncodeZ_go_decodeZ_go p hp _ z h, flatten_splitChunks p.l p.zPolyBytes bytes hlen]
  · simp [hlen] at h

theorem tryEncodeZ_go_isSome_iff (p : ParamSet) (z : List (List Nat)) :
    (tryEncodeZ.go p z).isSome ↔
      ∀ poly ∈ z, poly.length = N ∧ ∀ c ∈ poly, inZRange p.gamma1 c := by
  induction z with
  | nil => simp [tryEncodeZ.go]
  | cons poly polys ih =>
    simp only [tryEncodeZ.go, List.mem_cons]
    cases h1 : tryEncodeZPoly p poly with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hall
      have hs := (tryEncodeZPoly_accepts_iff p poly).mpr (hall poly (Or.inl rfl))
      rw [h1] at hs; cases hs
    | some bs =>
      have hp1 := (tryEncodeZPoly_accepts_iff p poly).mp (by simp [h1])
      cases h2 : tryEncodeZ.go p polys with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have hs := ih.mpr (fun x hx => hall x (Or.inr hx))
        rw [h2] at hs; cases hs
      | some rest =>
        simp only [Option.isSome_some, true_iff]
        have hp2 := ih.mp (by simp [h2])
        intro x hx
        rcases hx with rfl | hx
        · exact hp1
        · exact hp2 x hx

/-- tryEncodeZ accepts iff every polynomial has length 256 and every coefficient lies in
    [-(gamma1 - 1), gamma1]. -/
theorem tryEncodeZ_accepts_iff (p : ParamSet) (z : List (List Nat)) :
    (tryEncodeZ p z).isSome ↔ ZVecCanonical p z := by
  unfold tryEncodeZ ZVecCanonical
  by_cases hlen : z.length = p.l
  · simp [hlen, tryEncodeZ_go_isSome_iff]
  · simp [hlen]

theorem decodeZ_go_tryEncodeZ_go (p : ParamSet) (hp : p.Valid)
    (z : List (List Nat)) (bytes : List UInt8)
    (h : tryEncodeZ.go p z = some bytes) :
    bytes.length = z.length * p.zPolyBytes ∧
    decodeZ.go p (splitChunks z.length p.zPolyBytes bytes) = some z := by
  induction z generalizing bytes with
  | nil =>
    simp [tryEncodeZ.go] at h
    subst h
    simp [splitChunks, decodeZ.go]
  | cons poly polys ih =>
    simp only [tryEncodeZ.go] at h
    cases h1 : tryEncodeZPoly p poly with
    | none => simp [h1] at h
    | some bs =>
      cases h2 : tryEncodeZ.go p polys with
      | none => simp [h1, h2] at h
      | some rest =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hdec1 := decodeZPoly_tryEncodeZPoly p hp poly bs h1
        have hbsLen : bs.length = p.zPolyBytes := by
          unfold decodeZPoly at hdec1
          by_cases hl : bs.length = p.zPolyBytes
          · exact hl
          · simp [hl] at hdec1
        obtain ⟨hrlen, hrdec⟩ := ih rest h2
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_cons, hbsLen, hrlen, Nat.succ_mul]
          omega
        · simp only [List.length_cons, splitChunks, List.take_left' hbsLen, List.drop_left' hbsLen,
            decodeZ.go, hdec1, hrdec]

theorem decodeZ_tryEncodeZ (p : ParamSet) (hp : p.Valid) (z : List (List Nat)) (bytes : List UInt8)
    (h : tryEncodeZ p z = some bytes) :
    decodeZ p bytes = some z := by
  unfold tryEncodeZ at h
  by_cases hlen : z.length = p.l
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    obtain ⟨hblen, hdec⟩ := decodeZ_go_tryEncodeZ_go p hp z bytes h
    rw [hlen] at hblen hdec
    unfold decodeZ
    have hzb : bytes.length = p.zBytes := by simpa [ParamSet.zBytes] using hblen
    simp only [bne_iff_ne, ne_eq, hzb, not_true_eq_false, ↓reduceIte, hdec]
  · simp [hlen] at h

/-- Bijective strictness of z decoding (decode_z_strict):
    For every valid parameter set (ML-DSA-44/65/87), decodeZ is strictly injective on bytes,
    outputs coefficients strictly in [-(gamma1 - 1), gamma1], and forms a bijection with
    tryEncodeZ. -/
theorem decode_z_strict (p : ParamSet) (hp : p.Valid) (b1 b2 : List UInt8) (z : List (List Nat))
    (h1 : decodeZ p b1 = some z) (h2 : decodeZ p b2 = some z) :
    b1 = b2 := by
  have e1 := tryEncodeZ_decodeZ p hp b1 z h1
  have e2 := tryEncodeZ_decodeZ p hp b2 z h2
  rw [e1] at e2
  exact Option.some.inj e2

theorem decodeZ_outputs_inRange (p : ParamSet) (hp : p.Valid) (bytes : List UInt8) (z : List (List Nat))
    (h : decodeZ p bytes = some z) : ZVecCanonical p z := by
  have hsome : (tryEncodeZ p z).isSome := by
    rw [tryEncodeZ_decodeZ p hp bytes z h]; rfl
  exact (tryEncodeZ_accepts_iff p z).mp hsome

/-! ## Section 5: Full Signature Decoding Strictness (decode_sig_strict) -/

/-- Exact infinity-norm check from ml-dsa/src/algebra.rs:287-338 (norm_reaches_public).
    Returns true iff some coefficient x has centered infinity norm >= bound,
    i.e., bound <= x <= Q - bound. -/
def coeffNormReaches (bound x : Nat) : Bool :=
  decide (bound ≤ x) && decide (x ≤ Q - bound)

def normReachesPublic (z : List (List Nat)) (bound : Nat) : Bool :=
  z.any (fun poly => poly.any (coeffNormReaches bound))

/-- Decoded ML-DSA signature (ml-dsa/src/lib.rs:96). -/
structure Signature (p : ParamSet) where
  cTilde : List UInt8
  z : List (List Nat)
  h : Hint p.k

/-- Exact model of Signature::decode (ml-dsa/src/lib.rs:114-126). -/
def decodeSig (p : ParamSet) (bytes : List UInt8) : Option (Signature p) :=
  if bytes.length != p.sigBytes then none
  else
    let cTilde := bytes.take p.lambdaBytes
    let zBytes := (bytes.drop p.lambdaBytes).take p.zBytes
    let hBytes := bytes.drop (p.lambdaBytes + p.zBytes)
    match decodeZ p zBytes, decodeHint p.omega p.k hBytes with
    | some z, some h =>
      if normReachesPublic z p.gamma1MinusBeta then none
      else some { cTilde := cTilde, z := z, h := h }
    | _, _ => none

/-- Exact model of Signature::encode (ml-dsa/src/lib.rs:105-110). -/
def tryEncodeSig (p : ParamSet) (sig : Signature p) : Option (List UInt8) :=
  if sig.cTilde.length != p.lambdaBytes then none
  else
    match tryEncodeZ p sig.z with
    | none => none
    | some zBytes => some (sig.cTilde ++ zBytes ++ encodeHint p.omega p.k sig.h)

/-- Strict canonical signature decoding (decode_sig_strict):
    No two distinct byte strings can decode to the same accepted ML-DSA signature. -/
theorem decode_sig_strict (p : ParamSet) (hp : p.Valid)
    (b1 b2 : List UInt8) (s : Signature p)
    (h1 : decodeSig p b1 = some s) (h2 : decodeSig p b2 = some s) :
    b1 = b2 := by
  unfold decodeSig at h1 h2
  by_cases hl1 : b1.length = p.sigBytes
  · by_cases hl2 : b2.length = p.sigBytes
    · simp only [bne_iff_ne, ne_eq, hl1, hl2, not_true_eq_false, ↓reduceIte] at h1 h2
      cases hz1 : decodeZ p ((b1.drop p.lambdaBytes).take p.zBytes) with
      | none => simp [hz1] at h1
      | some z1 =>
        cases hh1 : decodeHint p.omega p.k (b1.drop (p.lambdaBytes + p.zBytes)) with
        | none => simp [hz1, hh1] at h1
        | some hint1 =>
          cases hz2 : decodeZ p ((b2.drop p.lambdaBytes).take p.zBytes) with
          | none => simp [hz2] at h2
          | some z2 =>
            cases hh2 : decodeHint p.omega p.k (b2.drop (p.lambdaBytes + p.zBytes)) with
            | none => simp [hz2, hh2] at h2
            | some hint2 =>
              simp only [hz1, hh1] at h1
              simp only [hz2, hh2] at h2
              split at h1
              · cases h1
              · split at h2
                · cases h2
                · have hsEq : Signature.mk (b1.take p.lambdaBytes) z1 hint1 =
                              Signature.mk (b2.take p.lambdaBytes) z2 hint2 :=
                    Option.some.inj (h1.trans h2.symm)
                  have hct : b1.take p.lambdaBytes = b2.take p.lambdaBytes :=
                    congrArg Signature.cTilde hsEq
                  have hzVal : z1 = z2 := congrArg Signature.z hsEq
                  have hhVal : hint1 = hint2 := congrArg Signature.h hsEq
                  subst hzVal
                  subst hhVal
                  have hzEq : (b1.drop p.lambdaBytes).take p.zBytes =
                              (b2.drop p.lambdaBytes).take p.zBytes :=
                    decode_z_strict p hp _ _ z1 hz1 hz2
                  have hhEq : b1.drop (p.lambdaBytes + p.zBytes) =
                              b2.drop (p.lambdaBytes + p.zBytes) :=
                    decode_hint_strict p.omega p.k _ _ hint1 hh1 hh2
                  have hdrop1 : b1.drop p.lambdaBytes =
                      (b1.drop p.lambdaBytes).take p.zBytes ++ b1.drop (p.lambdaBytes + p.zBytes) := by
                    rw [← List.drop_drop, List.take_append_drop]
                  have hdrop2 : b2.drop p.lambdaBytes =
                      (b2.drop p.lambdaBytes).take p.zBytes ++ b2.drop (p.lambdaBytes + p.zBytes) := by
                    rw [← List.drop_drop, List.take_append_drop]
                  rw [← List.take_append_drop p.lambdaBytes b1,
                      ← List.take_append_drop p.lambdaBytes b2,
                      hdrop1, hdrop2, hct, hzEq, hhEq]
    · simp [hl2] at h2
  · simp [hl1] at h1

/-! ## Section 6: Public Key Decoding Strictness (decode_pk_strict) -/

/-- Decoded ML-DSA public key (rho || t1, matching VerifyingKey::decode). -/
structure PublicKey (p : ParamSet) where
  rho : List UInt8
  t1 : List (List Nat)
  deriving DecidableEq, Repr

/-- Decode 4 10-bit t1 coefficients from 5 bytes (ml-dsa/src/encode.rs:274-295). -/
def decodeT1Chunk (chunk : List UInt8) : List Nat :=
  let (c0, c1, c2, c3) := unpack4 T1_BITS (bytesToNatLE chunk)
  [c0, c1, c2, c3]

/-- Encode 4 10-bit t1 coefficients (< 1024) into 5 bytes. -/
def encodeT1Chunk (coeffs : List Nat) : Option (List UInt8) :=
  match coeffs with
  | [c0, c1, c2, c3] =>
    if decide (c0 < 1024) && decide (c1 < 1024) &&
       decide (c2 < 1024) && decide (c3 < 1024) then
      some (natToBytesLE 5 (pack4 T1_BITS c0 c1 c2 c3))
    else none
  | _ => none

/-- Decode one t1 polynomial (320 bytes -> 256 10-bit coefficients). -/
def decodeT1Poly (bytes : List UInt8) : Option (List Nat) :=
  if bytes.length != T1_POLY_BYTES then none
  else some ((splitChunks GROUPS 5 bytes).flatMap decodeT1Chunk)

/-- Encode one t1 polynomial (256 10-bit coefficients -> 320 bytes). -/
def tryEncodeT1Poly (poly : List Nat) : Option (List UInt8) :=
  if poly.length != N then none
  else
    let rec go : List (List Nat) → Option (List UInt8)
      | [] => some []
      | c :: cs =>
        match encodeT1Chunk c, go cs with
        | some bs, some rest => some (bs ++ rest)
        | _, _ => none
    go (splitChunks GROUPS 4 poly)

/-- Decode t1 vector (k * 320 bytes -> k polynomials). -/
def decodeT1 (k : Nat) (bytes : List UInt8) : Option (List (List Nat)) :=
  if bytes.length != k * T1_POLY_BYTES then none
  else
    let rec go : List (List UInt8) → Option (List (List Nat))
      | [] => some []
      | pb :: pbs =>
        match decodeT1Poly pb, go pbs with
        | some poly, some rest => some (poly :: rest)
        | _, _ => none
    go (splitChunks k T1_POLY_BYTES bytes)

/-- Encode t1 vector (k polynomials -> k * 320 bytes). -/
def tryEncodeT1 (k : Nat) (t1 : List (List Nat)) : Option (List UInt8) :=
  if t1.length != k then none
  else
    let rec go : List (List Nat) → Option (List UInt8)
      | [] => some []
      | poly :: polys =>
        match tryEncodeT1Poly poly, go polys with
        | some bs, some rest => some (bs ++ rest)
        | _, _ => none
    go t1

/-- Exact model of VerifyingKey::decode (pkDecode: rho || t1). -/
def decodePk (p : ParamSet) (bytes : List UInt8) : Option (PublicKey p) :=
  if bytes.length != p.pkBytes then none
  else
    let rho := bytes.take RHO_BYTES
    let t1Bytes := bytes.drop RHO_BYTES
    match decodeT1 p.k t1Bytes with
    | some t1 => some { rho := rho, t1 := t1 }
    | none => none

/-- Exact model of VerifyingKey::encode (pkEncode: rho || t1). -/
def tryEncodePk (p : ParamSet) (pk : PublicKey p) : Option (List UInt8) :=
  if pk.rho.length != RHO_BYTES then none
  else
    match tryEncodeT1 p.k pk.t1 with
    | some t1Bytes => some (pk.rho ++ t1Bytes)
    | none => none

theorem encodeT1Chunk_decodeT1Chunk (chunk : List UInt8) (hlen : chunk.length = 5) :
    encodeT1Chunk (decodeT1Chunk chunk) = some chunk := by
  unfold decodeT1Chunk encodeT1Chunk unpack4
  dsimp only
  have h10 : 2 ^ T1_BITS = 1024 := by decide
  have h0 : bytesToNatLE chunk % 2 ^ T1_BITS < 1024 := by rw [h10]; exact Nat.mod_lt _ (by decide)
  have h1 : (bytesToNatLE chunk / 2 ^ T1_BITS) % 2 ^ T1_BITS < 1024 := by rw [h10]; exact Nat.mod_lt _ (by decide)
  have h2 : (bytesToNatLE chunk / (2 ^ T1_BITS * 2 ^ T1_BITS)) % 2 ^ T1_BITS < 1024 := by
    rw [h10]; exact Nat.mod_lt _ (by decide)
  have h3 : (bytesToNatLE chunk / (2 ^ T1_BITS * 2 ^ T1_BITS * 2 ^ T1_BITS)) % 2 ^ T1_BITS < 1024 := by
    rw [h10]; exact Nat.mod_lt _ (by decide)
  simp only [decide_eq_true h0, decide_eq_true h1, decide_eq_true h2, decide_eq_true h3,
    Bool.and_self, ↓reduceIte]
  have hwlt : bytesToNatLE chunk < (2 ^ T1_BITS) ^ 4 := by
    have hpow : (2 ^ T1_BITS) ^ 4 = 256 ^ 5 := by decide
    rw [hpow, ← hlen]
    exact bytesToNatLE_lt chunk
  have hpu := pack4_unpack4 T1_BITS (bytesToNatLE chunk) hwlt
  dsimp only [unpack4] at hpu
  rw [hpu, ← hlen, natToBytesLE_bytesToNatLE]

theorem decodeT1Chunk_encodeT1Chunk (coeffs : List Nat) (bs : List UInt8)
    (h : encodeT1Chunk coeffs = some bs) :
    bs.length = 5 ∧ decodeT1Chunk bs = coeffs := by
  unfold encodeT1Chunk at h
  split at h
  · rename_i c0 c1 c2 c3
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have h10 : 2 ^ T1_BITS = 1024 := by decide
      have e0 : c0 < 2 ^ T1_BITS := by rw [h10]; exact hcond.1.1.1
      have e1 : c1 < 2 ^ T1_BITS := by rw [h10]; exact hcond.1.1.2
      have e2 : c2 < 2 ^ T1_BITS := by rw [h10]; exact hcond.1.2
      have e3 : c3 < 2 ^ T1_BITS := by rw [h10]; exact hcond.2
      have hwlt : pack4 T1_BITS c0 c1 c2 c3 < 256 ^ 5 := by
        have hpow : (2 ^ T1_BITS) ^ 4 = 256 ^ 5 := by decide
        rw [← hpow]
        exact pack4_lt T1_BITS c0 c1 c2 c3 e0 e1 e2 e3
      refine ⟨natToBytesLE_length 5 _, ?_⟩
      unfold decodeT1Chunk
      rw [bytesToNatLE_natToBytesLE 5 _ hwlt, unpack4_pack4 T1_BITS c0 c1 c2 c3 e0 e1 e2 e3]
    · cases h
  · cases h

theorem tryEncodeT1Poly_go_decode (chunks : List (List UInt8))
    (hmem : ∀ c ∈ chunks, c.length = 5) :
    tryEncodeT1Poly.go (chunks.map decodeT1Chunk) = some chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    have hc := hmem c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x.length = 5 := fun x hx => hmem x (List.mem_cons_of_mem c hx)
    simp only [List.map_cons, List.flatten_cons, tryEncodeT1Poly.go,
      encodeT1Chunk_decodeT1Chunk c hc, ih hcs]

theorem tryEncodeT1Poly_decodeT1Poly (bytes : List UInt8) (poly : List Nat)
    (h : decodeT1Poly bytes = some poly) :
    tryEncodeT1Poly poly = some bytes := by
  unfold decodeT1Poly at h
  by_cases hlen : bytes.length = T1_POLY_BYTES
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    let chunks := splitChunks GROUPS 5 bytes
    have hclen : chunks.length = GROUPS := splitChunks_length GROUPS 5 bytes
    have hcmem : ∀ c ∈ chunks, c.length = 5 :=
      splitChunks_mem_length GROUPS 5 bytes (by simpa [GROUPS, T1_POLY_BYTES] using hlen)
    have hpolyLen : (chunks.flatMap decodeT1Chunk).length = N := by
      rw [flatMap_eq_flatten_map, flatten_length_uniform (chunks.map decodeT1Chunk) 4]
      · simp [hclen, GROUPS, N]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        simp [decodeT1Chunk]
    unfold tryEncodeT1Poly
    change (if (chunks.flatMap decodeT1Chunk).length != N then none
            else tryEncodeT1Poly.go (splitChunks GROUPS 4 (chunks.flatMap decodeT1Chunk))) = some bytes
    simp only [bne_iff_ne, ne_eq, hpolyLen, not_true_eq_false, ↓reduceIte]
    have hsplit : splitChunks GROUPS 4 (chunks.flatMap decodeT1Chunk) =
                  chunks.map decodeT1Chunk := by
      rw [flatMap_eq_flatten_map]
      apply splitChunks_flatten GROUPS 4 (chunks.map decodeT1Chunk)
      · simp [hclen]
      · intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        simp [decodeT1Chunk]
    rw [hsplit, tryEncodeT1Poly_go_decode chunks hcmem,
        flatten_splitChunks GROUPS 5 bytes (by simpa [GROUPS, T1_POLY_BYTES] using hlen)]
  · simp [hlen] at h

theorem decodeT1Poly_tryEncodeT1Poly_go (chunks : List (List Nat)) (bs : List UInt8)
    (h : tryEncodeT1Poly.go chunks = some bs) :
    bs.length = chunks.length * 5 ∧
    (splitChunks chunks.length 5 bs).flatMap decodeT1Chunk = chunks.flatten := by
  induction chunks generalizing bs with
  | nil =>
    simp [tryEncodeT1Poly.go] at h; subst h; simp [splitChunks]
  | cons c cs ih =>
    simp only [tryEncodeT1Poly.go] at h
    cases hc : encodeT1Chunk c with
    | none => simp [hc] at h
    | some b =>
      cases hcs : tryEncodeT1Poly.go cs with
      | none => simp [hc, hcs] at h
      | some rest =>
        simp only [hc, hcs, Option.some.injEq] at h
        subst h
        obtain ⟨hblen, hbdec⟩ := decodeT1Chunk_encodeT1Chunk c b hc
        obtain ⟨hrlen, hrdec⟩ := ih rest hcs
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_cons, hblen, hrlen, Nat.succ_mul]
          omega
        · simp only [List.length_cons, splitChunks, List.take_left' hblen, List.drop_left' hblen,
            List.flatMap_cons, List.flatten_cons, hbdec, hrdec]

theorem decodeT1Poly_tryEncodeT1Poly (poly : List Nat) (bytes : List UInt8)
    (h : tryEncodeT1Poly poly = some bytes) :
    decodeT1Poly bytes = some poly := by
  unfold tryEncodeT1Poly at h
  by_cases hlen : poly.length = N
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    obtain ⟨hblen, hdec⟩ := decodeT1Poly_tryEncodeT1Poly_go (splitChunks GROUPS 4 poly) bytes h
    have hsl : (splitChunks GROUPS 4 poly).length = GROUPS := splitChunks_length GROUPS 4 poly
    rw [hsl] at hblen hdec
    have hflat : (splitChunks GROUPS 4 poly).flatten = poly :=
      flatten_splitChunks GROUPS 4 poly (by simpa [GROUPS, N] using hlen)
    unfold decodeT1Poly
    have htb : bytes.length = T1_POLY_BYTES := by simpa [GROUPS, T1_POLY_BYTES] using hblen
    simp only [bne_iff_ne, ne_eq, htb, not_true_eq_false, ↓reduceIte, hdec, hflat]
  · simp [hlen] at h

theorem tryEncodeT1_go_decodeT1_go (polyChunks : List (List UInt8)) (t1 : List (List Nat))
    (h : decodeT1.go polyChunks = some t1) :
    tryEncodeT1.go t1 = some polyChunks.flatten := by
  induction polyChunks generalizing t1 with
  | nil => simp [decodeT1.go] at h; subst h; rfl
  | cons pb pbs ih =>
    simp only [decodeT1.go] at h
    cases hpb : decodeT1Poly pb with
    | none => simp [hpb] at h
    | some poly =>
      cases hpbs : decodeT1.go pbs with
      | none => simp [hpb, hpbs] at h
      | some rest =>
        simp only [hpb, hpbs, Option.some.injEq] at h
        subst h
        simp only [tryEncodeT1.go, tryEncodeT1Poly_decodeT1Poly pb poly hpb, ih rest hpbs,
          List.flatten_cons]

theorem decodeT1_go_length (polyChunks : List (List UInt8)) (t1 : List (List Nat))
    (h : decodeT1.go polyChunks = some t1) : t1.length = polyChunks.length := by
  induction polyChunks generalizing t1 with
  | nil => simp [decodeT1.go] at h; subst h; rfl
  | cons pb pbs ih =>
    simp only [decodeT1.go] at h
    cases hpb : decodeT1Poly pb <;> cases hpbs : decodeT1.go pbs <;> simp_all
    subst h; simp [ih]

theorem tryEncodeT1_decodeT1 (k : Nat) (bytes : List UInt8) (t1 : List (List Nat))
    (h : decodeT1 k bytes = some t1) :
    tryEncodeT1 k t1 = some bytes := by
  unfold decodeT1 at h
  by_cases hlen : bytes.length = k * T1_POLY_BYTES
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    have htlen : t1.length = k := by rw [decodeT1_go_length _ t1 h, splitChunks_length]
    unfold tryEncodeT1
    simp only [bne_iff_ne, ne_eq, htlen, not_true_eq_false, ↓reduceIte]
    rw [tryEncodeT1_go_decodeT1_go _ t1 h, flatten_splitChunks k T1_POLY_BYTES bytes hlen]
  · simp [hlen] at h

theorem decodeT1_go_tryEncodeT1_go (t1 : List (List Nat)) (bytes : List UInt8)
    (h : tryEncodeT1.go t1 = some bytes) :
    bytes.length = t1.length * T1_POLY_BYTES ∧
    decodeT1.go (splitChunks t1.length T1_POLY_BYTES bytes) = some t1 := by
  induction t1 generalizing bytes with
  | nil => simp [tryEncodeT1.go] at h; subst h; simp [splitChunks, decodeT1.go]
  | cons poly polys ih =>
    simp only [tryEncodeT1.go] at h
    cases h1 : tryEncodeT1Poly poly with
    | none => simp [h1] at h
    | some bs =>
      cases h2 : tryEncodeT1.go polys with
      | none => simp [h1, h2] at h
      | some rest =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hdec1 := decodeT1Poly_tryEncodeT1Poly poly bs h1
        have hbsLen : bs.length = T1_POLY_BYTES := by
          unfold decodeT1Poly at hdec1
          by_cases hl : bs.length = T1_POLY_BYTES
          · exact hl
          · simp [hl] at hdec1
        obtain ⟨hrlen, hrdec⟩ := ih rest h2
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_cons, hbsLen, hrlen, Nat.succ_mul]
          omega
        · simp only [List.length_cons, splitChunks, List.take_left' hbsLen, List.drop_left' hbsLen,
            decodeT1.go, hdec1, hrdec]

theorem decodeT1_tryEncodeT1 (k : Nat) (t1 : List (List Nat)) (bytes : List UInt8)
    (h : tryEncodeT1 k t1 = some bytes) :
    decodeT1 k bytes = some t1 := by
  unfold tryEncodeT1 at h
  by_cases hlen : t1.length = k
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    obtain ⟨hblen, hdec⟩ := decodeT1_go_tryEncodeT1_go t1 bytes h
    rw [hlen] at hblen hdec
    unfold decodeT1
    simp only [bne_iff_ne, ne_eq, hblen, not_true_eq_false, ↓reduceIte, hdec]
  · simp [hlen] at h

theorem tryEncodePk_decodePk (p : ParamSet) (bytes : List UInt8) (pk : PublicKey p)
    (h : decodePk p bytes = some pk) :
    tryEncodePk p pk = some bytes := by
  unfold decodePk at h
  by_cases hlen : bytes.length = p.pkBytes
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte] at h
    cases ht1 : decodeT1 p.k (bytes.drop RHO_BYTES) with
    | none => simp [ht1] at h
    | some t1 =>
      simp only [ht1, Option.some.injEq] at h
      subst h
      have hrhoLen : (bytes.take RHO_BYTES).length = RHO_BYTES := by
        simp [hlen, ParamSet.pkBytes]
      unfold tryEncodePk
      simp only [bne_iff_ne, ne_eq, hrhoLen, not_true_eq_false, ↓reduceIte]
      rw [tryEncodeT1_decodeT1 p.k (bytes.drop RHO_BYTES) t1 ht1]
      dsimp only
      rw [List.take_append_drop]
  · simp [hlen] at h

theorem decodePk_tryEncodePk (p : ParamSet) (pk : PublicKey p) (bytes : List UInt8)
    (h : tryEncodePk p pk = some bytes) :
    decodePk p bytes = some pk := by
  unfold tryEncodePk at h
  by_cases hrho : pk.rho.length = RHO_BYTES
  · simp only [bne_iff_ne, ne_eq, hrho, not_true_eq_false, ↓reduceIte] at h
    cases ht1 : tryEncodeT1 p.k pk.t1 with
    | none => simp [ht1] at h
    | some t1Bytes =>
      simp only [ht1, Option.some.injEq] at h
      subst h
      have hdec := decodeT1_tryEncodeT1 p.k pk.t1 t1Bytes ht1
      have ht1Len : t1Bytes.length = p.t1Bytes := by
        unfold decodeT1 at hdec
        by_cases hl : t1Bytes.length = p.k * T1_POLY_BYTES
        · exact hl
        · simp [hl] at hdec
      have htot : (pk.rho ++ t1Bytes).length = p.pkBytes := by
        simp [ParamSet.pkBytes, hrho, ht1Len]
      unfold decodePk
      simp only [bne_iff_ne, ne_eq, htot, not_true_eq_false, ↓reduceIte,
        List.take_left' hrho, List.drop_left' hrho, hdec]
  · simp [hrho] at h

theorem decodeT1_go_isSome_of_mem_length (polyChunks : List (List UInt8))
    (hmem : ∀ pb ∈ polyChunks, pb.length = T1_POLY_BYTES) :
    (decodeT1.go polyChunks).isSome = true := by
  induction polyChunks with
  | nil => rfl
  | cons pb pbs ih =>
    have hpb : pb.length = T1_POLY_BYTES := hmem pb (List.mem_cons_self ..)
    have hpbs : ∀ x ∈ pbs, x.length = T1_POLY_BYTES := fun x hx => hmem x (List.mem_cons_of_mem pb hx)
    have hdec : decodeT1Poly pb = some ((splitChunks GROUPS 5 pb).flatMap decodeT1Chunk) := by
      simp [decodeT1Poly, hpb]
    have hih := ih hpbs
    cases hrest : decodeT1.go pbs with
    | none => rw [hrest] at hih; cases hih
    | some rest => simp [decodeT1.go, hdec, hrest]

/-- decodePk accepts a byte list iff its length equals p.pkBytes (32 + 320 * k). -/
theorem decodePk_accepts_iff (p : ParamSet) (bytes : List UInt8) :
    (decodePk p bytes).isSome ↔ bytes.length = p.pkBytes := by
  unfold decodePk
  by_cases hlen : bytes.length = p.pkBytes
  · simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte, iff_true]
    have ht1Len : (bytes.drop RHO_BYTES).length = p.k * T1_POLY_BYTES := by
      simp [hlen, ParamSet.pkBytes, ParamSet.t1Bytes]
    have hsome : (decodeT1 p.k (bytes.drop RHO_BYTES)).isSome = true := by
      unfold decodeT1
      simp only [bne_iff_ne, ne_eq, ht1Len, not_true_eq_false, ↓reduceIte]
      exact decodeT1_go_isSome_of_mem_length _
        (splitChunks_mem_length p.k T1_POLY_BYTES (bytes.drop RHO_BYTES) ht1Len)
    cases h : decodeT1 p.k (bytes.drop RHO_BYTES) with
    | none => rw [h] at hsome; cases hsome
    | some _ => rfl
  · simp [hlen]

/-- Strict canonical public key decoding (decode_pk_strict):
    decodePk is bijective on exact-length byte encodings (p.pkBytes) and strictly injective. -/
theorem decode_pk_strict (p : ParamSet) (b1 b2 : List UInt8) (pk : PublicKey p)
    (h1 : decodePk p b1 = some pk) (h2 : decodePk p b2 = some pk) :
    b1 = b2 := by
  have e1 := tryEncodePk_decodePk p b1 pk h1
  have e2 := tryEncodePk_decodePk p b2 pk h2
  rw [e1] at e2
  exact Option.some.inj e2

/-! ## Section 7: Parameter-Set Specializations & Non-Vacuity Witnesses -/

theorem decode_sig_strict_mldsa44 (b1 b2 : List UInt8) (s : Signature mlDsa44)
    (h1 : decodeSig mlDsa44 b1 = some s) (h2 : decodeSig mlDsa44 b2 = some s) : b1 = b2 :=
  decode_sig_strict mlDsa44 mlDsa44_valid b1 b2 s h1 h2

theorem decode_sig_strict_mldsa65 (b1 b2 : List UInt8) (s : Signature mlDsa65)
    (h1 : decodeSig mlDsa65 b1 = some s) (h2 : decodeSig mlDsa65 b2 = some s) : b1 = b2 :=
  decode_sig_strict mlDsa65 mlDsa65_valid b1 b2 s h1 h2

theorem decode_sig_strict_mldsa87 (b1 b2 : List UInt8) (s : Signature mlDsa87)
    (h1 : decodeSig mlDsa87 b1 = some s) (h2 : decodeSig mlDsa87 b2 = some s) : b1 = b2 :=
  decode_sig_strict mlDsa87 mlDsa87_valid b1 b2 s h1 h2

theorem decode_z_strict_all_params :
    (∀ b1 b2 z, decodeZ mlDsa44 b1 = some z → decodeZ mlDsa44 b2 = some z → b1 = b2) ∧
    (∀ b1 b2 z, decodeZ mlDsa65 b1 = some z → decodeZ mlDsa65 b2 = some z → b1 = b2) ∧
    (∀ b1 b2 z, decodeZ mlDsa87 b1 = some z → decodeZ mlDsa87 b2 = some z → b1 = b2) :=
  ⟨decode_z_strict mlDsa44 mlDsa44_valid,
   decode_z_strict mlDsa65 mlDsa65_valid,
   decode_z_strict mlDsa87 mlDsa87_valid⟩

/-- Non-vacuity witness for decodeHint: valid canonical encoding is accepted,
    while non-zero trailing padding, unsorted/duplicate indices, and cut > omega are rejected. -/
theorem decode_hint_nonvacuity_witness :
    (decodeHint 4 2 [5, 9, 0, 0, 2, 2]).isSome = true ∧
    (decodeHint 4 2 [5, 9, 1, 0, 2, 2]).isSome = false ∧
    (decodeHint 4 2 [9, 5, 0, 0, 2, 2]).isSome = false ∧
    (decodeHint 4 2 [5, 5, 0, 0, 2, 2]).isSome = false ∧
    (decodeHint 4 2 [0, 0, 0, 0, 5, 5]).isSome = false := by
  decide

/-- Non-vacuity witness for decodeZChunk / encodeZChunk on ML-DSA-44 and ML-DSA-65/87. -/
theorem decode_z_chunk_nonvacuity_witness :
    encodeZChunk mlDsa44 (decodeZChunk mlDsa44 [1, 2, 3, 4, 5, 6, 7, 8, 9]) =
      some [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    encodeZChunk mlDsa65 (decodeZChunk mlDsa65 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) =
      some [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ∧
    encodeZChunk mlDsa44 [mlDsa44.gamma1 + 1, 0, 0, 0] = none := by
  decide

end MlDsaGateA.DecodeStrict
