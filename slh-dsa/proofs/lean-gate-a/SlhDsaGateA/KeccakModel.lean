import SlhDsaGateA.BatchViews

/-!
# SLH-DSA Gate A — Word-Level Keccak Sponge, FIPS 205 Addresses, and Batch Primitives

Exact formalization of the byte/word conversions, 32-byte FIPS 205 addresses,
`base_2b`, `split_digest`, WOTS+ digit encoding, Keccak-f[1600] SHAKE256 sponge
with rate 17 words (136 bytes), single-block `parFirstBlock`, iterated WOTS+
`parFirstBlockIter` (including the `word[3] + (1 <<< 56)` address-increment bit trick),
and multi-block `lockstepT` matching `slh-dsa/src/batch_verify.rs`.
-/

namespace SlhDsaGateA

theorem flatten_length_of_eq (size : Nat) (chunks : List Bytes)
    (hall : ∀ c ∈ chunks, c.length = size) :
    chunks.flatten.length = chunks.length * size := by
  induction chunks with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hall hd (List.mem_cons_self ..), ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    omega


/-! ## Little-Endian Word ↔ Byte Bijection (Recursive Base-256) -/

def toLEBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, v => UInt8.ofNat (v % 256) :: toLEBytes k (v / 256)

def fromLEBytes : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * fromLEBytes bs

theorem toLEBytes_length (k v : Nat) : (toLEBytes k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [toLEBytes, ih]

theorem fromLEBytes_toLEBytes (k v : Nat) : fromLEBytes (toLEBytes k v) = v % 256 ^ k := by
  induction k generalizing v with
  | zero => simp [toLEBytes, fromLEBytes, Nat.mod_one]
  | succ k ih =>
    simp only [toLEBytes, fromLEBytes, UInt8.toNat_ofNat', Nat.mod_mod, ih]
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hdiv := Nat.div_add_mod v 256
    have hlt : v % 256 < 256 := Nat.mod_lt v (by decide)
    have hmod_le : v / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h1 : v % 256 + 256 * (v / 256 % 256 ^ k) < 256 * 256 ^ k := by
      have : 256 * (v / 256 % 256 ^ k) + 256 ≤ 256 * 256 ^ k := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 hmod_le
      omega
    have h2 : v % (256 * 256 ^ k) = (v % 256 + 256 * (v / 256)) % (256 * 256 ^ k) := by
      rw [Nat.add_comm, hdiv]
    rw [h2]
    have h3 : (v % 256 + 256 * (v / 256)) =
        (v % 256 + 256 * (v / 256 % 256 ^ k)) + 256 * 256 ^ k * (v / 256 / 256 ^ k) := by
      have hd := Nat.div_add_mod (v / 256) (256 ^ k)
      have : 256 * (v / 256) = 256 * (256 ^ k * (v / 256 / 256 ^ k) + v / 256 % 256 ^ k) := by rw [hd]
      rw [this, Nat.mul_add, ← Nat.mul_assoc]; omega
    rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

theorem toLEBytes_fromLEBytes (bs : Bytes) : toLEBytes bs.length (fromLEBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, toLEBytes, fromLEBytes]
    have hblt : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * fromLEBytes rest) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hblt]
    have hdiv : (b.toNat + 256 * fromLEBytes rest) / 256 = fromLEBytes rest := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hblt, Nat.zero_add]
    rw [hmod, hdiv, ih, UInt8.ofNat_toNat]

theorem fromLEBytes_lt (bs : Bytes) : fromLEBytes bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [fromLEBytes]
  | cons b rest ih =>
    simp only [fromLEBytes, List.length_cons]
    have hblt : b.toNat < 256 := b.toNat_lt
    have hpow : 256 ^ (rest.length + 1) = 256 * 256 ^ rest.length := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have : 256 * fromLEBytes rest + 256 ≤ 256 * 256 ^ rest.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 ih
    omega

def loadWordLE (bs : Bytes) : UInt64 := UInt64.ofNat (fromLEBytes (bs.take 8))
def storeWordLE (w : UInt64) : Bytes := toLEBytes 8 w.toNat

theorem storeWordLE_length (w : UInt64) : (storeWordLE w).length = 8 := toLEBytes_length 8 w.toNat

theorem loadWordLE_storeWordLE (w : UInt64) : loadWordLE (storeWordLE w) = w := by
  unfold loadWordLE storeWordLE
  have ht : (toLEBytes 8 w.toNat).take 8 = toLEBytes 8 w.toNat := by
    rw [List.take_of_length_le (by rw [toLEBytes_length]; exact Nat.le_refl 8)]
  rw [ht, fromLEBytes_toLEBytes]
  have hpow : 256 ^ 8 = 2 ^ 64 := by decide
  rw [hpow, Nat.mod_eq_of_lt w.toNat_lt, UInt64.ofNat_toNat]

theorem storeWordLE_loadWordLE (bs : Bytes) (hlen : bs.length = 8) :
    storeWordLE (loadWordLE bs) = bs := by
  unfold storeWordLE loadWordLE
  have ht : bs.take 8 = bs := by rw [List.take_of_length_le (by omega)]
  rw [ht, UInt64.toNat_ofNat']
  have hlt : fromLEBytes bs < 2 ^ 64 := by
    have := fromLEBytes_lt bs; rw [hlen] at this; exact this
  rw [Nat.mod_eq_of_lt hlt, ← hlen, toLEBytes_fromLEBytes]

def loadWords (count : Nat) (bs : Bytes) : List UInt64 :=
  (List.range count).map fun i => loadWordLE (bs.drop (8 * i))

def storeWords (ws : List UInt64) : Bytes :=
  (ws.map storeWordLE).flatten

theorem loadWords_length (count : Nat) (bs : Bytes) : (loadWords count bs).length = count := by
  simp [loadWords]

theorem storeWords_length (ws : List UInt64) : (storeWords ws).length = ws.length * 8 := by
  unfold storeWords
  rw [flatten_length_of_eq 8 (ws.map storeWordLE), List.length_map]
  intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨w, _, rfl⟩; exact storeWordLE_length w

theorem storeWords_append (ws1 ws2 : List UInt64) :
    storeWords (ws1 ++ ws2) = storeWords ws1 ++ storeWords ws2 := by
  simp [storeWords]

theorem loadWords_storeWords (count : Nat) (ws : List UInt64) (hlen : ws.length = count) :
    loadWords count (storeWords ws) = ws := by
  apply List.ext_getElem
  · simp [loadWords_length, hlen]
  · intro i h1 h2
    simp only [loadWords, List.getElem_map, List.getElem_range]
    have hsplit : storeWords ws = storeWords (ws.take i) ++ storeWordLE (ws[i]'h2) ++ storeWords (ws.drop (i + 1)) := by
      have hw : ws = ws.take i ++ [ws[i]'h2] ++ ws.drop (i + 1) := by
        rw [List.take_append_getElem, List.take_append_drop]
      have hs := congrArg storeWords hw
      rw [storeWords_append, storeWords_append] at hs
      simpa [storeWords] using hs
    rw [hsplit]
    have hlen_take : (storeWords (ws.take i)).length = 8 * i := by
      rw [storeWords_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt h2), Nat.mul_comm]
    rw [List.append_assoc, ← hlen_take, List.drop_left]
    unfold loadWordLE
    have htake8 : (storeWordLE (ws[i]'h2) ++ storeWords (ws.drop (i + 1))).take 8 = storeWordLE (ws[i]'h2) := by
      rw [← storeWordLE_length (ws[i]'h2), List.take_left]
    rw [htake8]
    have := loadWordLE_storeWordLE (ws[i]'h2)
    unfold loadWordLE at this
    rw [List.take_of_length_le (by rw [storeWordLE_length]; exact Nat.le_refl 8)] at this
    exact this

theorem storeWords_loadWords (count : Nat) (bs : Bytes) (hlen : bs.length = count * 8) :
    storeWords (loadWords count bs) = bs := by
  induction count generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ c ih =>
    have hge8 : 8 ≤ bs.length := by rw [hlen, Nat.succ_mul]; omega
    have htake_len : (bs.take 8).length = 8 := by rw [List.length_take]; omega
    have hdrop_len : (bs.drop 8).length = c * 8 := by rw [List.length_drop, hlen, Nat.succ_mul]; omega
    have hsplit : loadWords (c + 1) bs = loadWordLE (bs.take 8) :: loadWords c (bs.drop 8) := by
      unfold loadWords
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [loadWordLE, List.take_take]
      · apply List.map_congr_left
        intro i _; simp only [Function.comp_apply, List.drop_drop]
        have : 8 + 8 * i = 8 * (i + 1) := by omega
        rw [this]
    rw [hsplit]
    unfold storeWords
    rw [List.map_cons, List.flatten_cons, storeWordLE_loadWordLE _ htake_len]
    change bs.take 8 ++ storeWords (loadWords c (bs.drop 8)) = bs
    rw [ih (bs.drop 8) hdrop_len, List.take_append_drop]

/-! ## Big-Endian Encoding & FIPS 205 32-Byte Addresses (`address.rs`) -/

def toBEBytes (k v : Nat) : Bytes := (toLEBytes k v).reverse

theorem toBEBytes_length (k v : Nat) : (toBEBytes k v).length = k := by
  simp [toBEBytes, toLEBytes_length]

def fromBEBytes (bs : Bytes) : Nat := fromLEBytes bs.reverse

structure Adrs where
  bytes : Bytes
  bytes_len : bytes.length = 32
deriving DecidableEq, Repr

namespace Adrs

def mk32 (layer tree adrsType w0 w1 w2 : Nat) : Adrs :=
  let bs := toBEBytes 4 layer ++ toBEBytes 12 tree ++ toBEBytes 4 adrsType ++
            toBEBytes 4 w0 ++ toBEBytes 4 w1 ++ toBEBytes 4 w2
  { bytes := bs
  , bytes_len := by simp [bs, toBEBytes_length] }

def wotsHash (layer tree keypair chain hash : Nat) : Adrs := mk32 layer tree 0 keypair chain hash
def wotsPk (layer tree keypair : Nat) : Adrs := mk32 layer tree 1 keypair 0 0
def hashTree (layer tree treeHeight treeIndex : Nat) : Adrs := mk32 layer tree 2 0 treeHeight treeIndex
def forsTree (tree keypair treeHeight treeIndex : Nat) : Adrs := mk32 0 tree 3 keypair treeHeight treeIndex
def forsRoots (tree keypair : Nat) : Adrs := mk32 0 tree 4 keypair 0 0

/-! ### Proof of the `batch_verify.rs` Line 519 Address-Increment Bit Trick -/

theorem wotsHash_word3_add_delta (layer tree keypair chain hash : Nat) (hhash : hash < 255) :
    let w0 := loadWords 4 (wotsHash layer tree keypair chain hash).bytes
    let w1 := loadWords 4 (wotsHash layer tree keypair chain (hash + 1)).bytes
    w0.take 3 = w1.take 3 ∧
    w0.getD 3 0 + (UInt64.ofNat 1 <<< 56) = w1.getD 3 0 := by
  have hprefix_len : (toBEBytes 4 layer ++ toBEBytes 12 tree ++ toBEBytes 4 0 ++ toBEBytes 4 keypair).length = 24 := by
    simp [toBEBytes_length]
  have hdrop_pre : ∀ h, (wotsHash layer tree keypair chain h).bytes.take 24 =
      toBEBytes 4 layer ++ toBEBytes 12 tree ++ toBEBytes 4 0 ++ toBEBytes 4 keypair := by
    intro h; unfold wotsHash mk32; dsimp only
    rw [List.append_assoc _ (toBEBytes 4 chain), ← hprefix_len, List.take_left]
  have hdrop24 : ∀ h, (wotsHash layer tree keypair chain h).bytes.drop 24 =
      toBEBytes 4 chain ++ toBEBytes 4 h := by
    intro h; unfold wotsHash mk32; dsimp only
    rw [List.append_assoc _ (toBEBytes 4 chain), ← hprefix_len, List.drop_left]
  constructor
  · apply List.ext_getElem
    · simp [loadWords_length]
    · intro i hi1 hi2
      simp only [List.length_take, loadWords_length] at hi1
      have hi3 : i < 3 := by omega
      simp only [List.getElem_take, loadWords, List.getElem_map, List.getElem_range]
      have htake8 : ∀ (bs : Bytes), bs.length = 32 → (bs.drop (8 * i)).take 8 = ((bs.take 24).drop (8 * i)).take 8 := by
        intro bs hbs
        apply List.ext_getElem
        · simp [hbs]; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
      unfold loadWordLE
      rw [htake8 _ (wotsHash layer tree keypair chain hash).bytes_len,
          htake8 _ (wotsHash layer tree keypair chain (hash + 1)).bytes_len,
          hdrop_pre hash, hdrop_pre (hash + 1)]
  · simp only [loadWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by decide : 3 < 4),
               Option.map_some, Option.getD_some]
    rw [show 8 * 3 = 24 by rfl, hdrop24 hash, hdrop24 (hash + 1)]
    unfold loadWordLE
    have ht8 : ∀ h, (toBEBytes 4 chain ++ toBEBytes 4 h).take 8 = toBEBytes 4 chain ++ toBEBytes 4 h := by
      intro h; rw [List.take_of_length_le (by simp [toBEBytes_length])]
    rw [ht8 hash, ht8 (hash + 1)]
    have hbe4 : ∀ h, h < 256 → toBEBytes 4 h = [0, 0, 0, UInt8.ofNat h] := by
      intro h hh
      unfold toBEBytes toLEBytes
      have hdiv0 : h / 256 = 0 := Nat.div_eq_of_lt hh
      have hmod : h % 256 = h := Nat.mod_eq_of_lt hh
      simp [hdiv0, hmod]; rfl
    rw [hbe4 hash (by omega), hbe4 (hash + 1) (by omega)]
    have hcat : ∀ b : UInt8, fromLEBytes (toBEBytes 4 chain ++ [0, 0, 0, b]) =
        fromLEBytes (toBEBytes 4 chain) + 2 ^ 56 * b.toNat := by
      intro b
      have hfl : ∀ (xs ys : Bytes), fromLEBytes (xs ++ ys) = fromLEBytes xs + 256 ^ xs.length * fromLEBytes ys := by
        intro xs ys; induction xs with
        | nil => simp [fromLEBytes]
        | cons x rest ih =>
          simp only [List.cons_append, fromLEBytes, List.length_cons, ih, Nat.mul_add]
          have hpow : 256 ^ (rest.length + 1) = 256 * 256 ^ rest.length := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_assoc]; omega
      rw [hfl, toBEBytes_length]
      have htail : fromLEBytes [0, 0, 0, b] = 256 ^ 3 * b.toNat := by
        simp only [fromLEBytes, UInt8.toNat_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [htail, ← Nat.mul_assoc]
    rw [hcat (UInt8.ofNat hash), hcat (UInt8.ofNat (hash + 1))]
    have hlt_c : fromLEBytes (toBEBytes 4 chain) < 2 ^ 32 := by
      have := fromLEBytes_lt (toBEBytes 4 chain); rw [toBEBytes_length] at this; exact this
    have hb1 : (UInt8.ofNat hash).toNat = hash := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hb2 : (UInt8.ofNat (hash + 1)).toNat = hash + 1 := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [hb1, hb2]
    have hsh : (UInt64.ofNat 1 <<< 56).toNat = 2 ^ 56 := by simp
    have h2_64 : (2 ^ 64 : Nat) = 2 ^ 56 * 256 := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add]
    have h32_lt_56 : (2 ^ 32 : Nat) < 2 ^ 56 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hbound2 : fromLEBytes (toBEBytes 4 chain) + 2 ^ 56 * (hash + 1) < 2 ^ 64 := by
      have h1 : fromLEBytes (toBEBytes 4 chain) < 2 ^ 56 := Nat.lt_trans hlt_c h32_lt_56
      have h2 : 2 ^ 56 * (hash + 1) ≤ 2 ^ 56 * 255 := Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 ^ 56 + 2 ^ 56 * 255 = 2 ^ 56 * 256 := by
        rw [Nat.mul_succ, Nat.add_comm]
      rw [h2_64, ← h3]
      exact Nat.add_lt_add_of_lt_of_le h1 h2
    have hbound1 : fromLEBytes (toBEBytes 4 chain) + 2 ^ 56 * hash < 2 ^ 64 := by
      have h1 : 2 ^ 56 * hash ≤ 2 ^ 56 * (hash + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 _) hbound2
    have hu64_ext : ∀ a b : UInt64, a.toNat = b.toNat → a = b := by
      intro a b hab
      cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq hab
    apply hu64_ext
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', hsh,
        Nat.mod_eq_of_lt hbound1, Nat.mod_eq_of_lt hbound2]
    have hsum : fromLEBytes (toBEBytes 4 chain) + 2 ^ 56 * hash + 2 ^ 56 =
        fromLEBytes (toBEBytes 4 chain) + 2 ^ 56 * (hash + 1) := by
      rw [Nat.mul_succ]; omega
    rw [hsum, Nat.mod_eq_of_lt hbound2]

end Adrs

/-! ## `base_2b`, `split_digest`, and WOTS+ Base-16 Digits -/

def base2b (bs : Bytes) (b outLen : Nat) : List Nat :=
  let mask := (1 <<< b) - 1
  let rec go (idx bits total : Nat) (rem : Nat) (acc : List Nat) : List Nat :=
    match rem with
    | 0 => acc.reverse
    | r + 1 =>
      let rec fill (i bi tot fuel : Nat) : Nat × Nat × Nat :=
        match fuel with
        | 0 => (i, bi, tot)
        | f + 1 =>
          if bi < b then
            let byte := (bs.getD i 0).toNat
            fill (i + 1) (bi + 8) ((tot <<< 8) + byte) f
          else (i, bi, tot)
      let (i', bi', tot') := fill idx bits total b
      let bi'' := bi' - b
      let digit := (tot' >>> bi'') &&& mask
      go i' bi'' tot' r (digit :: acc)
  go 0 0 0 outLen []

def splitDigest (p : Params) (digest : Bytes) : Bytes × Nat × Nat :=
  let md := digest.take p.mdBytes
  let rest := digest.drop p.mdBytes
  let treeRaw := fromBEBytes (rest.take p.treeBytes)
  let leafRaw := fromBEBytes ((rest.drop p.treeBytes).take p.leafBytes)
  let treeBits := p.h - p.hp
  let idxTree := treeRaw % (1 <<< treeBits)
  let idxLeaf := leafRaw % (1 <<< p.hp)
  (md, idxTree, idxLeaf)

def wotsDigitsSingle (p : Params) (msg : Bytes) : List Nat :=
  let msgDigits := (List.range p.n).flatMap fun i =>
    let b := (msg.getD i 0).toNat
    [b / 16, b % 16]
  let csum := msgDigits.foldl (fun acc d => acc + (15 - d)) 0
  let csumDigits := [(csum / 256) % 16, (csum / 16) % 16, csum % 16]
  msgDigits ++ csumDigits

def wotsDigitsBatch (p : Params) (msgW : List UInt64) : List Nat :=
  wotsDigitsSingle p (storeWords msgW)

theorem wotsDigitsBatch_eq_single (p : Params) (hv : p.Valid) (msg : Bytes) (hmsg : msg.length = p.n) :
    wotsDigitsBatch p (loadWords p.wordCount msg) = wotsDigitsSingle p msg := by
  unfold wotsDigitsBatch
  rw [storeWords_loadWords p.wordCount msg (by rw [hmsg, hv.wordCount_mul_eight])]

theorem wotsDigitsSingle_length (p : Params) (hv : p.Valid) (msg : Bytes) :
    (wotsDigitsSingle p msg).length = p.wotsLen := by
  unfold wotsDigitsSingle Params.wotsLen Params.len1 Params.len2
  rw [List.length_append, List.length_flatMap]
  have hmap : ((List.range p.n).map fun i =>
      ([(msg.getD i 0).toNat / 16, (msg.getD i 0).toNat % 16]).length).sum = 2 * p.n := by
    have hgen : ∀ k, ((List.range k).map fun _ => 2).sum = 2 * k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega
    simpa using hgen p.n
  rw [hmap, hv.lgW_eq]
  simp; omega

theorem wotsDigitsSingle_lt16 (p : Params) (msg : Bytes) (d : Nat)
    (hd : d ∈ wotsDigitsSingle p msg) : d < 16 := by
  unfold wotsDigitsSingle at hd
  rw [List.mem_append] at hd
  rcases hd with hm | hc
  · rw [List.mem_flatMap] at hm
    rcases hm with ⟨i, _, hi⟩
    have hlt := (msg.getD i 0).toNat_lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)

/-! ## Word-Level Keccak-f[1600] SHAKE256 Sponge (Rate = 17 Words = 136 Bytes) -/

def KECCAK_RATE : Nat := 17
abbrev State1600 := Fin 25 → UInt64

def zeroState : State1600 := fun _ => 0

def xorWord (st : State1600) (pos : Nat) (w : UInt64) : State1600 :=
  fun i => if i.val = pos then st i ^^^ w else st i

def absorbWords (f1600 : State1600 → State1600) (st : State1600) (pos : Nat) (ws : List UInt64) :
    State1600 × Nat :=
  ws.foldl (fun (acc : State1600 × Nat) w =>
    let (s, idx) := acc
    let s1 := xorWord s idx w
    let idx1 := idx + 1
    if idx1 == KECCAK_RATE then (f1600 s1, 0) else (s1, idx1)) (st, pos)

def finishSponge (f1600 : State1600 → State1600) (outW : Nat) (st : State1600) (pos : Nat) :
    List UInt64 :=
  let s1 := xorWord st pos (UInt64.ofNat 0x1f)
  let s2 := xorWord s1 (KECCAK_RATE - 1) (UInt64.ofNat 0x80 <<< 56)
  let s3 := f1600 s2
  (List.range outW).map fun i => if h : i < 25 then s3 ⟨i, h⟩ else 0

def shakeSpongeWords (f1600 : State1600 → State1600) (outW : Nat) (ws : List UInt64) :
    List UInt64 :=
  let (st, pos) := absorbWords f1600 zeroState 0 ws
  finishSponge f1600 outW st pos

theorem finishSponge_length (f1600 : State1600 → State1600) (outW : Nat) (st : State1600) (pos : Nat) :
    (finishSponge f1600 outW st pos).length = outW := by
  simp [finishSponge]

theorem shakeSpongeWords_length (f1600 : State1600 → State1600) (outW : Nat) (ws : List UInt64) :
    (shakeSpongeWords f1600 outW ws).length = outW := finishSponge_length ..

def firstBlockState (words : List UInt64) : Fin KECCAK_RATE → UInt64 := fun i =>
  let base := words.getD i.val 0
  let p1 := if i.val = words.length then base ^^^ UInt64.ofNat 0x1f else base
  if i.val = KECCAK_RATE - 1 then p1 ^^^ (UInt64.ofNat 0x80 <<< 56) else p1

def blockToState (blk : Fin KECCAK_RATE → UInt64) : State1600 := fun i =>
  if h : i.val < KECCAK_RATE then blk ⟨i.val, h⟩ else 0

def evalFirstBlock (f1600 : State1600 → State1600) (outW : Nat) (blk : Fin KECCAK_RATE → UInt64) :
    List UInt64 :=
  let st := f1600 (blockToState blk)
  (List.range outW).map fun i => if h : i < 25 then st ⟨i, h⟩ else 0

theorem evalFirstBlock_length (f1600 : State1600 → State1600) (outW : Nat)
    (blk : Fin KECCAK_RATE → UInt64) :
    (evalFirstBlock f1600 outW blk).length = outW := by
  simp [evalFirstBlock]

theorem evalFirstBlock_eq_shakeSpongeWords (f1600 : State1600 → State1600) (outW : Nat)
    (ws : List UInt64) (hlen : ws.length < KECCAK_RATE) :
    evalFirstBlock f1600 outW (firstBlockState ws) = shakeSpongeWords f1600 outW ws := by
  have habs : ∀ (xs : List UInt64), xs.length < KECCAK_RATE →
      absorbWords f1600 zeroState 0 xs =
        (fun i => if i.val < xs.length then xs.getD i.val 0 else 0, xs.length) := by
    intro xs hxs
    have hgen : ∀ (k : Nat), k ≤ xs.length →
        absorbWords f1600 zeroState 0 (xs.take k) =
          (fun i => if i.val < k then xs.getD i.val 0 else 0, k) := by
      intro k hk
      induction k with
      | zero => simp [absorbWords]; rfl
      | succ j ih =>
        have hjlt : j < xs.length := by omega
        have htake : xs.take (j + 1) = xs.take j ++ [xs[j]'hjlt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjlt]; rfl
        unfold absorbWords
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (let (s, idx) := absorbWords f1600 zeroState 0 (xs.take j)
                let s1 := xorWord s idx (xs[j]'hjlt)
                if (idx + 1 == KECCAK_RATE) = true then (f1600 s1, 0) else (s1, idx + 1)) = _
        rw [ih (by omega)]
        have hne : ((j + 1) == KECCAK_RATE) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
        funext i; unfold xorWord
        by_cases hij : i.val = j
        · simp only [hij, ↓reduceIte, show ¬ j < j by omega, show j < j + 1 by omega, UInt64.zero_xor,
                     List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
        · by_cases hilt : i.val < j
          · simp [hij, hilt, show i.val < j + 1 by omega]
          · simp [hij, hilt, show ¬ i.val < j + 1 by omega]
    have hfull := hgen xs.length (Nat.le_refl _)
    rwa [List.take_length] at hfull
  unfold evalFirstBlock shakeSpongeWords
  rw [habs ws hlen]; dsimp only [finishSponge]
  have hst : blockToState (firstBlockState ws) =
      xorWord (xorWord (fun i => if i.val < ws.length then ws.getD i.val 0 else 0)
                ws.length (UInt64.ofNat 0x1f))
              (KECCAK_RATE - 1) (UInt64.ofNat 0x80 <<< 56) := by
    funext i
    unfold blockToState firstBlockState xorWord
    by_cases hir : i.val < KECCAK_RATE
    · simp only [hir, ↓reduceDIte]
      by_cases hilt : i.val < ws.length
      · have hne1 : i.val ≠ ws.length := by omega
        have hne2 : i.val ≠ KECCAK_RATE - 1 := by omega
        simp [hilt, hne1, hne2]
      · have hgd : ws.getD i.val 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        simp [hilt]
    · have hne1 : ¬ i.val = KECCAK_RATE - 1 := by unfold KECCAK_RATE at hir ⊢; omega
      have hne2 : ¬ i.val = ws.length := by omega
      have hlt : ¬ i.val < ws.length := by omega
      simp [hir, hne1, hne2, hlt]
  rw [hst]

/-! ## Word-Level SHAKE256 Primitives & Lane-Parallel Operators -/

def shakeFWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW adrsW m1W : List UInt64) : List UInt64 :=
  evalFirstBlock f1600 p.wordCount (firstBlockState (pkSeedW ++ adrsW ++ m1W))

def shakeHWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW adrsW m1W m2W : List UInt64) : List UInt64 :=
  evalFirstBlock f1600 p.wordCount (firstBlockState (pkSeedW ++ adrsW ++ m1W ++ m2W))

def shakeTWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW adrsW : List UInt64) (msgsW : List (List UInt64)) : List UInt64 :=
  shakeSpongeWords f1600 p.wordCount (pkSeedW ++ adrsW ++ msgsW.flatten)

def parPermuteLanes (lanesW : Nat) (f1600 : State1600 → State1600)
    (sts : Fin lanesW → State1600) : Fin lanesW → State1600 :=
  fun l => f1600 (sts l)

def parFirstBlock (lanesW outW : Nat) (f1600 : State1600 → State1600)
    (blocks : Fin lanesW → Fin KECCAK_RATE → UInt64) : Fin lanesW → List UInt64 :=
  fun l => evalFirstBlock f1600 outW (blocks l)

def parFirstBlockIter (lanesW outW atPos ctrPos : Nat) (f1600 : State1600 → State1600)
    (blocks : Fin lanesW → Fin KECCAK_RATE → UInt64) (delta : UInt64) :
    Nat → Fin lanesW → Fin KECCAK_RATE → UInt64
  | 0 => blocks
  | n + 1 =>
    let digests := parFirstBlock lanesW outW f1600 blocks
    let blocks' : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l i =>
      if atPos ≤ i.val ∧ i.val < atPos + outW then
        (digests l).getD (i.val - atPos) 0
      else if i.val = ctrPos then
        blocks l i + delta
      else
        blocks l i
    parFirstBlockIter lanesW outW atPos ctrPos f1600 blocks' delta n

def wotsChainWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (layer tree leaf chain start steps : Nat)
    (valW : List UInt64) : List UInt64 :=
  (List.range steps).foldl (fun cur j =>
    shakeFWords p f1600 pkSeedW (loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + j)).bytes) cur) valW

theorem wotsChainWords_length (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (layer tree leaf chain start steps : Nat)
    (valW : List UInt64) (hval : valW.length = p.wordCount) :
    (wotsChainWords p f1600 pkSeedW layer tree leaf chain start steps valW).length = p.wordCount := by
  unfold wotsChainWords
  induction steps with
  | zero => exact hval
  | succ k _ =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact evalFirstBlock_length ..

theorem wotsChainWords_add (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (layer tree leaf chain start a b : Nat) (valW : List UInt64) :
    wotsChainWords p f1600 pkSeedW layer tree leaf chain (start + a) b
      (wotsChainWords p f1600 pkSeedW layer tree leaf chain start a valW) =
    wotsChainWords p f1600 pkSeedW layer tree leaf chain start (a + b) valW := by
  unfold wotsChainWords
  induction b with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [show a + (k + 1) = (a + k) + 1 by omega, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil, Nat.add_assoc]

theorem parFirstBlockIter_wots_lane (p : Params) (hv : p.Valid) (lanesW : Nat)
    (f1600 : State1600 → State1600) (blocks : Fin lanesW → Fin KECCAK_RATE → UInt64)
    (l : Fin lanesW) (pkSeedW valW : List UInt64)
    (hpk : pkSeedW.length = p.wordCount) (hval : valW.length = p.wordCount)
    (layer tree leaf chain start steps : Nat) (hbound : start + steps < 256)
    (hinit : blocks l = firstBlockState
      (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain start).bytes ++ valW)) :
    parFirstBlockIter lanesW p.wordCount (p.wordCount + 4) (p.wordCount + 3) f1600 blocks
      (UInt64.ofNat 1 <<< 56) steps l =
    firstBlockState
      (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + steps)).bytes ++
       wotsChainWords p f1600 pkSeedW layer tree leaf chain start steps valW) := by
  have hrate : p.wordCount + 4 + p.wordCount < KECCAK_RATE - 1 := by
    have := hv.shake_h_fits_rate; have := hv.wordCount_pos; unfold KECCAK_RATE; omega
  induction steps generalizing blocks start valW with
  | zero => simpa [parFirstBlockIter, wotsChainWords] using hinit
  | succ k ih =>
    unfold parFirstBlockIter
    let dig := shakeFWords p f1600 pkSeedW (loadWords 4 (Adrs.wotsHash layer tree leaf chain start).bytes) valW
    have hdig_len : dig.length = p.wordCount := evalFirstBlock_length ..
    let blocks' : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l' i =>
        if p.wordCount + 4 ≤ i.val ∧ i.val < p.wordCount + 4 + p.wordCount then
          (parFirstBlock lanesW p.wordCount f1600 blocks l').getD (i.val - (p.wordCount + 4)) 0
        else if i.val = p.wordCount + 3 then
          blocks l' i + (UInt64.ofNat 1 <<< 56)
        else blocks l' i
    have hstep_l : blocks' l =
        firstBlockState (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + 1)).bytes ++ dig) := by
      have hlen0 : (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain start).bytes ++ valW).length =
          p.wordCount + 4 + p.wordCount := by simp [hpk, loadWords_length, hval, Nat.add_assoc]
      have hlen1 : (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + 1)).bytes ++ dig).length =
          p.wordCount + 4 + p.wordCount := by simp [hpk, loadWords_length, hdig_len, Nat.add_assoc]
      have ⟨htake3, hword3⟩ := Adrs.wotsHash_word3_add_delta layer tree leaf chain start (by omega)
      funext i
      dsimp only [blocks']
      by_cases hval_range : p.wordCount + 4 ≤ i.val ∧ i.val < p.wordCount + 4 + p.wordCount
      · simp only [hval_range, and_self, ↓reduceIte, parFirstBlock, hinit]
        unfold firstBlockState
        rw [hlen1]
        have hne1 : i.val ≠ p.wordCount + 4 + p.wordCount := by omega
        have hne2 : i.val ≠ KECCAK_RATE - 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        have hge : (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + 1)).bytes).length ≤ i.val := by
          simp [hpk, loadWords_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
        have hsub : i.val - (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + 1)).bytes).length =
            i.val - (p.wordCount + 4) := by simp [hpk, loadWords_length]
        rw [hsub]; rfl
      · simp only [hval_range, ↓reduceIte]
        by_cases hctr : i.val = p.wordCount + 3
        · simp only [hctr, ↓reduceIte, hinit]
          unfold firstBlockState
          rw [hlen0, hlen1, hctr]
          have hne1 : p.wordCount + 3 ≠ p.wordCount + 4 + p.wordCount := by omega
          have hne2 : p.wordCount + 3 ≠ KECCAK_RATE - 1 := by omega
          simp only [hne1, hne2, ↓reduceIte]
          have hget3 : ∀ (h : Nat) (v : List UInt64),
              (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain h).bytes ++ v).getD (p.wordCount + 3) 0 =
              (loadWords 4 (Adrs.wotsHash layer tree leaf chain h).bytes).getD 3 0 := by
            intro h v
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpk, loadWords_length])]
            rw [List.getElem?_append_right (by omega), hpk]
            rw [show p.wordCount + 3 - p.wordCount = 3 by omega, ← List.getD_eq_getElem?_getD]
          rw [hget3 start valW, hget3 (start + 1) dig]
          exact hword3
        · simp only [hctr, ↓reduceIte, hinit]
          unfold firstBlockState
          rw [hlen0, hlen1]
          have hbase_eq :
              (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain start).bytes ++ valW).getD i.val 0 =
              (pkSeedW ++ loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + 1)).bytes ++ dig).getD i.val 0 := by
            by_cases hlt_pk : i.val < p.wordCount
            · simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by simp [hpk]; omega), List.getElem?_append_left (by omega),
                  List.getElem?_append_left (by simp [hpk]; omega), List.getElem?_append_left (by omega)]
            · by_cases hlt_adrs : i.val < p.wordCount + 3
              · simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [hpk, loadWords_length]; omega),
                    List.getElem?_append_right (by omega),
                    List.getElem?_append_left (by simp [hpk, loadWords_length]; omega),
                    List.getElem?_append_right (by omega), hpk]
                have hidx : i.val - p.wordCount < 3 := by omega
                have hge_eq := congrArg (fun xs => xs[i.val - p.wordCount]?) htake3
                exact congrArg (fun (o : Option UInt64) => o.getD 0) (by simpa [List.getElem?_take, hidx] using hge_eq)
              · have hge_all : p.wordCount + 4 + p.wordCount ≤ i.val := by omega
                simp only [List.getD_eq_getElem?_getD,
                           List.getElem?_eq_none (by rw [hlen0]; exact hge_all),
                           List.getElem?_eq_none (by rw [hlen1]; exact hge_all)]
          rw [hbase_eq]
    have hrec := ih blocks' dig hdig_len (start + 1) (by omega) hstep_l
    rw [hrec]
    have hadd1 : start + 1 + k = start + (k + 1) := by omega
    have hchain : wotsChainWords p f1600 pkSeedW layer tree leaf chain (start + 1) k dig =
        wotsChainWords p f1600 pkSeedW layer tree leaf chain start (k + 1) valW := by
      have hw := wotsChainWords_add p f1600 pkSeedW layer tree leaf chain start 1 k valW
      have h1 : wotsChainWords p f1600 pkSeedW layer tree leaf chain start 1 valW = dig := by
        simp [wotsChainWords, dig]
      rw [h1, show 1 + k = k + 1 by omega] at hw
      exact hw
    rw [hadd1, hchain]

/-! ## Multi-Block Lockstep `T_l` (`batch_verify.rs` Phases 3 & 4b) -/

def lockstepTSlice (lanesW outW : Nat) (f1600 : State1600 → State1600)
    (n : Nat) (inputs : Nat → List UInt64) (totalWords : Nat) : Fin lanesW → List UInt64 :=
  let (stFinal, posFinal) :=
    (List.range totalWords).foldl (fun (acc : (Fin lanesW → State1600) × Nat) wIdx =>
      let (sts, pos) := acc
      let sts1 : Fin lanesW → State1600 := fun l =>
        if l.val < n then xorWord (sts l) pos ((inputs l.val).getD wIdx 0) else sts l
      let pos1 := pos + 1
      if pos1 == KECCAK_RATE then (parPermuteLanes lanesW f1600 sts1, 0) else (sts1, pos1))
      (fun _ => zeroState, 0)
  let padded : Fin lanesW → State1600 := fun l =>
    xorWord (xorWord (stFinal l) posFinal (UInt64.ofNat 0x1f))
      (KECCAK_RATE - 1) (UInt64.ofNat 0x80 <<< 56)
  let squeezed := parPermuteLanes lanesW f1600 padded
  fun l => (List.range outW).map fun i => if h : i < 25 then squeezed l ⟨i, h⟩ else 0

theorem lockstepTSlice_eq (lanesW outW : Nat) (f1600 : State1600 → State1600)
    (n : Nat) (inputs : Nat → List UInt64) (totalWords : Nat)
    (l : Fin lanesW) (hl : l.val < n) (hlen : (inputs l.val).length = totalWords) :
    lockstepTSlice lanesW outW f1600 n inputs totalWords l =
      shakeSpongeWords f1600 outW (inputs l.val) := by
  have hfold : ∀ k, k ≤ totalWords →
      let res := (List.range k).foldl (fun (acc : (Fin lanesW → State1600) × Nat) wIdx =>
        let (sts, pos) := acc
        let sts1 : Fin lanesW → State1600 := fun l' =>
          if l'.val < n then xorWord (sts l') pos ((inputs l'.val).getD wIdx 0) else sts l'
        let pos1 := pos + 1
        if pos1 == KECCAK_RATE then (parPermuteLanes lanesW f1600 sts1, 0) else (sts1, pos1))
        (fun _ => zeroState, 0)
      (res.1 l, res.2) = absorbWords f1600 zeroState 0 ((inputs l.val).take k) := by
    intro k hk
    induction k with
    | zero => simp [absorbWords]
    | succ j ih =>
      have hjlt : j < (inputs l.val).length := by omega
      have htake : (inputs l.val).take (j + 1) = (inputs l.val).take j ++ [(inputs l.val)[j]'hjlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjlt]; rfl
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold absorbWords; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      dsimp only at hih ⊢
      have h1 := congrArg Prod.fst hih
      have h2 := congrArg Prod.snd hih
      dsimp only at h1 h2
      have hgd : (inputs l.val).getD j 0 = (inputs l.val)[j]'hjlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      unfold absorbWords at h1 h2
      rw [← h1, ← h2]
      split <;> simp_all [parPermuteLanes]
  have hfull := hfold totalWords (Nat.le_refl _)
  rw [← hlen, List.take_length] at hfull
  unfold lockstepTSlice shakeSpongeWords
  dsimp only at hfull ⊢
  have h1 := congrArg Prod.fst hfull
  have h2 := congrArg Prod.snd hfull
  dsimp only at h1 h2
  rw [hlen] at h1 h2
  rw [← h1, ← h2]
  rfl

def lockstepTGo (lanesW outW : Nat) (f1600 : State1600 → State1600)
    (nValid totalWords : Nat) (inputs : Nat → List UInt64)
    (base : Nat) (acc : Nat → List UInt64) : Nat → Nat → List UInt64
  | 0 => acc
  | fuel + 1 =>
    if base < nValid then
      let n := min (nValid - base) lanesW
      let slice := lockstepTSlice lanesW outW f1600 n (fun i => inputs (base + i)) totalWords
      let acc' : Nat → List UInt64 := fun s =>
        if h : base ≤ s ∧ s < base + n ∧ s - base < lanesW then slice ⟨s - base, h.2.2⟩ else acc s
      lockstepTGo lanesW outW f1600 nValid totalWords inputs (base + n) acc' fuel
    else acc

def lockstepT (lanesW outW : Nat) (f1600 : State1600 → State1600)
    (nValid totalWords : Nat) (inputs : Nat → List UInt64) : Nat → List UInt64 :=
  lockstepTGo lanesW outW f1600 nValid totalWords inputs 0 (fun _ => []) nValid

theorem lockstepT_eq (lanesW outW : Nat) (hlanes : 0 < lanesW) (f1600 : State1600 → State1600)
    (nValid totalWords : Nat) (inputs : Nat → List UInt64)
    (hlen : ∀ s, s < nValid → (inputs s).length = totalWords)
    (s : Nat) (hs : s < nValid) :
    lockstepT lanesW outW f1600 nValid totalWords inputs s =
      shakeSpongeWords f1600 outW (inputs s) := by
  have hgo : ∀ fuel base acc,
      nValid - base ≤ fuel →
      (∀ t, t < base → t < nValid → acc t = shakeSpongeWords f1600 outW (inputs t)) →
      ∀ t, t < nValid →
        lockstepTGo lanesW outW f1600 nValid totalWords inputs base acc fuel t =
          shakeSpongeWords f1600 outW (inputs t) := by
    intro fuel; induction fuel with
    | zero => intro base acc hf hd t ht; simp [lockstepTGo, hd t (by omega) ht]
    | succ f ih =>
      intro base acc hf hd t ht
      unfold lockstepTGo
      by_cases hlt : base < nValid
      · simp only [hlt, ↓reduceIte]
        let n := min (nValid - base) lanesW
        have hn_pos : 0 < n := by omega
        apply ih (base + n) _ (by omega) _ t ht
        intro u hub hu
        by_cases hlow : u < base
        · have hnot : ¬ (base ≤ u ∧ u < base + min (nValid - base) lanesW ∧ u - base < lanesW) := by omega
          simp only [hnot, ↓reduceDIte]; exact hd u hlow hu
        · have hin : base ≤ u ∧ u < base + min (nValid - base) lanesW ∧ u - base < lanesW := by omega
          simp only [hin, and_self, ↓reduceDIte]
          have hadd : base + (u - base) = u := by omega
          rw [lockstepTSlice_eq lanesW outW f1600 (min (nValid - base) lanesW) (fun i => inputs (base + i)) totalWords
                ⟨u - base, hin.2.2⟩ (by dsimp only; omega) (by dsimp only; rw [hadd]; exact hlen u hu)]
          simp [hadd]
      · simp only [hlt, ↓reduceIte]; exact hd t (by omega) ht
  exact hgo nValid 0 (fun _ => []) (by omega) (fun _ h _ => by omega) s hs

end SlhDsaGateA
