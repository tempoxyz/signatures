import Release.Load
import Release.Store
import Release.Keccak

namespace SlhKeygenRelease.Lanes
open Aeneas Aeneas.Std Result slh_dsa_gate_b.slh_dsa.hashes.shake
open Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.keccak.backends.soft
set_option maxHeartbeats 3000000
set_option maxRecDepth 2200

def zeroSeed : Slice U64 := Slice.from [0#u64, 0#u64, 0#u64, 0#u64] (by scalar_tac)

def zeroNode : Slice U64 := Slice.from [0#u64, 0#u64] (by scalar_tac)

/-- A single column of the rate-word loop; the permutation is Spec.Keccak. -/
def rateWords (st : State × Nat) (ws : Slice U64) : Nat → State × Nat
  | 0 => st
  | k + 1 =>
    let (s, i) := rateWords st ws k
    let u := s.set i (s.get i ^^^ (ws.val[k]?.getD 0#u64).bv)
    if i + 1 = 17 then (keccakF1600 u, 0) else (u, i + 1)

def bytePos (st : State × Nat) : State × Nat := (st.1, 8 * st.2)

/-- For a word-aligned input at any rate position, the extracted loader
gives byte-wise SHAKE absorption, including across the block boundary. -/
theorem load_absorb_refines_fips205 (bs : Slice U8) (buf : Slice U64) (s : State) (i : Nat)
    (hb : bs.val.length = 16 ∨ bs.val.length = 32) (hi : i < 17)
    (hbuf : buf.val.length = bs.val.length / 8 ∨ buf.val.length = 4) :
    ∃ ws, load bs buf = ok ws ∧
      (Wire.bytes bs).foldl (absorbByte 136) (s, 8 * i) =
        bytePos (rateWords (s, i) ws (bs.val.length / 8)) ∧
      (rateWords (s, i) ws (bs.val.length / 8)).2 < 17 ∧
      ∀ k, k < bs.val.length / 8 → (ws.val[k]?.getD 0#u64).val =
        Spec.Fips205.toInt (((Wire.bytes bs).drop (8 * k)).take 8).reverse := by
  have enc (bs : Bytes) (x : Nat) : bs.foldl (fun a b => 256 * a + b.toNat) x =
      x * 2^(8 * bs.length) + toInt bs := by
    induction bs generalizing x with
    | nil => simp [toInt]
    | cons b bs ih =>
      unfold toInt at *
      rw [List.foldl_cons, List.foldl_cons, ih, Nat.mul_zero, Nat.zero_add, ih b.toNat]
      simp only [List.length_cons, Nat.mul_add, Nat.pow_add]
      ring
  have bound (bs : Bytes) : toInt bs.reverse < 2 ^ (8 * bs.length) := by
    induction bs with
    | nil => decide
    | cons b bs ih =>
      unfold toInt at *
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_cons, Nat.mul_add, Nat.pow_add]
      have := b.toNat_lt
      norm_num at ih ⊢
      omega
  have disjoint (x y k : Nat) (hx : x < 2 ^ k) :
      x ^^^ (y <<< k) = y * 2^k + x := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hx]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : k ≤ i
    · have hi := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) h)
      simp [Nat.testBit_lt_two_pow, hi]
    · simp [h]
  let advance (s : State) (j : Nat) := if j = 136 then (keccakF1600 s, 0) else (s, j)
  have small (j : Nat) (h : j < 17) :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
      j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := by omega
  have absorbWord (s : State) (i : Nat) (hi : i < 17)
      (bs : Bytes) (hl : bs.length ≤ 8) :
      ∃ w : Spec.Keccak.Lane, w.toNat = toInt bs.reverse ∧
        bs.foldl (absorbByte 136) (s, 8 * i) =
          advance (s.set i (s.get i ^^^ w)) (8 * i + bs.length) := by
    induction bs using List.reverseRecOn with
    | nil =>
      refine ⟨0#64, rfl, ?_⟩
      simp only [advance, BitVec.xor_zero, List.length_nil, Nat.add_zero,
        show 8 * i ≠ 136 by omega, ↓reduceIte]
      rcases small i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    | append_singleton bs b ih =>
      simp only [List.length_append, List.length_singleton] at hl ⊢
      obtain ⟨w, hw, e⟩ := ih (by omega)
      have off : (8 * i + bs.length) / 8 = i := by omega
      have rem : (8 * i + bs.length) % 8 = bs.length := by omega
      refine ⟨w ^^^ ((BitVec.ofNat 64 b.toNat) <<< (8 * bs.length)), ?_, ?_⟩
      · have hb : b.toNat < 2^64 := by have := b.toNat_lt; omega
        have hsh : b.toNat <<< (8 * bs.length) < 2^64 := by
          rw [Nat.shiftLeft_eq]
          have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show 8 * bs.length ≤ 56 by omega)
          have := Nat.mul_le_mul (show b.toNat ≤ 255 by have := b.toNat_lt; omega) hh
          omega
        rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hsh, hw, disjoint _ _ _ (bound bs),
          List.reverse_append, List.reverse_singleton]
        unfold toInt
        rw [List.cons_append, List.nil_append, List.foldl_cons, Nat.mul_zero, Nat.zero_add, enc bs.reverse b.toNat, List.length_reverse]
        simp [toInt]
      · rw [List.foldl_append, e, List.foldl_cons, List.foldl_nil]
        simp only [advance, absorbByte, show 8 * i + bs.length ≠ 136 by omega, ↓reduceIte,
          xorByte, off, rem, Nat.add_assoc]
        rw [← BitVec.xor_assoc]
        rcases small i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨ws, hw, hl, hget⟩ := load_refines_fips205 bs buf hb hbuf
  have read (k : Nat) (hk : k < bs.val.length / 8) :
      (ws.val[k]?.getD 0#u64).val = toInt (((Wire.bytes bs).drop (8 * k)).take 8).reverse := by
    have h : k < ws.val.length := by omega
    rw [List.getElem?_eq_getElem h]
    exact (hget k h).trans (ite_eq_left hk)
  have len : (Wire.bytes bs).length = bs.val.length := by simp [Wire.bytes]
  have go (k : Nat) (hk : k ≤ bs.val.length / 8) :
      ((Wire.bytes bs).take (8 * k)).foldl (absorbByte 136) (s, 8 * i) =
        bytePos (rateWords (s, i) ws k) ∧ (rateWords (s, i) ws k).2 < 17 := by
    induction k with
    | zero => simp [rateWords, bytePos, hi]
    | succ k ih =>
      obtain ⟨e, hp⟩ := ih (by omega)
      obtain ⟨st, j, eq⟩ : ∃ st j, rateWords (s, i) ws k = (st, j) :=
        ⟨_, _, Prod.ext rfl rfl⟩
      rw [eq] at e hp
      have hj : j < 17 := hp
      have h8 : (((Wire.bytes bs).drop (8 * k)).take 8).length = 8 := by simp [len]; omega
      obtain ⟨w, hval, he⟩ := absorbWord st j hj
        (((Wire.bytes bs).drop (8 * k)).take 8) h8.le
      have hv : w = (ws.val[k]?.getD 0#u64).bv := BitVec.eq_of_toNat_eq
        (hval.trans (read k hk).symm)
      rw [Nat.mul_succ, List.take_add, List.foldl_append, e, rateWords, eq]
      simp only [bytePos, he, hv, h8, advance]
      by_cases h : j + 1 = 17
      · simp only [h, show 8 * j + 8 = 136 by omega, ↓reduceIte]; exact ⟨True.intro, by decide⟩
      · simp only [h, show 8 * j + 8 ≠ 136 by omega, ↓reduceIte, Nat.mul_add,
          Nat.mul_one]; exact ⟨True.intro, by omega⟩
  obtain ⟨he, hp⟩ := go (bs.val.length / 8) le_rfl
  rw [List.take_of_length_le (by omega)] at he
  exact ⟨ws, hw, he, hp, read⟩

theorem seed_words_loaded (seed : Slice U8) (hseed : seed.val.length = 16)
    (ws : Slice U64) (hw : load seed zeroSeed = ok ws)
    (es : (Wire.bytes seed).foldl (absorbByte 136) (State.zero, 8 * 0) =
      bytePos (rateWords (State.zero, 0) ws (seed.val.length / 8))) :
    ws.val = (seedWords (Wire.bytes seed)).val := by
  rw [hseed] at es
  unfold seedWords absorb
  rw [es]
  obtain ⟨ws', hw', hl, hget⟩ := load_refines_fips205 seed zeroSeed (.inl hseed)
    (.inr (by simp [zeroSeed, Slice.from_val]))
  rw [hw] at hw'
  have ew := Result.ok_injective hw'
  subst ws'
  have len : ws.val.length = 4 := by simp [hl, zeroSeed, Slice.from_val]
  simp only [Array.make, Array.from_val]
  apply List.ext_getElem
  · simp [len]
  intro k hk hk'
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
  · simp [bytePos, rateWords, State.zero, State.set, State.get, List.getElem?_eq_getElem (show 0 < ws.val.length by omega)]
  · simp [bytePos, rateWords, State.zero, State.set, State.get, List.getElem?_eq_getElem (show 1 < ws.val.length by omega)]
  · apply UScalar.eq_of_val_eq
    rw [hget 2 hk, hseed]
    simp [zeroSeed, Slice.from_val]
  · apply UScalar.eq_of_val_eq
    rw [hget 3 hk, hseed]
    simp [zeroSeed, Slice.from_val]

/-- The production loader fills the two seed lanes, four address lanes and
two or four message lanes. The mathematical word fold connects the extracted
template to the release permutation and writer. -/
theorem keccak_lanes_refines_fips205 (seed addr msg dst : Slice U8) (a : Adrs)
    (hseed : seed.val.length = 16) (ha : Wire.bytes addr = a.bytes)
    (hm : msg.val.length = 16 ∨ msg.val.length = 32) (hd : dst.val.length = 16) :
    ∃ ws wa wm t perm out, load seed zeroSeed = ok ws ∧
      ws.val = (seedWords (Wire.bytes seed)).val ∧
      load addr zeroSeed = ok wa ∧ load msg (if msg.val.length = 16 then zeroNode else zeroSeed) = ok wm ∧
      template (seedWords (Wire.bytes seed)) 2#usize
        (if msg.val.length = 16 then 2#usize else 4#usize) = ok t ∧
      keccak_p (words (rateWords (rateWords (lanes t, 2) wa 4) wm
        (msg.val.length / 8)).1) = ok perm ∧
      (∀ scratch, first_block_6 (rateColumns (rateWords (rateWords (lanes t, 2) wa 4) wm
        (msg.val.length / 8)).1) scratch = ok (firstColumns (state perm))) ∧
      store (firstTwo (state perm)) dst = ok out ∧
      Wire.bytes out = (if msg.val.length = 16 then
        Spec.Fips205.F shake_128s (Wire.bytes seed) a (Wire.bytes msg)
        else Spec.Fips205.H shake_128s (Wire.bytes seed) a (Wire.bytes msg)) := by
  have hs : (Wire.bytes seed).length = 16 := by simp [Wire.bytes, hseed]
  have ma : (Wire.bytes msg).length = msg.val.length := by simp [Wire.bytes]
  have al : addr.val.length = 32 := by
    have h := congrArg List.length ha
    simpa [Wire.bytes, Adrs.bytes, toByte] using h
  obtain ⟨t, out, ht, hcap, ho, hf⟩ := template_store_refines_fips205 (Wire.bytes seed) a
    (Wire.bytes msg) dst hs (by rw [ma]; exact hm) hd
  obtain ⟨ws, hw, es, _⟩ := load_absorb_refines_fips205 seed zeroSeed State.zero 0 (.inl hseed) (by omega)
    (.inr (by simp [zeroSeed, Slice.from_val]))
  obtain ⟨wa, hwa, ea, _⟩ := load_absorb_refines_fips205 addr zeroSeed (lanes t) 2 (.inr al) (by omega)
    (.inr (by simp [zeroSeed, Slice.from_val]))
  obtain ⟨wm, hwm, em, _⟩ := load_absorb_refines_fips205 msg
    (if msg.val.length = 16 then zeroNode else zeroSeed) (rateWords (lanes t, 2) wa 4).1 6 hm
    (by decide) (by rcases hm with hm|hm <;> simp [hm, zeroNode, zeroSeed, Slice.from_val])
  rw [ha, al] at ea
  rw [ma] at ht hf
  rw [List.foldl_append, ea] at ho
  change store (firstTwo (keccakF1600 ((Wire.bytes msg).foldl (absorbByte 136)
    ((rateWords (lanes t, 2) wa 4).1, 8 * 6)).1)) dst = ok out at ho
  rw [em] at ho
  have hperm (s : State) : keccak_p (words s) = ok (words (keccakF1600 s)) := by
    rw [keccak_soft_refines, state_words]
  have heq : ∀ st : State, clearCapacity st = st →
      clearCapacity (rateWords (rateWords (st, 2) wa 4) wm (msg.val.length / 8)).1 =
        (rateWords (rateWords (st, 2) wa 4) wm (msg.val.length / 8)).1 := by
    intro st hz
    rw [← hz]
    rcases hm with h | h <;> rw [h] <;> rfl
  refine ⟨ws, wa, wm, t, _, out, hw, ?_, hwa, hwm, ht, hperm _, ?_, ?_, hf⟩
  case refine_2 =>
    intro scratch
    rw [first_block_refines, heq _ hcap, state_words]
  case refine_3 => rw [state_words]; exact ho
  exact seed_words_loaded seed hseed ws hw es

/-- Domain separator and final rate bit before the last permutation. -/
def padded (st : State × Nat) : State := xorByte (xorByte st.1 st.2 31) 135 128

/-- A column of the T batch, for any number of SHAKE-128s message chunks.
The word fold uses the specification for intermediate permutations. Each
load, the last permutation and the store use the extracted functions. -/
theorem t_lane_refines_fips205 (seed addr dst : Slice U8) (a : Adrs)
    (chunks : List (Slice U8)) (hseed : seed.val.length = 16) (ha : Wire.bytes addr = a.bytes)
    (hc : ∀ b ∈ chunks, b.val.length = 16) (hd : dst.val.length = 16) :
    ∃ ws wa blocks perm out, load seed zeroSeed = ok ws ∧ load addr zeroSeed = ok wa ∧
      List.Forall₂ (fun b w => load b zeroNode = ok w) chunks blocks ∧
      keccak_p (words (padded (bytePos (blocks.foldl (fun st w => rateWords st w 2)
        (rateWords (rateWords (State.zero, 0) ws 2) wa 4))))) = ok perm ∧
      store (firstTwo (state perm)) dst = ok out ∧
      Wire.bytes out = Spec.Fips205.T shake_128s (Wire.bytes seed) a (chunks.flatMap Wire.bytes) := by
  have go (bs : List (Slice U8)) (h : ∀ b ∈ bs, b.val.length = 16)
      (st : State × Nat) (hj : st.2 < 17) :
      ∃ words, List.Forall₂ (fun b w => load b zeroNode = ok w) bs words ∧
        (bs.flatMap Wire.bytes).foldl (absorbByte 136) (bytePos st) =
          bytePos (words.foldl (fun u w => rateWords u w 2) st) := by
    induction bs generalizing st with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons b bs ih =>
      have hb := h b (by simp)
      obtain ⟨w, hw, he, hp, _⟩ := load_absorb_refines_fips205 b zeroNode st.1 st.2 (.inl hb) hj
        (.inl (by simp [zeroNode, Slice.from_val, hb]))
      rw [hb] at he hp
      obtain ⟨words, rel, e⟩ := ih (fun x hx => h x (by simp [hx])) (rateWords st w 2) hp
      refine ⟨w :: words, .cons hw rel, ?_⟩
      rw [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      change (bs.flatMap Wire.bytes).foldl (absorbByte 136)
        ((Wire.bytes b).foldl (absorbByte 136) (st.1, 8 * st.2)) = _
      rw [he]
      exact e
  have al : addr.val.length = 32 := by
    have h := congrArg List.length ha
    simpa [Wire.bytes, Adrs.bytes, toByte] using h
  obtain ⟨ws, hw, es, _, _⟩ := load_absorb_refines_fips205 seed zeroSeed State.zero 0 (.inl hseed) (by decide)
    (.inr (by simp [zeroSeed, Slice.from_val]))
  obtain ⟨wa, haw, ea, hp, _⟩ := load_absorb_refines_fips205 addr zeroSeed
    (rateWords (State.zero, 0) ws 2).1 2 (.inr al) (by decide)
    (.inr (by simp [zeroSeed, Slice.from_val]))
  rw [hseed] at es
  rw [al, ha] at ea
  rw [al] at hp
  obtain ⟨words, rel, eq⟩ := go chunks hc (rateWords (rateWords (State.zero, 0) ws 2) wa 4) hp
  obtain ⟨out, ho, h⟩ := store_t_refines_fips205 (Wire.bytes seed) a (chunks.flatMap Wire.bytes) dst hd
  have hperm (st : State × Nat) :
      keccak_p (SlhKeygenRelease.words (padded st)) = ok (SlhKeygenRelease.words (finalize 136 31 st)) := by
    rw [keccak_soft_refines, state_words]
    rfl
  refine ⟨ws, wa, words, _, out, hw, haw, rel, hperm _, ?_, h⟩
  rw [state_words]
  have e : absorb 136 (Wire.bytes seed ++ a.bytes ++ chunks.flatMap Wire.bytes) =
      bytePos (words.foldl (fun st w => rateWords st w 2)
        (rateWords (rateWords (State.zero, 0) ws 2) wa 4)) := by
    unfold absorb
    rw [List.foldl_append, List.foldl_append]
    change (chunks.flatMap Wire.bytes).foldl (absorbByte 136)
      (a.bytes.foldl (absorbByte 136) ((Wire.bytes seed).foldl (absorbByte 136) (State.zero, 8 * 0))) = _
    rw [es]
    change (chunks.flatMap Wire.bytes).foldl (absorbByte 136)
      (a.bytes.foldl (absorbByte 136) ((rateWords (State.zero, 0) ws 2).1, 8 * 2)) = _
    rw [ea]
    exact eq
  rw [e] at ho
  exact ho

end SlhKeygenRelease.Lanes
