/-
Shared pieces for `wots_digits::<16|24|32>`: the digit `Vec<u32>`'s bytes (`enc`), its arena
bookkeeping (`VecOk`), the nibble arithmetic of `base_2b` with `lg w = 4`, the 112-byte frame, and
the pure facts the three FIPS 205 bridges share.
-/
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve
import Harness.MemOps
import Harness.Keep
import Harness.Sponge.Finish
import Spec.SlhDsa
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.WDig

arm64_proof_prelude

/-! ## Word arithmetic -/

theorem w32_of (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem w64_of32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem orr8 (byte : BitVec 8) (t : Nat) (ht : t < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 byte) |||
      BitVec.setWidth 32 (BitVec.ofNat 64 t) <<< 8) =
    BitVec.ofNat 64 ((t * 256 + byte.toNat) % 2 ^ 32) := by
  have hb := byte.isLt
  have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 t) <<< 8 = BitVec.ofNat 32 ((t % 2 ^ 24) <<< 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2 : BitVec.setWidth 32 (BitVec.zeroExtend 64 byte) = BitVec.ofNat 32 byte.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := byte.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (t % 2 ^ 24) <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : byte.toNat < 2 ^ 8), Nat.shiftLeft_eq]
  omega

theorem add1 (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem shl2 (len : Nat) (h : len < 2 ^ 60) :
    BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

theorem tr32 (x : Nat) (_h : x < 2 ^ 32) : BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem digit_nat (T k a : Nat) (h : k + a ≤ 32) : T % 2 ^ 32 / 2 ^ k % 2 ^ a = T / 2 ^ k % 2 ^ a := by
  have h32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h32, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem dig (t bits : Nat) (ht : t < 2 ^ 32) (hb4 : 4 ≤ bits) (hb : bits < 12) :
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 t) >>>
        ((BitVec.setWidth 32 (BitVec.ofNat 64 bits) - 4#32).toNat % 32)) &&& 15#64 =
    BitVec.ofNat 64 ((t >>> (bits - 4)) % 16) := by
  rw [w32_of t ht, w32_of bits (by omega)]
  have hsub : (BitVec.ofNat 32 bits - 4#32).toNat % 32 = bits - 4 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  rw [hsub]
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, h15]
  have ht' : t % 4294967296 = t := Nat.mod_eq_of_lt ht
  rw [ht']
  have hq : t / 2 ^ (bits - 4) ≤ t := Nat.div_le_self _ _
  generalize t / 2 ^ (bits - 4) = q at hq ⊢
  omega

theorem sub4 (bits : Nat) (hb4 : 4 ≤ bits) (hb : bits < 12) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 bits) - 4#32) = BitVec.ofNat 64 (bits - 4) := by
  rw [w32_of bits (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem beqN (len N : Nat) (_h : len < N) (_h2 : N < 2 ^ 32) :
    (BitVec.ofNat 64 (len + 1) == BitVec.ofNat 64 N) = decide (len + 1 = N) := by
  by_cases h' : len + 1 = N
  · rw [h']; simp
  · simp only [h', decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega

theorem hi_nib (t b : Nat) (_hb : b < 256) : (((t * 256 + b) % 2 ^ 32) >>> (8 - 4)) % 16 = b / 16 := by
  rw [Nat.shiftRight_eq_div_pow, show (16 : Nat) = 2 ^ 4 from rfl, digit_nat _ (8 - 4) 4 (by omega)]
  show (t * 256 + b) / 16 % 16 = b / 16
  omega

theorem lo_nib (t b : Nat) (_hb : b < 256) : (((t * 256 + b) % 2 ^ 32) >>> (4 - 4)) % 16 = b % 16 := by
  rw [Nat.shiftRight_eq_div_pow, show (16 : Nat) = 2 ^ 4 from rfl, digit_nat _ (4 - 4) 4 (by omega)]
  show (t * 256 + b) / 1 % 16 = b % 16
  omega

/-! ## The digit `Vec<u32>` -/

/-- The bytes of a `Vec<u32>` holding the digits `ds`. -/
def enc (ds : List Nat) : List (BitVec 8) := ds.flatMap fun d => unpack32 (BitVec.ofNat 32 d)

@[simp] theorem enc_length (ds : List Nat) : (enc ds).length = 4 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [enc, List.flatMap_cons, List.length_append, unpack32_length, List.length_cons]
    rw [enc] at ih; omega

theorem enc_snoc (ds : List Nat) (d : Nat) :
    enc (ds ++ [d]) = enc ds ++ unpack32 (BitVec.ofNat 32 d) := by
  simp [enc, List.flatMap_append]

theorem enc_append (a b : List Nat) : enc (a ++ b) = enc a ++ enc b := by
  simp [enc, List.flatMap_append]

theorem enc3 (ds : List Nat) (a b c : Nat) :
    enc (ds ++ [a, b, c]) = enc ds ++ unpack32 (BitVec.ofNat 32 a) ++ unpack32 (BitVec.ofNat 32 b) ++
      unpack32 (BitVec.ofNat 32 c) := by
  simp [enc, List.flatMap_append]

theorem enc_cons (p : BitVec 64) (d : Nat) (ds : List Nat) :
    (p ↦ₛ enc (d :: ds)) = (p ↦₃₂ BitVec.ofNat 32 d) ∗ ((p + 4#64) ↦ₛ enc ds) := by
  simp only [enc, List.flatMap_cons]
  rw [pointsToBytes_append, unpack32_length, ← pointsTo32_eq_pointsToBytes]

theorem addr_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (a + b) = p + BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addr4 (ptr : BitVec 64) (len : Nat) :
    ptr + BitVec.ofNat 64 (4 * (len + 1)) = ptr + BitVec.ofNat 64 (4 * len) + BitVec.ofNat 64 4 := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Cell `i` of the encoded digits, with the rest on either side. -/
theorem enc_focus (p : BitVec 64) (ds : List Nat) (i : Nat) (hi : i < ds.length) :
    (p ↦ₛ enc ds) = ((p ↦ₛ enc (ds.take i)) ∗ ((p + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 ds[i]) ∗
      ((p + BitVec.ofNat 64 (4 * (i + 1))) ↦ₛ enc (ds.drop (i + 1)))) := by
  conv => lhs; rw [← List.take_append_drop i ds, List.drop_eq_getElem_cons hi]
  rw [enc_append, pointsToBytes_append, enc_length, List.length_take, Nat.min_eq_left (by omega),
    enc_cons, addr4]

theorem mem4_cell (p : BitVec 64) (F : SepProp) :
    memRegion p 4 ∗ F ⊢ ∃∗ w : BitVec 32, (p ↦₃₂ w) ∗ F := by
  rw [memRegion_eq_exists_bytes p 4 (by decide), sepExists_sepConj_left]
  refine Entails.sepExists_elim fun bs => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hl => ?_
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, bs⟩⟩⟩⟩⟩ <;> simp at hl
  rw [pointsToBytes4_eq_pointsTo32]
  exact Entails.sepExists_intro (P := fun w : BitVec 32 => (p ↦₃₂ w) ∗ F) _

open Harness.Alloc in
/-- The facts that go with a pushed-into `Vec<u32>`: the buffer is dangling (`4`) while the
capacity is 0, else it sits right after `g` bytes of garbage from `off0` and ends at the arena offset. -/
def VecOk (ptr : BitVec 64) (len cap off0 g off : Nat) : Prop :=
  len ≤ cap ∧ cap ≤ 2 * len + 4 ∧ off ≤ off0 + 12 * cap ∧ off ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 4#64 ∧ off = off0 ∧ g = 0) ∨
   (0 < cap ∧ ptr = 0x244638#64 + BitVec.ofNat 64 (off0 + g) ∧ off = off0 + g + 4 * cap))

/-- `VecOk` with the capacity bound pushing keeps: `grow_one` at most doubles a full vector. -/
def VecB (ptr : BitVec 64) (len cap off0 g off : Nat) : Prop :=
  VecOk ptr len cap off0 g off ∧ cap ≤ 2 * len + 4

open Harness.Alloc in
/-- The `Vec<u32>` at `vp`, its buffer and the bump arena from `off0`. -/
abbrev VM (vp ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat) : SepProp :=
  (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗
  (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off

theorem heap_add (x y : Nat) :
    0x244638#64 + BitVec.ofNat 64 (x + y) = 0x244638#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y :=
  addr_add _ x y

open Harness.Alloc in
/-- After a grow, the old buffer and the alignment gap join the garbage. -/
theorem garbage_merge (ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat)
    (hok : VecOk ptr ds.length cap off0 g off) (hlen : ds.length = cap) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ (ptr ↦ₛ enc ds) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (r4 off - off0) := by
  obtain ⟨_, _, _, hoff, ⟨hc, hp, ho, hg⟩ | ⟨hc, hp, ho⟩⟩ := hok
  · subst hp ho hg
    have : ds = [] := List.eq_nil_of_length_eq_zero (hlen.trans hc)
    subst this
    simp only [enc, List.flatMap_nil, pointsToBytes_nil, memRegion_zero, emp_sepConj]
    exact Entails.refl _
  · refine Entails.trans (sepConj_mono_right (sepConj_mono_left
      (pointsToBytes_entails_memRegion_of_length (a := ptr) (n := 4 * cap) (by simp [hlen])))) ?_
    rw [← sepConj_assoc, ← memRegion_split' (N := g + 4 * cap) rfl (by rw [hp, heap_add]) (by omega),
      ← memRegion_split' (N := r4 off - off0) (n := g + 4 * cap) (k := r4 off - off)
        (by unfold r4; omega) (by rw [ho, show off0 + g + 4 * cap = off0 + (g + 4 * cap) by omega, heap_add])
        (by unfold r4; omega)]
    exact Entails.refl _

/-- Two adjacent arena pieces are one. -/
theorem heap_merge (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 a) (b - a) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 b) (c - b) =
    memRegion (0x244638#64 + BitVec.ofNat 64 a) (c - a) := by
  rw [← memRegion_split' (b := 0x244638#64 + BitVec.ofNat 64 a) (b' := 0x244638#64 + BitVec.ofNat 64 b)
    (n := b - a) (k := c - b) (N := c - a) (by omega) (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]

theorem heap_at (a k : Nat) (_h : a + k < 2 ^ 32) :
    0x244638#64 + BitVec.ofNat 64 a + BitVec.ofNat 64 k = 0x244638#64 + BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Three digit cells and the 4 bytes after them are 16 bytes of arena. -/
theorem cells16 (a : Nat) (e0 e1 e2 : BitVec 32) (_h : a + 16 < 2 ^ 32) :
    ((0x244638#64 + BitVec.ofNat 64 a) ↦₃₂ e0) ∗ ((0x244638#64 + BitVec.ofNat 64 a + 4#64) ↦₃₂ e1) ∗
      ((0x244638#64 + BitVec.ofNat 64 a + 8#64) ↦₃₂ e2) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 a + 12#64) 4 ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 a) 16 := by
  rw [show (16 : Nat) = 4 + 12 from rfl, memRegion_split _ 4 12 (by decide),
    show (12 : Nat) = 4 + 8 from rfl, memRegion_split _ 4 8 (by decide),
    show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact sepConj_mono (pointsTo32_entails_memRegion _ _) (sepConj_mono
    (pointsTo32_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _) (Entails.refl _)))

theorem cells16' (a : Nat) (e0 e1 e2 : BitVec 32) (h : a + 16 < 2 ^ 32) :
    ((0x244638#64 + BitVec.ofNat 64 a) ↦₃₂ e0) ∗ ((0x244638#64 + BitVec.ofNat 64 a + 4#64) ↦₃₂ e1) ∗
      ((0x244638#64 + BitVec.ofNat 64 a + 8#64) ↦₃₂ e2) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 a + 12#64) 4 ⊢
    memRegion (0x244638#64 + BitVec.ofNat 64 a) (a + 16 - a) := by
  rw [show a + 16 - a = 16 by omega]; exact cells16 a e0 e1 e2 h

/-- The digit buffer's spare capacity, as arena from `o + n`. -/
theorem vec_tail (o cap n : Nat) (h : o + 4 * cap < 2 ^ 32) (hc : n ≤ 4 * cap) :
    memRegion (0x244638#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 n) (4 * cap - n) =
      memRegion (0x244638#64 + BitVec.ofNat 64 (o + n)) (o + 4 * cap - (o + n)) := by
  rw [heap_at o n (by omega), show o + 4 * cap - (o + n) = 4 * cap - n by omega]

theorem junk_at (o g : Nat) :
    memRegion (0x244638#64 + BitVec.ofNat 64 o) g = memRegion (0x244638#64 + BitVec.ofNat 64 o) (o + g - o) := by
  rw [Nat.add_sub_cancel_left]

open Harness.Alloc in
theorem r4_bounds (n : Nat) : n ≤ r4 n ∧ r4 n ≤ n + 3 := by unfold r4; omega

open Harness.Alloc in
theorem rnc_bounds (L cap : Nat) : L + 3 ≤ rnc L 3 cap ∧ rnc L 3 cap ≤ 2 * cap + L + 7 := by
  unfold rnc; split <;> split <;> omega

/-- The three words of the returned `Vec`. -/
theorem vec24 (v : BitVec 64) :
    memRegion v 24 = ∃∗ w0, ∃∗ w1, ∃∗ w2,
      (v ↦₆₄ w0) ∗ ((v + 8#64) ↦₆₄ w1) ∗ ((v + 16#64) ↦₆₄ w2) := by
  rw [memRegion_uncons v (n := 24) (by decide) (by decide),
    show (24 : Nat) - 8 = 16 from rfl, memRegion_uncons (v + 8#64) (n := 16) (by decide) (by decide),
    show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons (v + 8#64 + 8#64) (n := 8) (by decide) (by decide),
    show (8 : Nat) - 8 = 0 from rfl, memRegion_zero]
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem region16 (p : BitVec 64) (F : SepProp) :
    memRegion p 16 ∗ F ⊢ ∃∗ a : BitVec 32, ∃∗ b : BitVec 32, ∃∗ c : BitVec 32,
      ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) 4 ∗ F) := by
  rw [show (16 : Nat) = 4 + 12 from rfl, memRegion_split p 4 12 (by decide),
    show (12 : Nat) = 4 + 8 from rfl, memRegion_split _ 4 8 (by decide),
    show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine Entails.trans (mem4_cell p _) (Entails.sepExists_elim fun a => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 4#64) 4 ∗ ((p ↦₃₂ a) ∗
    memRegion (p + 8#64) 4 ∗ memRegion (p + 12#64) 4 ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun b => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 8#64) 4 ∗
    (((p + 4#64) ↦₃₂ b) ∗ (p ↦₃₂ a) ∗ memRegion (p + 12#64) 4 ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun c => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
    ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) 4 ∗ F))) ?_
  exact Entails.trans (Entails.sepExists_intro (P := fun c' => (p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
      ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) c)
    (Entails.trans (Entails.sepExists_intro (P := fun b' => ∃∗ c' : BitVec 32, (p ↦₃₂ a) ∗
      ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) b)
      (Entails.sepExists_intro (P := fun a' => ∃∗ b' : BitVec 32, ∃∗ c' : BitVec 32, (p ↦₃₂ a') ∗
        ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) 4 ∗ F) a))

theorem region12 (p : BitVec 64) (n : Nat) (hn : 12 ≤ n) (hn2 : n < 2 ^ 32) (F : SepProp) :
    memRegion p n ∗ F ⊢ ∃∗ a : BitVec 32, ∃∗ b : BitVec 32, ∃∗ c : BitVec 32,
      ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) (n - 12) ∗ F) := by
  rw [show n = 4 + (4 + (4 + (n - 12))) by omega, memRegion_split p 4 _ (by omega),
    memRegion_split _ 4 _ (by omega), memRegion_split _ 4 _ (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, show 4 + (4 + (4 + (n - 12))) - 12 = n - 12 by omega]
  refine Entails.trans (mem4_cell p _) (Entails.sepExists_elim fun a => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 4#64) 4 ∗ ((p ↦₃₂ a) ∗
    memRegion (p + 8#64) 4 ∗ memRegion (p + 12#64) (n - 12) ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun b => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = (memRegion (p + 8#64) 4 ∗
    (((p + 4#64) ↦₃₂ b) ∗ (p ↦₃₂ a) ∗ memRegion (p + 12#64) (n - 12) ∗ F)))) ?_
  refine Entails.trans (mem4_cell _ _) (Entails.sepExists_elim fun c => ?_)
  refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
    ((p + 8#64) ↦₃₂ c) ∗ memRegion (p + 12#64) (n - 12) ∗ F))) ?_
  exact Entails.trans (Entails.sepExists_intro (P := fun c' => (p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗
      ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) c)
    (Entails.trans (Entails.sepExists_intro (P := fun b' => ∃∗ c' : BitVec 32, (p ↦₃₂ a) ∗
      ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) b)
      (Entails.sepExists_intro (P := fun a' => ∃∗ b' : BitVec 32, ∃∗ c' : BitVec 32, (p ↦₃₂ a') ∗
        ((p + 4#64) ↦₃₂ b') ∗ ((p + 8#64) ↦₃₂ c') ∗ memRegion (p + 12#64) (n - 12) ∗ F) a))

/-- The copied buffer: the `L` digits, then the junk the copy carried and the new block's rest. -/
theorem moved (p : BitVec 64) (ds : List Nat) (junk : List (BitVec 8)) (cap nc L : Nat)
    (hds : ds.length = L) (hj : junk.length = 4 * cap - 4 * L) (hc : L ≤ cap) (hn : cap ≤ nc)
    (hnc : nc < 2 ^ 28) :
    (p ↦ₛ (enc ds ++ junk)) ∗ memRegion (p + BitVec.ofNat 64 (4 * cap)) (4 * nc - 4 * cap) ⊢
      (p ↦ₛ enc ds) ∗ memRegion (p + BitVec.ofNat 64 (4 * L)) (4 * nc - 4 * L) := by
  rw [pointsToBytes_append, enc_length, hds, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (a := p + BitVec.ofNat 64 (4 * L)) (n := 4 * cap - 4 * L) hj)) ?_
  rw [← memRegion_split' (b := p + BitVec.ofNat 64 (4 * L)) (b' := p + BitVec.ofNat 64 (4 * cap))
    (n := 4 * cap - 4 * L) (k := 4 * nc - 4 * cap) (N := 4 * nc - 4 * L) (by omega) (by
      have := p.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]
  exact Entails.refl _

theorem ule_cap (cap L : Nat) (h1 : L ≤ cap) (h2 : cap < 2 ^ 28) :
    (BitVec.ofNat 64 cap - BitVec.ofNat 64 L).ule 2#64 = decide (cap - L ≤ 2) := by
  simp only [BitVec.ule, BitVec.toNat_sub, BitVec.toNat_ofNat]
  congr 1; apply propext; omega

/-! ## The 112-byte frame -/

/-- The saves, below the entry `sp`; `g` is the unused word after `x30`. -/
abbrev Sv (sp x19 x20 x21 x22 x23 x24 x30 g : BitVec 64) : SepProp :=
  ((sp - 64#64) ↦₆₄ x30) ∗ ((sp - 56#64) ↦₆₄ g) ∗ ((sp - 48#64) ↦₆₄ x24) ∗
  ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗ ((sp - 24#64) ↦₆₄ x21) ∗
  ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

/-- The frame's 14 words. -/
theorem wframe112 (p : BitVec 64) : memRegion p 112 =
    (memRegion p 8 ∗ memRegion (p + 8#64) 8 ∗ memRegion (p + 16#64) 8 ∗ memRegion (p + 24#64) 8 ∗
      memRegion (p + 32#64) 8 ∗ memRegion (p + 40#64) 8 ∗ memRegion (p + 48#64) 8 ∗
      memRegion (p + 56#64) 8 ∗ memRegion (p + 64#64) 8 ∗ memRegion (p + 72#64) 8 ∗
      memRegion (p + 80#64) 8 ∗ memRegion (p + 88#64) 8 ∗ memRegion (p + 96#64) 8 ∗
      memRegion (p + 104#64) 8) := by
  rw [memRegion_split (p) 8 104 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 8#64) 8 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 16#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 24#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 32#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 40#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 48#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 56#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 64#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 72#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 80#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 88#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 96#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The frame closes: the 14 words, the callees' 112 bytes. -/
theorem frame_close (S : BitVec 64) (b0 b1 b2 b3 b4 b5 x30 g x24 x23 x22 x21 x20 x19 : BitVec 64) :
    (((S - 112#64) ↦₆₄ b0) ∗ ((S - 112#64 + 8#64) ↦₆₄ b1) ∗ ((S - 112#64 + 16#64) ↦₆₄ b2) ∗
      ((S - 112#64 + 24#64) ↦₆₄ b3) ∗ ((S - 112#64 + 32#64) ↦₆₄ b4) ∗ ((S - 112#64 + 40#64) ↦₆₄ b5) ∗
      ((S - 112#64 + 48#64) ↦₆₄ x30) ∗ ((S - 112#64 + 56#64) ↦₆₄ g) ∗ ((S - 112#64 + 64#64) ↦₆₄ x24) ∗
      ((S - 112#64 + 72#64) ↦₆₄ x23) ∗ ((S - 112#64 + 80#64) ↦₆₄ x22) ∗ ((S - 112#64 + 88#64) ↦₆₄ x21) ∗
      ((S - 112#64 + 96#64) ↦₆₄ x20) ∗ ((S - 112#64 + 104#64) ↦₆₄ x19)) ∗
      stackFrameAt (S - 112#64) 112 ⊢ stackFrameAt S 224 := by
  rw [show stackFrameAt S 224 = (stackFrameAt S 112 ∗ stackFrameAt (S - 112#64) 112)
      from stackFrameAt_split S 112 112, stackFrameAt_eq_memRegion S 112, wframe112]
  exact sepConj_mono (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)))))))))))))) (Entails.refl _)

/-! ## `base_2b` with `lg w = 4` and the checksum, as FIPS 205 -/

theorem fill_eq (x : List (BitVec 8)) (b inp bits total : Nat) (h : bits < b) :
    Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) := by
  rw [Spec.base2bFill, if_pos h, Nat.shiftLeft_eq]

theorem fill_done (x : List (BitVec 8)) (b inp bits total : Nat) (h : ¬ bits < b) :
    Spec.base2bFill x b inp bits total = (inp, bits, total) := by
  rw [Spec.base2bFill, if_neg h]

/-- The two digits of each byte, high nibble first. -/
def digs (msg : List (BitVec 8)) : List Nat := msg.flatMap fun b => [b.toNat / 16, b.toNat % 16]

@[simp] theorem digs_length (l : List (BitVec 8)) : (digs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [digs, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem digs_take_succ (l : List (BitVec 8)) (i : Nat) (h : i < l.length) :
    digs (l.take (i + 1)) = digs (l.take i) ++ [l[i].toNat / 16, l[i].toNat % 16] := by
  rw [List.take_succ_eq_append_getElem h]; unfold digs; rw [List.flatMap_append]; rfl

theorem go_digs (msg : List (BitVec 8)) (m : Nat) :
    ∀ i T, i + m ≤ msg.length →
      Spec.base2bGo msg 4 (2 * m) i 0 T = digs ((msg.drop i).take m) := by
  induction m with
  | zero => intro i T _; simp [Spec.base2bGo, digs]
  | succ m ih =>
    intro i T hi
    have hi' : i < msg.length := by omega
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Spec.base2bGo]
    rw [fill_eq msg 4 i 0 T (by omega), fill_done msg 4 (i + 1) 8 _ (by omega)]
    simp only
    rw [Spec.base2bGo, fill_done msg 4 (i + 1) (8 - 4) _ (by omega)]
    simp only
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi', List.take_succ_cons]
    simp only [digs, List.flatMap_cons, List.cons_append, List.nil_append]
    have hb := msg[i].isLt
    have he : msg[i]! = msg[i] := by simp [hi']
    rw [he]
    congr 1
    · rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reduceSub, Nat.reducePow]; omega
    congr 1
    · simp only [Nat.reduceSub, Nat.shiftRight_zero, Nat.reducePow]; omega

theorem sum_le (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) : l.sum ≤ 15 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (by simp)
    have := ih (fun z hz => hl z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons]; omega

theorem foldl_csum (l : List Nat) (hl : ∀ x ∈ l, x ≤ 15) :
    ∀ c, l.foldl (fun c x => c + (16 - 1 - x)) c = c + (15 * l.length - l.sum) := by
  induction l with
  | nil => intro c; simp
  | cons x l ih =>
    intro c
    have hx := hl x (by simp)
    have hsum := sum_le l (fun z hz => hl z (by simp [hz]))
    rw [List.foldl_cons, ih (fun z hz => hl z (by simp [hz])), List.sum_cons, List.length_cons]
    omega

theorem csum_digits (X : Nat) (hX : X < 2 ^ 16) :
    Spec.base2b (Spec.toByte X 2) 4 3 = [(X >>> 12) % 16, (X >>> 8) % 16, (X >>> 4) % 16] := by
  have h1 : Spec.toByte X 2 = [BitVec.ofNat 8 (X >>> 8), BitVec.ofNat 8 X] := by
    simp [Spec.toByte, List.range_succ]
  rw [Spec.base2b, h1, Spec.base2bGo, fill_eq _ 4 0 0 0 (by omega), fill_done _ 4 1 8 _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_done _ 4 1 (8 - 4) _ (by omega)]
  simp only
  rw [Spec.base2bGo, fill_eq _ 4 1 (8 - 4 - 4) _ (by omega), fill_done _ 4 2 _ _ (by omega)]
  simp only [Spec.base2bGo, List.getElem!_cons_zero, List.getElem!_cons_succ, BitVec.toNat_ofNat,
    Nat.reduceSub, Nat.reduceAdd, Nat.shiftRight_zero]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow, List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega⟩

theorem digs_le (msg : List (BitVec 8)) : ∀ x ∈ digs msg, x ≤ 15 := by
  intro x hx
  simp only [digs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨b, _, hb⟩ := hx
  have := b.isLt
  rcases hb with rfl | rfl <;> omega

theorem sum_take_succ (l : List Nat) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
  rw [List.take_succ_eq_append_getElem h, List.sum_append]; simp

end Harness.Shake.WDig

