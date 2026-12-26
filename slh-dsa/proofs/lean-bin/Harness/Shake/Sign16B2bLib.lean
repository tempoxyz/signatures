/-
Pure helpers for the inlined `base_2b` of `slh_sign_internal_with::<Shake, 16>`, copied from
`Fpk16Base`/`Fpk16Push`/`Fpk16B2b` (whose code-bound parts this build cannot load).
-/
import Harness.Shake.Sign16Code
import Harness.Alloc.GrowOne
import Harness.MemOps
import Harness.Keep
import Spec.SlhDsa
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign16.B2

arm64_proof_prelude

theorem w32_add (x k : Nat) (h : x + k < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) + BitVec.ofNat 32 k = BitVec.ofNat 32 (x + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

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

theorem fill_eq (x : List (BitVec 8)) (b inp bits total : Nat) (h : bits < b) :
    Spec.base2bFill x b inp bits total = Spec.base2bFill x b (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) := by
  rw [Spec.base2bFill, if_pos h, Nat.shiftLeft_eq]

theorem fill_done (x : List (BitVec 8)) (b inp bits total : Nat) (h : ¬ bits < b) :
    Spec.base2bFill x b inp bits total = (inp, bits, total) := by
  rw [Spec.base2bFill, if_neg h]
theorem digit_nat (T k a : Nat) (h : k + a ≤ 32) : T % 2 ^ 32 / 2 ^ k % 2 ^ a = T / 2 ^ k % 2 ^ a := by
  have h32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h32, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem pow_lt32 (a : Nat) (ha : a < 32) : 2 ^ a - 1 < 2 ^ 32 := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) ha; omega

theorem digit_eq (T bits a : Nat) (ha : a < 24) (hab : a ≤ bits) (hb8 : bits < a + 8) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (T % 2 ^ 32)) >>>
        ((BitVec.setWidth 32 (BitVec.ofNat 64 bits) - BitVec.setWidth 32 (BitVec.ofNat 64 a)).toNat % 32) &&&
      BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ a - 1)) =
    BitVec.ofNat 32 ((T >>> (bits - a)) % 2 ^ a) := by
  rw [w32_of bits (by omega), w32_of a (by omega), w32_of (T % 2 ^ 32) (by omega),
    w32_of (2 ^ a - 1) (pow_lt32 a (by omega))]
  have hsub : (BitVec.ofNat 32 bits - BitVec.ofNat 32 a).toNat % 32 = bits - a := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pow_lt32 a (by omega)), Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_mod, digit_nat T (bits - a) a (by omega)]
  have h1 : T / 2 ^ (bits - a) % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have h2 : 2 ^ a ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem sub32 (bits a : Nat) (hab : a ≤ bits) (hb : bits < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 bits) - BitVec.setWidth 32 (BitVec.ofNat 64 a)) =
    BitVec.ofNat 64 (bits - a) := by
  rw [w32_of bits hb, w32_of a (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]; omega

theorem shl2 (len : Nat) (h : len < 2 ^ 60) :
    BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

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

theorem mem4_cell (p : BitVec 64) (F : SepProp) :
    memRegion p 4 ∗ F ⊢ ∃∗ w : BitVec 32, (p ↦₃₂ w) ∗ F := by
  rw [memRegion_eq_exists_bytes p 4 (by decide), sepExists_sepConj_left]
  refine Entails.sepExists_elim fun bs => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hl => ?_
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, bs⟩⟩⟩⟩⟩ <;> simp at hl
  rw [pointsToBytes4_eq_pointsTo32]
  exact Entails.sepExists_intro (P := fun w : BitVec 32 => (p ↦₃₂ w) ∗ F) _

theorem addr4 (ptr : BitVec 64) (len : Nat) :
    ptr + BitVec.ofNat 64 (4 * (len + 1)) = ptr + BitVec.ofNat 64 (4 * len) + BitVec.ofNat 64 4 := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The `Vec<u32>` at `sp + 0x140`, its buffer and the bump arena from `off0`: the garbage of
earlier buffers (`g` bytes), then the live buffer, then the free tail. -/
abbrev VecMem (sp ptr : BitVec 64) (ds : List Nat) (cap off0 g off : Nat) : SepProp :=
  ((sp + 320#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 328#64) ↦₆₄ ptr) ∗
  (ptr ↦ₛ enc ds) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * ds.length)) (4 * cap - 4 * ds.length) ∗
  memRegion (0x244638#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off

/-- The facts that go with `VecMem`: the buffer is dangling (`4`) while the capacity is 0, else it
sits right after the garbage and ends at the arena offset. -/
def VecOk (ptr : BitVec 64) (len cap off0 g off : Nat) : Prop :=
  len ≤ cap ∧ cap ≤ 2 * len + 4 ∧ off ≤ off0 + 12 * cap ∧ off ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 4#64 ∧ off = off0 ∧ g = 0) ∨
   (0 < cap ∧ ptr = 0x244638#64 + BitVec.ofNat 64 (off0 + g) ∧ off = off0 + g + 4 * cap))

theorem heap_add (x y : Nat) :
    0x244638#64 + BitVec.ofNat 64 (x + y) = 0x244638#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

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

/-- What one fill leaves: at least `b` bits, fewer than `b + 8`, every byte read adding 8. -/
theorem fill_spec (x : List (BitVec 8)) (b : Nat) (m : Nat) :
    ∀ inp bits total, b - bits ≤ m → bits < b + 8 →
      b ≤ (Spec.base2bFill x b inp bits total).2.1 ∧
      (Spec.base2bFill x b inp bits total).2.1 < b + 8 ∧
      8 * (Spec.base2bFill x b inp bits total).1 + bits =
        8 * inp + (Spec.base2bFill x b inp bits total).2.1 := by
  induction m with
  | zero =>
    intro inp bits total hm hb
    rw [fill_done x b inp bits total (by omega)]; simp only
    exact ⟨by omega, hb, trivial⟩
  | succ m ih =>
    intro inp bits total hm hb
    by_cases h : bits < b
    · rw [fill_eq x b inp bits total h]
      have := ih (inp + 1) (bits + 8) (total * 256 + x[inp]!.toNat) (by omega) (by omega)
      omega
    · rw [fill_done x b inp bits total h]; simp only
      exact ⟨by omega, hb, trivial⟩

theorem go_succ (x : List (BitVec 8)) (b out inp bits total : Nat) :
    Spec.base2bGo x b (out + 1) inp bits total =
      (((Spec.base2bFill x b inp bits total).2.2 >>> ((Spec.base2bFill x b inp bits total).2.1 - b))
          % 2 ^ b) ::
        Spec.base2bGo x b out (Spec.base2bFill x b inp bits total).1
          ((Spec.base2bFill x b inp bits total).2.1 - b) (Spec.base2bFill x b inp bits total).2.2 := by
  rw [Spec.base2bGo]

end Harness.Shake.Sign16.B2
