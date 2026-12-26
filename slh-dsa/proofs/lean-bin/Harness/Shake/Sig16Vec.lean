/-
The signature `Vec<u8>` of `slh_sign_internal::<16>` at `sp + 0x198` (capacity, pointer, length):
its memory, the bump-arena bookkeeping across `do_reserve` growth, and the room for sixteen
more bytes.
-/
import Harness.Alloc.DoReserve1
import Harness.Shake.Fpk16Push
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sig16

/-- The buffer: capacity and pointer cells, the live bytes, the spare capacity, the arena used
before the buffer, and the rest of the arena. -/
def VM (sp : BitVec 64) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat)
    (data : List (BitVec 8)) : SepProp :=
  ((sp + 408#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 416#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
  memRegion (ptr + BitVec.ofNat 64 data.length) (cap - data.length) ∗
  memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off

/-- The bookkeeping: lengths are multiples of 16, the buffer is the last block of the arena (or
the empty dangling buffer), and the arena used is at most twice the capacity. -/
def VInv (off0 cap len off : Nat) (ptr : BitVec 64) : Prop :=
  len ≤ cap ∧ len % 16 = 0 ∧ cap % 16 = 0 ∧ cap ≤ 2 * len + 16 ∧ off0 + cap ≤ off ∧
  off ≤ off0 + 2 * cap ∧ off ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 1#64) ∨ (0 < cap ∧ ptr = newPtr1 (off - cap)))

/-- The empty `Vec` (`cap = 0`, dangling pointer `1`). -/
theorem vm_empty (sp : BitVec 64) (off0 : Nat) (h : off0 ≤ 0x1000000) :
    VInv off0 0 0 off0 1#64 ∧
    VM sp off0 0 1#64 off0 [] =
      (((sp + 408#64) ↦₆₄ 0#64) ∗ ((sp + 416#64) ↦₆₄ 1#64) ∗ HeapAt off0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, h, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  simp only [VM, pointsToBytes_nil, List.length_nil, Nat.sub_self, memRegion_zero, emp_sepConj]

theorem rnc1_val (cap : Nat) (h : cap % 16 = 0) :
    rnc1 cap 16 cap = if cap = 0 then 16 else 2 * cap := by
  unfold rnc1
  by_cases h0 : cap = 0
  · subst h0; simp
  · have : 16 ≤ cap := by omega
    simp only [h0, ite_false]
    split <;> split <;> omega

/-- Room for sixteen bytes. -/
theorem vm_room (sp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hl : data.length + 16 ≤ cap) (hc : cap < 2 ^ 62) :
    VM sp off0 cap ptr off data =
      (((sp + 408#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 416#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 data.length) 16 ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) := by
  unfold VM
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := 16)
    (k := cap - (data.length + 16)) (b' := ptr + BitVec.ofNat 64 (data.length + 16))
    (by omega) (by rw [BitVec.ofNat_add, BitVec.add_assoc]) (by omega)]
  simp only [sepConj_assoc]

/-- Sixteen bytes written into the room. -/
theorem vm_put (sp ptr : BitVec 64) (off0 cap off : Nat) (data bs : List (BitVec 8))
    (hbs : bs.length = 16) (R : SepProp) :
    (((sp + 408#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((sp + 416#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       ((ptr + BitVec.ofNat 64 data.length) ↦ₛ bs) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + 16)) (cap - (data.length + 16)) ∗
       memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗ R) =
      (VM sp off0 cap ptr off (data ++ bs) ∗ R) := by
  unfold VM
  rw [pointsToBytes_append, List.length_append, hbs]
  simp only [sepConj_assoc]

theorem vinv_put (off0 cap len off : Nat) (ptr : BitVec 64) (h : VInv off0 cap len off ptr)
    (hl : len + 16 ≤ cap) : VInv off0 cap (len + 16) off ptr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hl, by omega, h3, by omega, h5, h6, h7, h8⟩

/-- No room for sixteen bytes means the buffer is full. -/
theorem vinv_full (off0 cap len off : Nat) (ptr : BitVec 64) (h : VInv off0 cap len off ptr)
    (hl : cap < len + 16) : len = cap := by
  obtain ⟨h1, h2, h3, -⟩ := h
  omega

theorem vinv_grow (off0 cap off : Nat) (ptr : BitVec 64) (h : VInv off0 cap cap off ptr)
    (hfit : off0 + 4 * (cap + 16) ≤ 0x1000000) :
    off + rnc1 cap 16 cap ≤ 0x1000000 ∧
    VInv off0 (rnc1 cap 16 cap) cap (off + rnc1 cap 16 cap) (newPtr1 off) ∧
    cap + 16 ≤ rnc1 cap 16 cap := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [rnc1_val cap h3]
  by_cases h0 : cap = 0
  · subst h0
    simp only [ite_true]
    refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩, by omega⟩
  · simp only [h0, ite_false]
    refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]⟩⟩, by omega⟩

/-- The arena after growth: the old buffer joins the used arena. -/
theorem vm_grow (sp ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hd : data.length = cap) (hv : VInv off0 cap cap off ptr) (R : SepProp) :
    (((sp + 408#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗ ((sp + 416#64) ↦₆₄ newPtr1 off) ∗
       (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 cap) (rnc1 cap 16 cap - cap) ∗
       (ptr ↦ₛ data) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (off - off) ∗
       HeapAt (off + rnc1 cap 16 cap) ∗ memRegion (newPtr1 off0) (off - off0 - cap) ∗ R) ⊢
      (VM sp off0 (rnc1 cap 16 cap) (newPtr1 off) (off + rnc1 cap 16 cap) data ∗ R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  have hr : off + rnc1 cap 16 cap - off0 - rnc1 cap 16 cap = off - off0 := by omega
  unfold VM
  rw [hr, hd, Nat.sub_self, memRegion_zero, emp_sepConj]
  have hold : (ptr ↦ₛ data) ∗ memRegion (newPtr1 off0) (off - off0 - cap) ⊢
      memRegion (newPtr1 off0) (off - off0) := by
    rcases h8 with ⟨hc0, hp⟩ | ⟨hc0, hp⟩
    · subst hc0
      rw [List.length_eq_zero_iff.mp hd, pointsToBytes_nil, emp_sepConj, Nat.sub_zero]
      exact Entails.refl _
    · refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hd)) ?_
      rw [sepConj_comm, ← memRegion_split' (b := newPtr1 off0) (b' := ptr) (n := off - off0 - cap)
        (k := cap) (N := off - off0) (by omega) ?_ (by omega)]
      · exact Entails.refl _
      · rw [hp, newPtr1, newPtr1, ← Fpk16.heap_add]; congr 2; omega
  refine Entails.trans (Entails.of_eq (?_ : _ = (((ptr ↦ₛ data) ∗ memRegion (newPtr1 off0)
    (off - off0 - cap)) ∗ ((sp + 408#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap 16 cap)) ∗
    ((sp + 416#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
    memRegion (newPtr1 off + BitVec.ofNat 64 cap) (rnc1 cap 16 cap - cap) ∗
    HeapAt (off + rnc1 cap 16 cap) ∗ R))) (Entails.trans (sepConj_mono_left hold)
      (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

end Harness.Shake.Sig16
