/-
sha512_from's padding Vec<u8> at sp+0x80 (capacity, pointer; the length cell at sp+0x90 is kept
apart): its memory, the bump-arena bookkeeping across grow_one / do_reserve, and writes into its
spare capacity.
-/
import Harness.Sha2.Sha512FromPro
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF

/-- The buffer: capacity and pointer cells, the live bytes, the spare capacity, the arena used
before the buffer, and the rest of the arena. -/
def VB (S : BitVec 64) (off0 cap : Nat) (ptr : BitVec 64) (off : Nat)
    (data : List (BitVec 8)) : SepProp :=
  ((S + 128#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((S + 136#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
  memRegion (ptr + BitVec.ofNat 64 data.length) (cap - data.length) ∗
  memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off

/-- The bookkeeping: the buffer is the last block of the arena (or the empty dangling buffer) and
the arena used is at most twice the capacity. -/
def VI (off0 cap len off : Nat) (ptr : BitVec 64) : Prop :=
  len ≤ cap ∧ off0 + cap ≤ off ∧ off ≤ off0 + 2 * cap ∧ cap ≤ 512 ∧ off0 + 2048 ≤ 0x1000000 ∧
  ((cap = 0 ∧ ptr = 1#64) ∨ (0 < cap ∧ ptr = newPtr1 (off - cap)))

theorem heap_add' (x y : Nat) :
    0x244638#64 + BitVec.ofNat 64 (x + y) = 0x244638#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bv_add_nat (p : BitVec 64) (x y : Nat) :
    p + BitVec.ofNat 64 (x + y) = p + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem vb_empty (S : BitVec 64) (off0 : Nat) (h : off0 + 2048 ≤ 0x1000000) :
    VI off0 0 0 off0 1#64 ∧
    VB S off0 0 1#64 off0 [] =
      (((S + 128#64) ↦₆₄ 0#64) ∗ ((S + 136#64) ↦₆₄ 1#64) ∗ HeapAt off0) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, h, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  simp only [VB, pointsToBytes_nil, List.length_nil, Nat.sub_self, memRegion_zero, emp_sepConj]

/-- One free byte of the spare capacity. -/
theorem vb_byte (S ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hl : data.length < cap) (hc : cap < 2 ^ 62) :
    VB S off0 cap ptr off data =
      ∃∗ b : BitVec 8, ((S + 128#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((S + 136#64) ↦₆₄ ptr) ∗
        (ptr ↦ₛ data) ∗ ((ptr + BitVec.ofNat 64 data.length) ↦₈ b) ∗
        memRegion (ptr + BitVec.ofNat 64 (data.length + 1)) (cap - (data.length + 1)) ∗
        memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off := by
  unfold VB
  rw [memRegion_split' (b := ptr + BitVec.ofNat 64 data.length) (n := 1)
    (k := cap - (data.length + 1)) (b' := ptr + BitVec.ofNat 64 (data.length + 1))
    (by omega) (bv_add_nat _ _ _) (by omega), memRegion_one]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]

/-- A byte written into the spare capacity. -/
theorem vb_put1 (S ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (b : BitVec 8) :
    (((S + 128#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((S + 136#64) ↦₆₄ ptr) ∗
        (ptr ↦ₛ data) ∗ ((ptr + BitVec.ofNat 64 data.length) ↦₈ b) ∗
        memRegion (ptr + BitVec.ofNat 64 (data.length + 1)) (cap - (data.length + 1)) ∗
        memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) =
      VB S off0 cap ptr off (data ++ [b]) := by
  unfold VB
  rw [pointsToBytes_append, List.length_append, List.length_singleton, pointsToBytes_cons,
    pointsToBytes_nil, sepConj_emp]
  simp only [sepConj_assoc]

/-- A full buffer. -/
theorem vb_full (S ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hl : data.length = cap) :
    VB S off0 cap ptr off data =
      (((S + 128#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((S + 136#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
        memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off) := by
  unfold VB
  rw [hl, Nat.sub_self, memRegion_zero, emp_sepConj]

/-- The old buffer joins the used arena. -/
theorem vb_old (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hd : data.length = cap) (hv : off0 + cap ≤ off ∧ off ≤ 0x1000000 ∧
      ((cap = 0 ∧ ptr = 1#64) ∨ (0 < cap ∧ ptr = newPtr1 (off - cap)))) :
    (ptr ↦ₛ data) ∗ memRegion (newPtr1 off0) (off - off0 - cap) ⊢
      memRegion (newPtr1 off0) (off - off0) := by
  obtain ⟨h2, h7, h8⟩ := hv
  rcases h8 with ⟨hc0, hp⟩ | ⟨hc0, hp⟩
  · subst hc0
    rw [List.length_eq_zero_iff.mp hd, pointsToBytes_nil, emp_sepConj, Nat.sub_zero]
    exact Entails.refl _
  · refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hd)) ?_
    rw [sepConj_comm, ← memRegion_split' (b := newPtr1 off0) (b' := ptr) (n := off - off0 - cap)
      (k := cap) (N := off - off0) (by omega) ?_ (by omega)]
    · exact Entails.refl _
    · rw [hp, newPtr1, newPtr1, ← heap_add']; congr 2; omega

/-- After a grow (grow_one or do_reserve, the full old buffer copied to newPtr1 off): the new
buffer, with the old one joining the used arena. -/
theorem vb_grown (S ptr : BitVec 64) (off0 cap off nc : Nat) (data : List (BitVec 8))
    (hd : data.length = cap) (hnc : cap ≤ nc) (hv1 : off0 + cap ≤ off) (hv2 : off ≤ 0x1000000)
    (hv3 : (cap = 0 ∧ ptr = 1#64) ∨ (0 < cap ∧ ptr = newPtr1 (off - cap))) (T R : SepProp) :
    (((S + 128#64) ↦₆₄ BitVec.ofNat 64 nc) ∗ ((S + 128#64 + 8#64) ↦₆₄ newPtr1 off) ∗
      (newPtr1 off ↦ₛ data) ∗ memRegion (newPtr1 off + BitVec.ofNat 64 cap) (nc - cap) ∗
      (ptr ↦ₛ data) ∗ HeapAt (off + nc) ∗ T ∗ memRegion (newPtr1 off0) (off - off0 - cap) ∗ R) ⊢
      VB S off0 nc (newPtr1 off) (off + nc) data ∗ T ∗ R := by
  have hold := vb_old ptr off0 cap off data hd ⟨hv1, hv2, hv3⟩
  have hr : off + nc - off0 - nc = off - off0 := by omega
  rw [show S + 128#64 + 8#64 = S + 136#64 by bv_omega]
  unfold VB
  rw [hr, hd]
  generalize ((S + 128#64) ↦₆₄ BitVec.ofNat 64 nc) = A
  generalize ((S + 136#64) ↦₆₄ newPtr1 off) = B
  generalize (newPtr1 off ↦ₛ data) = C
  generalize memRegion (newPtr1 off + BitVec.ofNat 64 cap) (nc - cap) = D
  generalize HeapAt (off + nc) = E
  generalize (ptr ↦ₛ data) = X at hold ⊢
  generalize memRegion (newPtr1 off0) (off - off0 - cap) = Y at hold ⊢
  generalize memRegion (newPtr1 off0) (off - off0) = Z at hold ⊢
  refine Entails.trans (Entails.of_eq (?_ : _ = ((X ∗ Y) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ T ∗ R)))
    (Entails.trans (sepConj_mono_left hold) (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

end Harness.Sha2.SF
