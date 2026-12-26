import RpqBinary.Model
import RpqBinary.Program

/-!
# Lemmas for symbolic execution of the model

Bit-vector identities, \`AddWithCarry\` in closed form, read-over-write for the
little-endian byte memory, and the \`Runs\` judgement the proofs are stated in.
No \`sorry\`, \`axiom\`, \`native_decide\` or \`bv_decide\`.
-/

namespace RpqBinary

/-! ## Registers -/

theorem upd_apply {α : Type} (f : Nat → α) (i : Nat) (x : α) (j : Nat) :
    upd f i x j = if j = i then x else f j := rfl

theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) : upd f i x j = f j := by
  simp [upd, h]

/-! ## Bit vectors -/

theorem sw_zero (m n : Nat) : BitVec.setWidth m (0 : BitVec n) = 0 := by
  simp

theorem add_left_comm' {w : Nat} (x y z : BitVec w) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

theorem zero_or' {w : Nat} (x : BitVec w) : (0 : BitVec w) ||| x = x := by
  simp

theorem ex_lo {n m : Nat} (a : BitVec n) (b : BitVec m) : (a ++ b).extractLsb' 0 m = b := by
  ext i hi; simp; rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem]

theorem ex_hi {n m : Nat} (a : BitVec n) (b : BitVec m) : (a ++ b).extractLsb' m n = a := by
  ext i hi; simp; rw [BitVec.getLsbD_append]; simp [hi, BitVec.getLsbD_eq_getElem]

theorem extr_ror (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (x ++ x).extractLsb' k 32 = x.rotateRight k := by
  ext i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp only [BitVec.getElem_rotateRight, Nat.mod_eq_of_lt hk]
  split <;> split
  · rw [BitVec.getLsbD_eq_getElem]
  · omega
  · omega
  · have e : k + i - 32 = i - (32 - k) := by omega
    rw [BitVec.getLsbD_eq_getElem (by omega)]; simp [e]

theorem ch_eq (x y z : BitVec 32) : (x &&& y) ||| (z &&& ~~~x) = (x &&& y) ^^^ (~~~x &&& z) := by
  ext i hi; simp; cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem maj_eq (a b c : BitVec 32) :
    (a &&& (c ^^^ b)) ^^^ (c &&& b) = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  ext i hi; simp; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem rev_bytes (b0 b1 b2 b3 : BitVec 8) :
    (((b3 ++ b2 ++ b1 ++ b0 : W32).extractLsb' 0 8 ++ (b3 ++ b2 ++ b1 ++ b0 : W32).extractLsb' 8 8 ++
      (b3 ++ b2 ++ b1 ++ b0 : W32).extractLsb' 16 8 ++ (b3 ++ b2 ++ b1 ++ b0 : W32).extractLsb' 24 8) : W32)
      = b0 ++ b1 ++ b2 ++ b3 := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb'] <;> simp

theorem sw32 (x : W32) : (x.setWidth 64).setWidth 32 = x := by simp

theorem moviImm_zero : moviImm 0 = 0#64 := by decide

/-! ## AddWithCarry -/

theorem sub_eq_zero_iff' {w : Nat} (x y : BitVec w) : x - y = 0#w ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using this
  · rintro rfl; simp

theorem addSubW_add {w : Nat} (x y : BitVec w) :
    addSubW x y false = (x + y, (x + y).msb, decide (x + y = 0#w), decide (2 ^ w ≤ x.toNat + y.toNat),
      (awc x y false).2.2.2.2) := by
  have hr : BitVec.ofNat w (x.toNat + y.toNat + 0) = x + y := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [addSubW, awc, Bool.false_eq_true, ite_false, hr]
  simp

theorem addSubW_sub {w : Nat} (x y : BitVec w) :
    addSubW x y true = (x - y, (x - y).msb, decide (x = y), decide (y.toNat ≤ x.toNat),
      (awc x (~~~y) true).2.2.2.2) := by
  have hy := y.isLt
  have e : x.toNat + (~~~y).toNat + 1 = x.toNat + (2 ^ w - y.toNat) := by
    rw [BitVec.toNat_not]; omega
  have hr : BitVec.ofNat w (x.toNat + (~~~y).toNat + 1) = x - y := by
    apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_sub]; simp; congr 1; omega
  have hc : (x.toNat + (~~~y).toNat + 1 ≥ 2 ^ w) ↔ y.toNat ≤ x.toNat := by rw [e]; omega
  simp only [addSubW, awc, ite_true, hr, sub_eq_zero_iff', Prod.mk.injEq, true_and]
  exact ⟨decide_eq_decide.mpr hc, trivial⟩

/-! ## Memory -/

/-- The four bytes at \`b\` and the four at \`a\` do not overlap. -/
def Disj (a b : W64) : Prop := 4 ≤ (b - a).toNat ∧ (b - a).toNat ≤ 2 ^ 64 - 4

theorem write8_ne (m : Mem) (a x : W64) (v : BitVec 8) (h : x ≠ a) : write8 m a v x = m x := by
  simp [write8, h]

theorem write32_apply_out (m : Mem) (a x : W64) (v : W32) (h : 4 ≤ (x - a).toNat) :
    write32 m a v x = m x := by
  unfold write32
  have h0 : x ≠ a := by intro e; subst e; simp at h
  have h1 : x ≠ a + 1#64 := by intro e; subst e; simp at h; omega
  have h2 : x ≠ a + 2#64 := by intro e; subst e; simp at h; omega
  have h3 : x ≠ a + 3#64 := by intro e; subst e; simp at h; omega
  simp [write8, h0, h1, h2, h3]

theorem read32_write32_same (m : Mem) (a : W64) (v : W32) : read32 (write32 m a v) a = v := by
  unfold read32 write32
  have n10 : a + 1#64 ≠ a := by bv_omega
  have n20 : a + 2#64 ≠ a := by bv_omega
  have n30 : a + 3#64 ≠ a := by bv_omega
  have n21 : a + 2#64 ≠ a + 1#64 := by bv_omega
  have n31 : a + 3#64 ≠ a + 1#64 := by bv_omega
  have n32 : a + 3#64 ≠ a + 2#64 := by bv_omega
  simp only [write8, n10, n20, n30, n21, n31, n32, if_true, if_false]
  ext i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb'] <;> simp

theorem read32_write32_disj (m : Mem) (a b : W64) (v : W32) (h : Disj a b) :
    read32 (write32 m a v) b = read32 m b := by
  unfold read32
  obtain ⟨h1, h2⟩ := h
  rw [write32_apply_out _ _ _ _ (by bv_omega), write32_apply_out _ _ _ _ (by bv_omega),
    write32_apply_out _ _ _ _ (by bv_omega), write32_apply_out _ _ _ _ (by bv_omega)]

theorem read32_congr (m m' : Mem) (a : W64)
    (h : ∀ j : Nat, j < 4 → m (a + BitVec.ofNat 64 j) = m' (a + BitVec.ofNat 64 j)) :
    read32 m a = read32 m' a := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp at h0 h1 h2 h3
  simp [read32, h0, h1, h2, h3]

theorem add_sub_add_left' (x a b : W64) : (x + a) - (x + b) = a - b := by bv_omega
theorem add_sub_self_left' (x a : W64) : (x + a) - x = a := by bv_omega
theorem self_sub_add_left' (x b : W64) : x - (x + b) = 0#64 - b := by bv_omega

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

/-- Stores and loads at constant offsets from one base are disjoint when the
offsets are. -/
theorem disj_add (F a b : W64) (h : Disj a b) : Disj (F + a) (F + b) := by
  unfold Disj at *; rw [add_sub_add_left']; exact h
theorem disj_add0l (F b : W64) (h : Disj 0#64 b) : Disj F (F + b) := by
  unfold Disj at *; rw [add_sub_self_left']; simpa using h
theorem disj_add0r (F a : W64) (h : Disj a 0#64) : Disj (F + a) F := by
  unfold Disj at *; rw [self_sub_add_left']; exact h

theorem write32_outside (m : Mem) (F c x : W64) (len : Nat) (v : W32)
    (hx : len ≤ (x - F).toNat) (hc : c.toNat + 4 ≤ len) (hl : len ≤ 2 ^ 64 - 4) :
    write32 m (F + c) v x = m x := by
  apply write32_apply_out; bv_omega
theorem write32_outside' (m : Mem) (F lo c x : W64) (len : Nat) (v : W32)
    (hx : len ≤ (x - (F + lo)).toNat) (hc1 : lo.toNat ≤ c.toNat) (hc2 : c.toNat + 4 ≤ lo.toNat + len)
    (hl : lo.toNat + len ≤ 2 ^ 64 - 4) :
    write32 m (F + c) v x = m x := by
  apply write32_apply_out; bv_omega
theorem write32_outside0 (m : Mem) (F x : W64) (len : Nat) (v : W32)
    (hx : len ≤ (x - F).toNat) (hc : 4 ≤ len) (hl : len ≤ 2 ^ 64 - 4) :
    write32 m F v x = m x := by
  apply write32_apply_out; bv_omega

end RpqBinary
