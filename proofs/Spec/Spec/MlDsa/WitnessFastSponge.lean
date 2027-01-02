import Spec.MlDsa.WitnessFastDefs

/-!
# Byte strings as numbers and the numeric SHAKE sponge
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace Spec.MlDsa.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section

/-! ### Little-endian byte strings as numbers -/

theorem nb_length (v n : Nat) : (natToBytesLE v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [natToBytesLE, ih]

theorem ofNat_toNat (b : UInt8) : UInt8.ofNat (b.toNat) = b := by simp

theorem bn_nb (v n : Nat) : bytesToNatLE (natToBytesLE v n) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [natToBytesLE, bytesToNatLE, Nat.mod_one]
  | succ n ih =>
    have h : (UInt8.ofNat (v % 256)).toNat = v % 256 := by simp
    rw [natToBytesLE, bytesToNatLE, ih, h, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem bn_lt (bs : List UInt8) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNatLE]
  | cons b bs ih =>
    have := b.toNat_lt
    rw [bytesToNatLE, List.length_cons, Nat.pow_succ]; omega

theorem nb_bn (bs : List UInt8) : natToBytesLE (bytesToNatLE bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := b.toNat_lt
    rw [bytesToNatLE, List.length_cons, natToBytesLE,
      show (b.toNat + 256 * bytesToNatLE bs) % 256 = b.toNat by omega,
      show (b.toNat + 256 * bytesToNatLE bs) / 256 = bytesToNatLE bs by omega, ih, ofNat_toNat]

theorem nb_ext {bs : List UInt8} {v n : Nat} (hl : bs.length = n) (hv : bytesToNatLE bs = v % 256 ^ n) :
    bs = natToBytesLE v n := by
  rw [← nb_bn bs, ← nb_bn (natToBytesLE v n), nb_length, bn_nb, hv, hl]

theorem nb_mod (v n : Nat) : natToBytesLE (v % 256 ^ n) n = natToBytesLE v n :=
  nb_ext (nb_length _ _) (by rw [bn_nb, Nat.mod_mod])

theorem bn_append (a b : List UInt8) :
    bytesToNatLE (a ++ b) = bytesToNatLE a + 256 ^ a.length * bytesToNatLE b := by
  induction a with
  | nil => simp [bytesToNatLE]
  | cons x a ih =>
    rw [List.cons_append, bytesToNatLE, ih, bytesToNatLE, List.length_cons, Nat.pow_succ, Nat.mul_add,
      ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a.length)]; omega

theorem nb_append (v w n m : Nat) (h : v < 256 ^ n) :
    natToBytesLE v n ++ natToBytesLE w m = natToBytesLE (v + 256 ^ n * w) (n + m) := by
  apply nb_ext
  · simp [nb_length]
  · rw [bn_append, bn_nb, bn_nb, nb_length, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h, Nat.zero_add]

theorem nb_add (v n m : Nat) :
    natToBytesLE v (n + m) = natToBytesLE v n ++ natToBytesLE (v / 256 ^ n) m := by
  rw [← nb_mod v n, nb_append _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.mod_add_div]

theorem nb_take (v n k : Nat) (h : k ≤ n) : (natToBytesLE v n).take k = natToBytesLE v k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [nb_add, List.take_left' (nb_length _ _)]

theorem nb_drop (v n k : Nat) (h : k ≤ n) :
    (natToBytesLE v n).drop k = natToBytesLE (v / 256 ^ k) (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [nb_add, List.drop_left' (nb_length _ _), Nat.add_sub_cancel_left]

theorem nb_slice (v n off len : Nat) (h : off + len ≤ n) :
    slice (natToBytesLE v n) off len = natToBytesLE (v / 256 ^ off) len := by
  rw [slice, nb_drop _ _ _ (by omega), nb_take _ _ _ (by omega)]

theorem nb_get (v n i : Nat) (h : i < n) : (natToBytesLE v n)[i]? = some (UInt8.ofNat (v / 256 ^ i % 256)) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [natToBytesLE]
    | succ i => rw [natToBytesLE, List.getElem?_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul,
        Nat.pow_succ, Nat.mul_comm 256]

/-! ### Sponge -/

theorem bc_eq {α : Type} (b : Bool) (t e : α) : bc b t e = if b = true then t else e := by cases b <;> rfl
theorem bc_ble {α : Type} (a b : Nat) (t e : α) : bc (Nat.ble a b) t e = if a ≤ b then t else e := by
  rw [bc_eq]; by_cases h : a ≤ b <;> simp [h]
theorem bc_beq {α : Type} (a b : Nat) (t e : α) : bc (Nat.beq a b) t e = if a = b then t else e := by
  rw [bc_eq]; by_cases h : a = b <;> simp [h]
@[simp] theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

theorem npow (a b : Nat) : Nat.pow a b = a ^ b := rfl
theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl
theorem nsub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nmul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : Nat) : Nat.div a b = a / b := rfl
theorem nmod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem nsucc (a : Nat) : Nat.succ a = a + 1 := rfl
theorem npred (a : Nat) : Nat.pred a = a - 1 := rfl
theorem nble (a b : Nat) : (Nat.ble a b = true) = (a ≤ b) := by simp
theorem nbeq (a b : Nat) : (Nat.beq a b = true) = (a = b) := by simp

theorem xor_split (b x pos : Nat) (h : b < 256) :
    (b + 256 * x) * 256 ^ pos = (b * 256 ^ pos) ^^^ (x * 256 ^ (pos + 1)) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [two56, two56, Nat.testBit_xor, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    show 256 * x = 2 ^ 8 * x from rfl, add_mul_testBit _ _ _ _ h]
  by_cases h1 : 8 * pos ≤ j
  · by_cases h2 : j - 8 * pos < 8
    · have h3 : ¬ 8 * (pos + 1) ≤ j := by omega
      simp [h1, h2, h3]
    · have h3 : 8 * (pos + 1) ≤ j := by omega
      have h4 : j - 8 * (pos + 1) = j - 8 * pos - 8 := by omega
      have h5 : b.testBit (j - 8 * pos) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)))
      simp only [h1, h2, h3, h4, h5]; simp
  · have h3 : ¬ 8 * (pos + 1) ≤ j := by omega
    simp [h1, h3]

attribute [local irreducible] keccakF1600 kF

theorem absorbByte_lt (rate : Nat) (st : State) (pos : Nat) (b : UInt8) (h : ¬ pos + 1 = rate) :
    absorbByte rate (st, pos) b = (xorByte st pos b, pos + 1) := ite_eq_right h

theorem absorbByte_wrap (rate : Nat) (st : State) (pos : Nat) (b : UInt8) (h : pos + 1 = rate) :
    absorbByte rate (st, pos) b = (keccakF1600 (xorByte st pos b), 0) := ite_eq_left h

theorem absorb_part (rate : Nat) (hr : rate ≤ 200) (bs : List UInt8) (st : State) (pos : Nat)
    (h : pos + bs.length < rate) :
    ∃ st', bs.foldl (absorbByte rate) (st, pos) = (st', pos + bs.length) ∧
      stN st' = stN st ^^^ (bytesToNatLE bs * 256 ^ pos) := by
  induction bs generalizing st pos with
  | nil => exact ⟨st, rfl, by simp [bytesToNatLE]⟩
  | cons b bs ih =>
    rw [List.length_cons] at h
    obtain ⟨st', h1, h2⟩ := ih (xorByte st pos b) (pos + 1) (by omega)
    refine ⟨st', ?_, ?_⟩
    · rw [List.foldl_cons, absorbByte_lt _ _ _ _ (by omega), h1, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    · rw [h2, xorByte_eq _ _ _ (by omega), bytesToNatLE, xor_split _ _ _ b.toNat_lt, Nat.xor_assoc]

theorem absorb_full (rate : Nat) (hr : rate ≤ 200) (bs : List UInt8) (st : State)
    (h : bs.length = rate) (h0 : 0 < rate) :
    ∃ st', bs.foldl (absorbByte rate) (st, 0) = (keccakF1600 st', 0) ∧
      stN st' = stN st ^^^ bytesToNatLE bs := by
  obtain ⟨l, x, rfl⟩ : ∃ l x, bs = l ++ [x] := by
    have hne : bs ≠ [] := by intro e; rw [e] at h; simp at h; omega
    exact ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have hl : l.length = rate - 1 := by rw [List.length_append] at h; simp at h; omega
  obtain ⟨st', h1, h2⟩ := absorb_part rate hr l st 0 (by omega)
  rw [Nat.pow_zero, Nat.mul_one] at h2
  refine ⟨xorByte st' (rate - 1) x, ?_, ?_⟩
  · rw [List.foldl_append, h1, hl, List.foldl_cons, List.foldl_nil, Nat.zero_add, absorbByte_wrap _ _ _ _ (by omega)]
  · rw [xorByte_eq st' (rate - 1) x (by omega), h2, Nat.xor_assoc (stN st)]
    refine congrArg (stN st ^^^ ·) ?_
    show bytesToNatLE l ^^^ _ = _
    rw [bn_append, hl]
    have e : bytesToNatLE [x] = x.toNat := by simp [bytesToNatLE]
    rw [e]
    have hlt := bn_lt l
    rw [hl, two56] at hlt
    apply Nat.eq_of_testBit_eq; intro j
    rw [two56, add_mul_testBit _ _ _ _ hlt, Nat.testBit_xor, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hj : j < 8 * (rate - 1)
    · have : ¬ 8 * (rate - 1) ≤ j := by omega
      simp [hj, this]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 8 * (rate - 1) ≤ j)))]
      have : 8 * (rate - 1) ≤ j := by omega
      simp [hj, this]

theorem absF_eq (r : Nat) (hr : r ≤ 200) (h0 : 0 < r) (fuel : Nat) (bs : List UInt8) (st : State)
    (h : bs.length < fuel) :
    absF r fuel (stN st) (bytesToNatLE bs) bs.length
      = stN (finalize r 0x1f (bs.foldl (absorbByte r) (st, 0))) := by
  induction fuel generalizing bs st with
  | zero => omega
  | succ f ih =>
    show bc _ _ _ = _
    rw [bc_ble, force_eq]
    split
    · next hle =>
      have e : bs = bs.take r ++ bs.drop r := (List.take_append_drop r bs).symm
      have htl : (bs.take r).length = r := by rw [List.length_take]; omega
      have hv : bytesToNatLE bs = bytesToNatLE (bs.take r) + 256 ^ r * bytesToNatLE (bs.drop r) := by
        conv => lhs; rw [e, bn_append, htl]
      have hlt := bn_lt (bs.take r)
      rw [htl] at hlt
      obtain ⟨st', h1, h2⟩ := absorb_full r hr (bs.take r) st htl h0
      have ih' := ih (bs.drop r) (keccakF1600 st') (by rw [List.length_drop]; omega)
      rw [List.length_drop] at ih'
      conv => rhs; rw [e, List.foldl_append, h1]
      rw [← ih', nmod, ndiv, npow, nxor, hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, Nat.zero_add, ← h2, kF_eq]
      rfl
    · next hle =>
      obtain ⟨st', h1, h2⟩ := absorb_part r hr bs st 0 (by omega)
      rw [h1, finalize]
      simp only [Nat.zero_add]
      rw [← kF_eq, xorByte_eq _ _ _ (by omega), xorByte_eq _ _ _ (by omega), h2, Nat.pow_zero, Nat.mul_one]
      rfl

theorem stN_zero : stN State.zero = 0 := by decide

theorem initF_eq (r : Nat) (hr : r ≤ 200) (h0 : 0 < r) (V n : Nat) :
    initF r V n = stN (finalize r shakeDomainSep (absorb r (natToBytesLE V n))) := by
  have := absF_eq r hr h0 (n + 1) (natToBytesLE V n) State.zero (by rw [nb_length]; omega)
  rw [nb_length, bn_nb, stN_zero] at this
  exact this

theorem squeeze_part (r : Nat) (a : State) (pos n : Nat) (h : pos + n ≤ r) :
    bytesToNatLE (squeeze r a pos n) = stN a / 256 ^ pos % 256 ^ n := by
  induction n generalizing pos with
  | zero => simp [squeeze, bytesToNatLE, Nat.mod_one]
  | succ n ih =>
    rw [squeeze, ite_eq_right (by omega)]
    simp only
    rw [bytesToNatLE, ih _ (by omega), extractByte_eq, Nat.pow_succ 256 n, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul,
      Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    simp

theorem squeeze_split (r : Nat) (a : State) (pos k m : Nat) (h : pos + k = r) :
    squeeze r a pos (k + m) = squeeze r a pos k ++ squeeze r a r m := by
  induction k generalizing pos with
  | zero => simp only [Nat.add_zero] at h; subst h; simp [squeeze]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, squeeze, squeeze, ite_eq_right (by omega)]
    simp only
    rw [ih _ (by omega), List.cons_append]

theorem squeeze_wrap (r : Nat) (h0 : 0 < r) (a : State) (m : Nat) :
    squeeze r a r m = squeeze r (keccakF1600 a) 0 m := by
  cases m with
  | zero => rfl
  | succ m => rw [squeeze, squeeze, ite_eq_left rfl, ite_eq_right (by omega)]

theorem sqF_eq (r : Nat) (h0 : 0 < r) (fuel : Nat) (a : State) (n : Nat) (h : n < fuel) :
    sqF r fuel (stN a) n = bytesToNatLE (squeeze r a 0 n) := by
  induction fuel generalizing a n with
  | zero => omega
  | succ f ih =>
    show bc _ _ _ = _
    rw [bc_ble, force_eq]
    split
    · next hle => rw [squeeze_part _ _ _ _ (by omega)]; simp [nmod]
    · next hle =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
      rw [squeeze_split _ _ _ _ _ (Nat.zero_add r), squeeze_wrap r h0, bn_append, squeeze_length,
        squeeze_part _ _ _ _ (by omega), kF_eq, nsub, Nat.add_sub_cancel_left, ← ih _ _ (by omega)]
      simp only [nmod, npow, nadd, nmul, Nat.pow_zero, Nat.div_one]
      rfl

theorem shF_eq (V n m : Nat) : shake256 (natToBytesLE V n) m = natToBytesLE (shF V n m) m := by
  apply nb_ext (shake256_length _ _)
  rw [shF, force_eq, initF_eq 136 (by decide) (by decide), sqF_eq 136 (by decide) _ _ _ (Nat.lt_succ_self m)]
  rw [Nat.mod_eq_of_lt]
  · rfl
  · have := bn_lt (squeeze 136 (finalize 136 shakeDomainSep (absorb 136 (natToBytesLE V n))) 0 m)
    rwa [squeeze_length] at this

theorem shF_lt (V n m : Nat) : shF V n m < 256 ^ m := by
  rw [shF, force_eq, initF_eq 136 (by decide) (by decide), sqF_eq 136 (by decide) _ _ _ (Nat.lt_succ_self m)]
  have := bn_lt (squeeze 136 (finalize 136 shakeDomainSep (absorb 136 (natToBytesLE V n))) 0 m)
  rwa [squeeze_length] at this

end

end Spec.MlDsa.WitnessFast
