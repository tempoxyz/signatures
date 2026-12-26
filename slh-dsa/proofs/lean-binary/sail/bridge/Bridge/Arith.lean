import Bridge.Sim
/-!
# Arithmetic: Sail `AddWithCarry` agrees with the hand model's `awc`
-/

open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary

namespace Bridge

theorem awc_fst (x y : BitVec w) (c : BitVec 1) :
    (AddWithCarry x y c).1 = BitVec.ofNat w (x.toNat + y.toNat + c.toNat) := by
  simp only [AddWithCarry, integer_subrange, get_slice_int, Sail.BitVec.length]
  rw [show ((x.toNat : Int) + (y.toNat : Int) + (c.toNat : Int)) = ((x.toNat + y.toNat + c.toNat : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ w))]
    rw [Nat.sub_add_cancel hw, Nat.mod_mod, Nat.mod_mod]

theorem awc_eq (x y : BitVec w) (b : Bool) :
    (AddWithCarry x y (setFlag b)).1 = (awc x y b).1 := by
  rw [awc_fst]; cases b <;> simp [awc, setFlag]

theorem ob (a : Bool) :
    BitVec.ofBoolListBE (List.map (fun x : BitVec 1 => x[0]) [BitVec.ofBool a]) = if a = true then 1#1 else 0#1 := by
  cases a <;> decide

theorem awc_flags (x y : BitVec w) (b : Bool) (hw : 0 < w) :
    (AddWithCarry x y (setFlag b)).2 =
      setFlag (awc x y b).2.1 ++ setFlag (awc x y b).2.2.1 ++ setFlag (awc x y b).2.2.2.1 ++ setFlag (awc x y b).2.2.2.2 := by
  have h1 := awc_eq x y b
  simp only [AddWithCarry, Sail.BitVec.length] at h1 ⊢
  rw [h1]
  generalize hr : (awc x y b) = r at *
  obtain ⟨res, n, z, c, v⟩ := r
  simp only [awc] at hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hres, hn, hz, hc, hv⟩ := hr
  subst hres hn hz hc hv
  have hm : (BitVec.join1 [BitVec.access (BitVec.ofNat w (x.toNat + y.toNat + (if b then 1 else 0))) ((w:Int) - 1).toNat]) = setFlag (BitVec.ofNat w (x.toNat + y.toNat + (if b then 1 else 0))).msb := by
    simp [BitVec.join1, BitVec.access, setFlag, BitVec.msb_eq_getLsbD_last]
    have : ((w:Int) - 1).toNat = w - 1 := by omega
    rw [this]
    have hb : ∀ v : BitVec w, BitVec.ofBoolListBE (List.map (fun x => x[0]) [BitVec.ofBool v[w - 1]!]) = if v.getLsbD (w - 1) = true then 1#1 else 0#1 := by
      intro v
      rw [getElem!_pos v (w-1) (by omega), ← BitVec.getLsbD_eq_getElem]
      exact ob _
    cases b <;> simp [hb]
  rw [hm]
  have hx := x.isLt; have hy := y.isLt
  cases b
  · simp [setFlag, IsZero, BitVec.zero, Sail.BitVec.length]
    by_cases hC : 2 ^ w ≤ x.toNat + y.toNat
    · have h2 : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2^w := by
        rw [Nat.mod_eq_sub_mod hC, Nat.mod_eq_of_lt (by omega)]
      have hne : ¬ (x.toNat + y.toNat - 2^w = ((x.toNat:Int) + y.toNat).toNat) := by omega
      simp [h2, hC, hne]
    · have h2 : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat := Nat.mod_eq_of_lt (by omega)
      have heq : x.toNat + y.toNat = ((x.toNat:Int) + y.toNat).toNat := by omega
      simp [h2, hC, ← heq]
  · simp [setFlag, IsZero, BitVec.zero, Sail.BitVec.length]
    by_cases hC : 2 ^ w ≤ x.toNat + y.toNat + 1
    · have h2 : (x.toNat + y.toNat + 1) % 2 ^ w = x.toNat + y.toNat + 1 - 2^w := by
        rw [Nat.mod_eq_sub_mod hC, Nat.mod_eq_of_lt (by omega)]
      have hne : ¬ (x.toNat + y.toNat + 1 - 2^w = ((x.toNat:Int) + y.toNat + 1).toNat) := by omega
      simp [h2, hC, hne]
    · have h2 : (x.toNat + y.toNat + 1) % 2 ^ w = x.toNat + y.toNat + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : x.toNat + y.toNat + 1 = ((x.toNat:Int) + y.toNat + 1).toNat := by omega
      simp [h2, hC, ← heq]
theorem awc_eq0 (x y : BitVec w) : (AddWithCarry x y 0#1).1 = (awc x y false).1 := awc_eq x y false
theorem awc_eq1 (x y : BitVec w) : (AddWithCarry x y 1#1).1 = (awc x y true).1 := awc_eq x y true
theorem awc_flags0 (x y : BitVec w) (hw : 0 < w) : (AddWithCarry x y 0#1).2 =
      setFlag (awc x y false).2.1 ++ setFlag (awc x y false).2.2.1 ++ setFlag (awc x y false).2.2.2.1 ++ setFlag (awc x y false).2.2.2.2 :=
  awc_flags x y false hw
theorem awc_flags1 (x y : BitVec w) (hw : 0 < w) : (AddWithCarry x y 1#1).2 =
      setFlag (awc x y true).2.1 ++ setFlag (awc x y true).2.2.1 ++ setFlag (awc x y true).2.2.2.1 ++ setFlag (awc x y true).2.2.2.2 :=
  awc_flags x y true hw

@[simp] theorem extractLsb_63_0 (x : BitVec 64) : BitVec.extractLsb 63 0 x = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb, BitVec.extractLsb']

@[simp] theorem addInt4 (x : BitVec 64) : BitVec.addInt x 4 = x + 4#64 := rfl

@[simp] theorem bv_getElem! (x : BitVec w) (i : Nat) : x[i]! = x.getLsbD i := by
  by_cases h : i < w
  · rw [getElem!_pos x i h, BitVec.getLsbD_eq_getElem]
  · rw [getElem!_neg x i h, BitVec.getLsbD_of_ge x i (by omega)]; rfl

@[simp] theorem ofBoolListBE_one (a : Bool) :
    BitVec.ofBoolListBE (List.map (fun x : BitVec 1 => x[0]) [BitVec.ofBool a]) = if a = true then 1#1 else 0#1 :=
  ob a

theorem nzcv_n (n z c v : Bool) :
    BitVec.extractLsb 3 3 (setFlag n ++ setFlag z ++ setFlag c ++ setFlag v) = setFlag n := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide
theorem nzcv_z (n z c v : Bool) :
    BitVec.extractLsb 2 2 (setFlag n ++ setFlag z ++ setFlag c ++ setFlag v) = setFlag z := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide
theorem nzcv_c (n z c v : Bool) :
    BitVec.extractLsb 1 1 (setFlag n ++ setFlag z ++ setFlag c ++ setFlag v) = setFlag c := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide
theorem nzcv_v (n z c v : Bool) :
    BitVec.extractLsb 0 0 (setFlag n ++ setFlag z ++ setFlag c ++ setFlag v) = setFlag v := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide

/-- Sail's 32-bit register read slice is the hand model's `setWidth 32`. -/
theorem extractLsb_31_0' (x : BitVec 64) : BitVec.extractLsb 31 0 x = x.setWidth 32 := by
  ext i hi; simp
/-- `extractLsb` is `extractLsb'` with an explicit width. -/
theorem extractLsb_gen (x : BitVec w) (hi lo : Nat) : BitVec.extractLsb hi lo x = BitVec.extractLsb' lo (hi - lo + 1) x := rfl
/-- ADRP's page base: clearing PC[11:0]. -/
theorem upd_pc_page (x : BitVec 64) : Sail.BitVec.updateSubrange x 11 0 0#12 = x &&& 18446744073709547520#64 := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  ext i hi
  simp [Bool.and_comm]

/-- Sail's \`BitVec <<< Int\` by a literal zero is the identity. -/
@[simp] theorem shl_int_zero (x : BitVec w) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  simp

end Bridge
