import Release.Advance

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
namespace SlhKeygenRelease.Advance
open Sponge Batch Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def input (t : State) (a : Adrs) (msg : Bytes) :=
  mix t 16 ((a.bytes ++ msg).map (fun b => (⟨b.toBitVec⟩ : U8)))

theorem input_fold (t : State) (a : Adrs) (msg : Bytes) (hm : msg.length = 16) :
    (a.bytes ++ msg).foldl (absorbByte 136) (t,16) = (input t a msg,64) := by
  let xs := (a.bytes ++ msg).map (fun b => (⟨b.toBitVec⟩ : U8))
  have hl : xs.length = 48 := by simp [xs,hm,Adrs.bytes,Spec.Fips205.toByte]
  have he : xs.map Wire.byte = a.bytes ++ msg := by simp [xs,Function.comp_def,Wire.byte]
  rw [← he,fold_mix _ _ _ (by decide) (by omega),ite_eq_right (by omega),hl]
  rfl

theorem input_view (t : State) (a : Adrs) (msg : Bytes) (hm : msg.length = 16)
    (j : Nat) (hj : j < 200) :
    atByte (input t a msg) j = if h : 16 ≤ j ∧ j < 64 then
      atByte t j ^^^ ((a.bytes ++ msg)[j-16]'(by simp [Adrs.bytes,Spec.Fips205.toByte,hm];omega)).toBitVec
    else atByte t j := by
  have hl : (a.bytes ++ msg).length = 48 := by simp [hm,Adrs.bytes,Spec.Fips205.toByte]
  unfold input
  rw [mix_get _ _ _ (by rw [List.length_map,hl];decide) _ hj]
  by_cases h : 16 ≤ j ∧ j < 64
  · rw [dite_eq_left h,dite_eq_left (by rw [List.length_map,hl];omega)]
    simp only [List.getElem_map]
  · rw [dite_eq_right h,dite_eq_right (by rw [List.length_map,hl];omega)]

theorem stamp (a : Adrs) (n : Nat) (hn : n < 256) :
    ({a with word3 := n} : Adrs).bytes =
      ((a.bytes.take 28) ++ [0,0,0]) ++ [UInt8.ofNat n] := by
  let pre := Spec.Fips205.toByte a.layer 4 ++ Spec.Fips205.toByte a.tree 12 ++
    Spec.Fips205.toByte a.typ 4 ++ Spec.Fips205.toByte a.keypair 4 ++ Spec.Fips205.toByte a.word2 4
  have hl : pre.length = 28 := by simp [pre,Spec.Fips205.toByte]
  have e : Spec.Fips205.toByte n 4 = [0,0,0,UInt8.ofNat n] := by
    simp [Spec.Fips205.toByte,List.range_succ,Nat.shiftRight_eq_div_pow,
      show n / 16777216 = 0 by omega, show n / 65536 = 0 by omega, show n / 256 = 0 by omega,
      Nat.mod_eq_of_lt hn]
  change pre ++ Spec.Fips205.toByte n 4 =
    ((pre ++ Spec.Fips205.toByte a.word3 4).take 28 ++ _) ++ _
  rw [List.take_left' hl,e,List.append_assoc]; rfl

theorem squeeze_get (s : State) (n p j : Nat) (h : p+n ≤ 136) (hj : j < n) :
    ((squeeze 136 s p n)[j]'(by rw [squeeze_length];omega)).toBitVec = atByte s (p+j) := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    simp only [squeeze,show p ≠ 136 by omega,↓reduceIte]
    cases j with
    | zero => rw [List.getElem_cons_zero,← extract];rfl
    | succ j =>
      rw [List.getElem_cons_succ,show p + j.succ = p+1+j by omega]
      exact ih _ _ (by omega) (by omega)

theorem high_byte : (1#64 <<< (56:Nat)).toNat = 2^56 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  decide

theorem bump_nat (x j : Nat) (hj : j < 8) :
    (x + 2^56) % 2^64 / 2^(8*j) % 256 =
      if j = 7 then (x / 2^(8*j) % 256 + 1) % 256 else x / 2^(8*j) % 256 := by
  have em (x : Nat) (h : j ≤ 7) :
      x % 2^64 / 2^(8*j) % 256 = x / 2^(8*j) % 256 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x]
    rw [Nat.mod_mod_of_dvd]
    rw [show 256 = 2^8 by decide,← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  by_cases e : j = 7
  · subst j
    rw [ite_eq_left rfl, em _ le_rfl]
    rw [show 8*7 = 56 by decide, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.mod_add_mod]
  · rw [ite_eq_right e, em _ (by omega), ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x]
    have hd : 2^(8*j) * 256 ∣ 2^56 := by
      rw [show 256 = 2^8 by decide,← Nat.pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]

theorem bump_byte (w : Spec.Keccak.Lane) (j : Nat) (hj : j < 8) :
    octet (w + (1#64 <<< 56)) j =
      if j = 7 then octet w j + 1 else octet w j := by
  apply BitVec.eq_of_toNat_eq
  unfold octet
  rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_add,high_byte,
    Nat.shiftRight_eq_div_pow,show 2^8 = 256 by decide,bump_nat w.toNat j hj]
  split <;> simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]; rfl

theorem update_view (s y : State) (j : Nat) (hj : j < 200) :
    atByte (update s y) j =
      if 48 ≤ j ∧ j < 64 then atByte y (j-48)
      else if j = 47 then atByte s j + 1 else atByte s j := by
  have e : update s y = ((s.set 5 (s.l5 + (1#64 <<< 56))).set 6 y.l0).set 7 y.l1 := by
    simp only [update,State.set]
  unfold atByte
  rw [e,get_set _ _ _ _ (by decide) (by omega),get_set _ _ _ _ (by decide) (by omega),
    get_set _ _ _ _ (by decide) (by omega)]
  by_cases h : 48 ≤ j ∧ j < 64
  · rw [ite_eq_left h,show (j-48)%8 = j%8 by omega]
    by_cases h' : j < 56
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),show (j-48)/8 = 0 by omega];rfl
    · rw [ite_eq_left (by omega),show (j-48)/8 = 1 by omega];rfl
  · rw [ite_eq_right h,ite_eq_right (by omega : ¬ j/8 = 7),ite_eq_right (by omega : ¬ j/8 = 6)]
    by_cases eq : j/8 = 5
    · rw [ite_eq_left eq,bump_byte _ _ (by omega),eq]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right eq,ite_eq_right (by omega)]

end SlhKeygenRelease.Advance
