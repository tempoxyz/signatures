import Release.Keccak
import Release.Wire

open Aeneas Aeneas.Std Result Spec.Keccak
namespace SlhKeygenRelease.Sponge

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Buffer := Array U64 25#usize
abbrev Block := Array U8 136#usize

theorem success {α : Type} {r : Result α} {p : α → Prop} (h : Std.WP.spec r p) :
    ∃ v, r = ok v ∧ p v := by
  cases r with
  | ret v => exact ⟨v, rfl, (Std.WP.spec_ok v).mp h⟩
  | vis ev k => exact False.elim ((Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Std.WP.spec_div.mp h)

theorem lane (a : Buffer) (i : Nat) (hi : i < 25) :
    (state a).get i = (a.val[i]'(by rw [a.property]; exact hi)).bv := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem get_set (s : State) (i j : Nat) (x : Lane) (hi : i < 25) (hj : j < 25) :
    (s.set i x).get j = if j = i then x else s.get j := by
  have set : (words (s.set i x)).val = (words s).val.set i ⟨x⟩ := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have get (t : State) := lane (words t) j hj
  simp only [state_words] at get
  rw [get (s.set i x), get s]
  simp only [set, List.getElem_set]
  split <;> simp_all only [eq_comm, ↓reduceIte]

def octet (x : Lane) (k : Nat) : BitVec 8 := (x >>> (8 * k)).setWidth 8

def atByte (s : State) (j : Nat) := octet (s.get (j / 8)) (j % 8)

theorem extract (s : State) (j : Nat) :
    UInt8.ofBitVec (atByte s j) = extractByte s j := by
  apply UInt8.toNat_inj.mp
  unfold extractByte
  rw [UInt8.toNat_ofNat']
  change ((s.get (j/8) >>> (8*(j%8))).setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth]; simp

theorem atByte_ext (s t : State) (h : ∀ j, j < 200 → atByte s j = atByte t j) :
    s = t := by
  suffices words s = words t by rw [← state_words s, this, state_words]
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  intro i hi _
  have hi' : i < 25 := by simpa using hi
  apply UScalar.eq_of_val_eq
  suffices s.get i = t.get i by
    have e := lane (words s) i hi'
    have f := lane (words t) i hi'
    rw [state_words] at e f
    exact congrArg BitVec.toNat (e.symm.trans (this.trans f))
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  have e := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) (h (8 * i + k / 8) (by omega))
  simpa only [atByte, octet, show (8*i + k/8)/8 = i by omega,
    show (8*i + k/8)%8 = k/8 by omega, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show k % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (k/8) + k%8 = k by omega] using e

theorem atByte_xor (s : State) (p j : Nat) (b : U8) (hp : p < 136) (hj : j < 200) :
    atByte (xorByte s p (Wire.byte b)) j =
      if j = p then atByte s j ^^^ b.bv else atByte s j := by
  have cast : BitVec.ofNat 64 (Wire.byte b).toNat = b.bv.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl
  unfold atByte xorByte
  rw [get_set _ _ _ _ (by omega) (by omega), cast]
  by_cases he : j / 8 = p / 8
  · rw [ite_eq_left he]
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro k hk
    by_cases h : j = p
    · subst j
      simp [octet, hk, show 8 * (p % 8) + k < 64 by omega]
    rw [ite_eq_right h, he]
    by_cases hl : j < p
    · simp [octet, hk, show 8 * (j%8) + k < 8 * (p%8) by omega]
    · have hz : b.bv.getLsbD (8 * (j % 8) + k - 8 * (p % 8)) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      simp [octet, hk, hz]
  · rw [ite_eq_right he, ite_eq_right (by omega)]

theorem toByte (w : U64) (k : Nat) (hk : k < 8) :
    ((core.num.U64.to_le_bytes w).val[k]'(by simp; omega)).bv = octet w.bv k := by
  simp only [core.num.U64.to_le_bytes, Array.from_val, List.getElem_map]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by omega)]
  simp [octet]; rfl

theorem fromByte (a : Array U8 8#usize) (k : Nat) (hk : k < 8) :
    octet (core.num.U64.from_le_bytes a).bv k = (a.val[k]'(by simp; omega)).bv := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  have e := BitVec.fromLEBytes_getElem (a.val.map U8.bv) (8*k+j) (by simp; omega)
  simp only [List.getElem_map, show (8*k+j)/8 = k by omega, show (8*k+j)%8 = j by omega] at e
  simp only [octet, U64.bv, BitVec.getLsbD_setWidth, hj, decide_true,
    Bool.true_and, BitVec.getLsbD_ushiftRight, core.num.U64.from_le_bytes, BitVec.getLsbD_cast]
  exact e

theorem view (a : Buffer) :
    ∃ b : Block, Mono.le_word_bytes 136#usize a = ok b ∧
      ∀ j (hj : j < 136), (b.val[j]'(by simp; omega)).bv = atByte (state a) j := by
  unfold Mono.le_word_bytes
  rw [dite_eq_left (by decide)]
  refine ⟨_, rfl, ?_⟩
  intro j hj
  simp only [Array.from_val, List.getElem_ofFn]
  rw [toByte _ _ (by omega), atByte, lane _ _ (by omega)]

theorem view_mut (a : Buffer) :
    ∃ (b : Block) (back : Block → Buffer), Mono.le_word_bytes_mut 136#usize a = ok (b, back) ∧
      (∀ j (hj : j < 136), (b.val[j]'(by simp; omega)).bv = atByte (state a) j) ∧
      ∀ (c : Block) j, j < 200 → atByte (state (back c)) j =
        if h : j < 136 then (c.val[j]'(by simp; omega)).bv else atByte (state a) j := by
  obtain ⟨b, he, hb⟩ := view a
  unfold Mono.le_word_bytes_mut
  rw [he, bind_ok]
  refine ⟨b, _, rfl, hb, ?_⟩
  intro c j hj
  unfold atByte
  rw [lane _ _ (by omega), lane _ _ (by omega)]
  simp only [Array.from_val, List.getElem_ofFn]
  by_cases h : j < 136
  · rw [dite_eq_left h, dite_eq_left (by simp; omega), fromByte _ _ (by omega)]
    simp only [Array.from_val, List.getElem_ofFn, show 8 * (j / 8) + j % 8 = j by omega]
  · rw [dite_eq_right h, dite_eq_right (by simp; omega)]

/-- Byte updates within one rate block, before any boundary permutation. -/
def mix (s : State) (p : Nat) : List U8 → State
  | [] => s
  | x :: xs => mix (xorByte s p (Wire.byte x)) (p+1) xs

theorem mix_get (s : State) (p : Nat) (xs : List U8) (h : p + xs.length ≤ 136)
    (j : Nat) (hj : j < 200) :
    atByte (mix s p xs) j = if hx : p ≤ j ∧ j - p < xs.length then
      atByte s j ^^^ xs[j-p].bv else atByte s j := by
  induction xs generalizing s p with
  | nil => simp [mix]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [mix, ih _ _ (by omega), atByte_xor _ _ _ _ (by omega) hj]
    by_cases eq : j = p
    · subst j; simp
    rw [ite_eq_right eq]
    by_cases e : p+1 ≤ j ∧ j-(p+1) < xs.length
    · rw [dite_eq_left e, dite_eq_left (by simp; omega)]
      simp only [show j - p = j - (p+1) + 1 by omega, List.getElem_cons_succ]
    · rw [dite_eq_right e, dite_eq_right (by simp; omega)]

theorem fold_mix (s : State) (p : Nat) (xs : List U8) (hp : p < 136)
    (h : p + xs.length ≤ 136) :
    (xs.map Wire.byte).foldl (absorbByte 136) (s, p) =
      if p + xs.length = 136 then (keccakF1600 (mix s p xs), 0)
      else (mix s p xs, p + xs.length) := by
  induction xs generalizing s p with
  | nil => simp [mix, Nat.ne_of_lt hp]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    simp only [List.map_cons, List.foldl_cons, absorbByte, mix, List.length_cons]
    by_cases eq : p + 1 = 136
    · have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [e, eq, mix]
    · rw [ite_eq_right eq, ih _ _ (by omega) (by omega), show p+1+xs.length = p+(xs.length+1) by omega]

end SlhKeygenRelease.Sponge
