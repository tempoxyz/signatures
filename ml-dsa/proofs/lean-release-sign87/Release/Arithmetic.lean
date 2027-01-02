import Release.Wire

/-! Arithmetic and array lemmas for the extracted signing path. -/

namespace MlRelease87.DecodeStrict
open MlRelease87.Wire
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a

def wire {n : Usize} (a : Array Std.U8 n) := a.val.map byte

theorem wire_injective {n : Usize} : Function.Injective (@wire n) := by
  intro a b h
  apply (Array.eq_iff a b).mpr
  refine (show Function.Injective (List.map byte) from List.map_injective_iff.mpr ?_) h
  intro x y he
  have hb : x.bv = y.bv := by simpa [byte] using congrArg UInt8.toBitVec he
  cases x; cases y; simp_all

theorem cast_byte (b : Std.U8) : (core.convert.num.FromUsizeU8.from b).val = b.val := by
  unfold core.convert.num.FromUsizeU8.from
  simp only [UScalar.val, BitVec.toNat_setWidth]
  have hb : b.val < 256 := by scalar_tac
  have hpow : 256 ≤ 2 ^ System.Platform.numBits := by scalar_tac
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb hpow)

theorem iter_nil {T : Type} (s : Slice T) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  have hi : ¬ i < s.len.val := by
    have h0 := congrArg List.length h
    rw [List.length_drop, List.length_nil] at h0
    simp [Slice.len]; omega
  unfold core.slice.iter.IteratorSliceIter.next
  exact dite_eq_right hi

theorem iter_cons {T : Type} (s : Slice T) (i : Nat) (x : T) (xs : List T)
    (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some x, ⟨s, i + 1⟩) ∧
    s.val.drop (i+1) = xs := by
  have hi : i < s.val.length := by
    have := congrArg List.length h
    rw [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
  refine ⟨?_, h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next, hi]
  exact h.1

theorem slice_index_range_ok (sl : Slice Std.U8) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range sl { start := lo, «end» := hi } = ok sub ∧
      sub.val = (sl.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  simp only [hle', hhi, and_self, ↓reduceIte, List.slice]
  exact ⟨_, rfl, Slice.from_val _ _⟩

theorem array_index_range_ok {N : Usize} (a : Array Std.U8 N) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ N.val) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.array_index_range a { start := lo, «end» := hi } = ok sub ∧
      sub.val = (a.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  have hhi' : hi.val ≤ (a.to_slice).length := by
    simp [Array.to_slice, Slice.length, Slice.from_val, a.property]; exact hhi
  simp only [hle', hhi', and_self, ↓reduceIte]
  exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice]⟩

theorem bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (bind_ok a f).trans hf

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  unfold Result at m f h ⊢
  unfold ok at h ⊢
  change Data.Coinductive.ITree.bind m f = Data.Coinductive.ITree.ret y at h
  rw [Data.Coinductive.ITree.bind.eq_def] at h
  split at h
  · rename_i r hr
    refine ⟨r, ?_, h⟩
    have hm : m = Data.Coinductive.ITree.fold (Data.Coinductive.ITree.unfold m) :=
      (Data.Coinductive.ITree.unfold_fold m).symm
    rw [hm, hr]; rfl
  · exact absurd h.symm Data.Coinductive.not_ret_div
  · exact absurd h.symm Data.Coinductive.not_vis_ret

private theorem cloneListLen_ok {α : Type} (l : List α) :
    Aeneas.Std.Mono.cloneListLen (fun x : α => ok x) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    unfold Aeneas.Std.Mono.cloneListLen
    rw [bind_ok, ih, bind_ok]

theorem ha_clone_u8_ok {N : Usize} (a : Array Std.U8 N) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  simp only [Aeneas.Std.Mono.ha_clone, Aeneas.Std.Mono.MonoClone.clone]
  rw [cloneListLen_ok, bind_ok]
  congr 1
  apply (Array.eq_iff _ _).mpr
  exact Array.from_val _ _

theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

theorem ha_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) :=
  array_index_ok a i hi

theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  unfold Slice.index_usize
  simp [hi]

theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

theorem ha_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) :=
  array_index_mut_ok a i hi

theorem wrapping_sub_val {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≤ a.val) :
    (UScalar.wrapping_sub a b).val = a.val - b.val := by
  have ha := a.hBounds
  rw [UScalar.wrapping_sub_val_eq, UScalar.size_def,
    show a.val + (2^ty.numBits - b.val) = 2^ty.numBits + (a.val - b.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem u64_shl_ok (x : Std.U64) (sh : Std.U32) (h : sh.val < 64) :
    ∃ y : Std.U64, Std.U64.wrapping_shl x sh = y ∧ y.val = (x.val * 2 ^ sh.val) % 2 ^ 64 := by
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< (sh.val % 64)).toNat = _
  rw [Nat.mod_eq_of_lt h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

theorem u64_shr_ok (x : Std.U64) (sh : Std.U32) (h : sh.val < 64) :
    ∃ y : Std.U64, Std.U64.wrapping_shr x sh = y ∧ y.val = x.val / 2 ^ sh.val := by
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> (sh.val % 64)).toNat = _
  rw [Nat.mod_eq_of_lt h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem from_u64_u8_val (b : Std.U8) : (core.convert.num.FromU64U8.from b).val = b.val := by
  unfold core.convert.num.FromU64U8.from
  change (b.bv.setWidth 64).toNat = b.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
  exact Nat.mod_eq_of_lt (lt_trans hb (by decide))

theorem shifted_byte (a : Std.U64) (b : Std.U8) (sh : Std.U32) (n : Nat)
    (hs : sh.val = n) (hn : n ≤ 56) (ha : a.val < 2^n) :
    ∃ t : Std.U64, Std.U64.wrapping_shl (core.convert.num.FromU64U8.from b) sh = t ∧
      (a ||| t : Std.U64).val = a.val + b.val * 2^n := by
  obtain ⟨t,ht,hv⟩ := u64_shl_ok (core.convert.num.FromU64U8.from b) sh (by omega)
  refine ⟨t,ht,?_⟩
  rw [from_u64_u8_val, hs] at hv
  have hlim : b.val * 2^n < 2^64 := by
    have hb : b.val < 256 := by scalar_tac
    calc b.val * 2^n < 256 * 2^n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
         _ ≤ 256 * 2^56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)
         _ = _ := by decide
  have hor : (a ||| t : Std.U64).val = a.val ||| t.val := BitVec.toNat_or a.bv t.bv
  rw [hor, hv, Nat.mod_eq_of_lt hlim, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]

theorem prefix_write {α : Type} (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).take (i+1) = l.take i ++ [x] := by
  induction i generalizing l with
  | zero => cases l <;> simp_all
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l => simp [ih l (by simpa using hi)]


open module_lattice.algebra
def center (x : Elem) : Int :=
  if x.val ≤ 4190208 then x.val else (x.val : Int) - 8380417

def zView (zs : List Polynomial) :=
  (zs.map (fun p => (p.val.map center).toArray)).toArray

def canonicalPoly (p : Polynomial) : Prop := ∀ x ∈ p.val, x.val < 8380417

theorem u32_shr_ok (x : Std.U32) (sh : Std.U32) (h : sh.val < 32) :
    ∃ y : Std.U32, Std.U32.wrapping_shr x sh = y ∧ y.val = x.val / 2 ^ sh.val := by
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> (sh.val % 32)).toNat = _
  rw [Nat.mod_eq_of_lt h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem u32_add_ok (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : Std.U32, (a + b : Result Std.U32) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .U32 (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .U32 (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .U32 (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

def leBytesNat : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leBytesNat bs

theorem leBytesNat_lt (l : List Std.U8) : leBytesNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBytesNat]
  | cons b bs ih =>
    simp only [leBytesNat, List.length_cons]
    have hb : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    rw [hpow]; omega

theorem nat_lor_shift8 (a b : Nat) (ha : a < 256) : a ||| (b * 256) = a + 256 * b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : b * 256 = b <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
      have h256 : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [h256, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_comm]
    have heven : 2 ∣ 2 ^ (8 - i) := by
      have : 8 - i = (7 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hge : 8 ≤ i := by omega
    have ha_bit : a.testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 256 ≤ 2 ^ i := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp only [ha_bit, hge, decide_true, Bool.true_and, Bool.false_or]
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        have : 256 = 2 ^ 8 := by norm_num
        rw [this, ← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt ha, Nat.add_zero]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
theorem bitvec_fromLEBytes_toNat (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = leBytesNat l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons]
    unfold BitVec.fromLEBytes
    simp only [leBytesNat, BitVec.toNat_or, BitVec.toNat_setWidth,
               BitVec.toNat_shiftLeft, List.length_cons, List.length_map]
    rw [ih]
    have hb : b.bv.toNat = b.val := rfl
    have hb_lt : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    have hblt : b.val < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; have := Nat.two_pow_pos (8 * bs.length); nlinarith
    have hbslt : leBytesNat bs < 2 ^ (8 * bs.length) := leBytesNat_lt bs
    have hbslt' : leBytesNat bs < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    have hshlt : leBytesNat bs * 256 < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    rw [hb, Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hbslt', Nat.shiftLeft_eq]
    change b.val ||| (leBytesNat bs * 256) % 2 ^ (8 * (bs.length + 1)) = b.val + 256 * leBytesNat bs
    rw [Nat.mod_eq_of_lt hshlt, nat_lor_shift8 _ _ hb_lt]
theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leBytesNat a.val := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat]

theorem usize_sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, Usize.wrapping_sub a b = c ∧ c.val = a.val - b.val :=
  ⟨_, rfl, wrapping_sub_val a b h⟩

theorem u64_sub_ok (a b : Std.U64) (h : b.val ≤ a.val) :
    ∃ c : Std.U64, Std.U64.wrapping_sub a b = c ∧ c.val = a.val - b.val :=
  ⟨_, rfl, wrapping_sub_val a b h⟩

private theorem shift_cast (sh : Usize) (h : sh.val < 64) :
    (UScalar.cast .U32 sh).val = sh.val := by
  change (sh.bv.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth]
  change sh.val % 2^32 = sh.val
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_shl_usize_ok (x : Std.U64) (sh : Usize) (h : sh.val < 64) :
    ∃ y : Std.U64, Std.U64.wrapping_shl x (UScalar.cast .U32 sh) = y ∧
      y.val = (x.val * 2 ^ sh.val) % 2 ^ 64 := by
  have hc := shift_cast sh h
  simpa only [hc] using u64_shl_ok x (UScalar.cast .U32 sh) (by omega)

theorem u64_shr_usize_ok (x : Std.U64) (sh : Usize) (h : sh.val < 64) :
    ∃ y : Std.U64, Std.U64.wrapping_shr x (UScalar.cast .U32 sh) = y ∧
      y.val = x.val / 2 ^ sh.val := by
  have hc := shift_cast sh h
  simpa only [hc] using u64_shr_ok x (UScalar.cast .U32 sh) (by omega)

theorem usize_shr_one (x : Usize) :
    ∃ y : Usize, Usize.wrapping_shr x 1#u32 = y ∧ y.val = x.val / 2 := by
  have h : 1 < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> (1 % UScalarTy.Usize.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

end MlRelease87.DecodeStrict
