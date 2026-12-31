import MlDsaGateA.HintRows

/-! Arithmetic and array lemmas for the extracted ten-bit decoder. -/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a

theorem range_next_lt (lo hi : Usize) (h : lo.val < hi.val) :
    ∃ lo' : Usize,
      Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
        ok (some lo, { start := lo', «end» := hi }) ∧
      lo'.val = lo.val + 1 := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : lo < hi := h
  obtain ⟨lo', hadd, hval⟩ := usize_add_ok lo 1#usize (by scalar_tac)
  refine ⟨lo', ?_, hval⟩
  simp only [hlt, ↓reduceIte, hadd, bind_ok]

theorem range_next_ge (lo hi : Usize) (h : ¬ lo.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
      ok (none, { start := lo, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hge : ¬ lo < hi := h
  simp only [hge, ↓reduceIte]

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

private theorem u64_shl_i32_ok (x : Std.U64) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x <<< sh : Result Std.U64) = ok y ∧ y.val = (x.val * 2 ^ sh.val.toNat) % 2 ^ 64 := by
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U64.numBits := by change sh.val.toNat < 64; omega
  simp only [h0, ↓reduceIte, UScalar.shiftLeft, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< sh.val.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

theorem u64_shr_i32_ok (x : Std.U64) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x >>> sh : Result Std.U64) = ok y ∧ y.val = x.val / 2 ^ sh.val.toNat := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarIScalarResult UScalar.shiftRight_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U64.numBits := by change sh.val.toNat < 64; omega
  simp only [h0, ↓reduceIte, UScalar.shiftRight, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem from_u64_u8_val (b : Std.U8) : (core.convert.num.FromU64U8.from b).val = b.val := by
  unfold core.convert.num.FromU64U8.from
  change (b.bv.setWidth 64).toNat = b.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
  exact Nat.mod_eq_of_lt (lt_trans hb (by decide))


theorem shifted_byte (a : Std.U64) (b : Std.U8) (sh : Std.I32) (n : Nat)
    (hs : sh.val = n) (hn : n ≤ 56) (ha : a.val < 2^n) :
    ∃ t : Std.U64, (core.convert.num.FromU64U8.from b <<< sh : Result Std.U64) = ok t ∧
      (a ||| t : Std.U64).val = a.val + b.val * 2^n := by
  obtain ⟨t,ht,hv⟩ := u64_shl_i32_ok (core.convert.num.FromU64U8.from b) sh (by omega) (by omega)
  refine ⟨t,ht,?_⟩
  rw [from_u64_u8_val, hs, Int.toNat_natCast] at hv
  have hlim : b.val * 2^n < 2^64 := by
    have hb : b.val < 256 := by scalar_tac
    calc b.val * 2^n < 256 * 2^n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
         _ ≤ 256 * 2^56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)
         _ = _ := by decide
  have hor : (a ||| t : Std.U64).val = a.val ||| t.val := BitVec.toNat_or a.bv t.bv
  rw [hor, hv, Nat.mod_eq_of_lt hlim, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]

theorem trunc10 (x : Std.U64) :
    ∃ c, U32.Insts.Module_latticeTruncateTruncateU64.truncate (x &&& 1023#u64) = ok c ∧
      c.val = x.val % 1024 := by
  let y : Std.U64 := x &&& 1023#u64
  have hy : y.val = x.val % 1024 := by
    have he : y.val = x.val &&& (1023#u64).val := BitVec.toNat_and x.bv (1023#u64).bv
    rw [he, show (1023#u64).val = 2^10-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  have hm : (y &&& m : Std.U64) = y := by
    apply UScalar.eq_of_val_eq
    have he : (y &&& m : Std.U64).val = y.val &&& m.val := BitVec.toNat_and y.bv m.bv
    rw [he, show m.val = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hy]
    omega
  refine ⟨UScalar.cast .U32 y, ?_, ?_⟩
  · unfold U32.Insts.Module_latticeTruncateTruncateU64.truncate
    rw [show lift (core.convert.num.FromU64U32.from core.num.U32.MAX) = ok m from rfl, bind_ok]
    change (do let i ← lift (y &&& m); ok (UScalar.cast .U32 i)) = _
    simp [hm, lift]
  · change (y.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    change y.val % 2^32 = _
    rw [hy]; omega

theorem zero_shift (c : Std.U32) : (c <<< 0#u32 : Result Std.U32) = ok c := by
  change ok (⟨c.bv <<< 0⟩ : Std.U32) = ok c
  simp

/-- One write extends the already decoded prefix; the untouched tail is irrelevant. -/
theorem prefix_write {α : Type} (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).take (i+1) = l.take i ++ [x] := by
  induction i generalizing l with
  | zero => cases l <;> simp_all
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l => simp [ih l (by simpa using hi)]

end MlDsaGateA.DecodeStrict
