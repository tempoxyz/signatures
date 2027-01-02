import MlDsaGateA.HintRow

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.hint MlDsaGateA.HintFacts

def zeroRow : Row := Array.repeat 256#usize false
def rowsView (rs : List Row) := (rs.map (fun r => r.val.toArray)).toArray
abbrev prefixState (p : Spec.Fips204.Params) (y : List UInt8) (n : Nat) :=
  (List.range n).foldl (specHintOuterStep y.toArray p.omega) (some (#[], 0))

theorem advance (p : Spec.Fips204.Params) (y : List UInt8) (n : Nat) :
    prefixState p y (n+1) =
      specHintOuterStep y.toArray p.omega (prefixState p y n) n := by
  simp [prefixState, List.range_succ]

theorem rejected (p : Spec.Fips204.Params) (y : List UInt8) (n : Nat)
    (hn : n ≤ p.k) (he : prefixState p y n = none) :
    Spec.Fips204.hintBitUnpack p y = none := by
  have hr (m : Nat) : prefixState p y (n + m) = none := by
    induction m with
    | zero => exact he
    | succ m ih => rw [← Nat.add_assoc, advance, ih]; rfl
  have h := hr (p.k - n)
  rw [Nat.add_sub_of_le hn] at h
  rw [hintBitUnpack_eq_specHintBitUnpack]
  unfold specHintBitUnpack
  split
  · rfl
  · unfold prefixState at h; rw [h]

theorem padding_match (indices : Slice Std.U8) (y : List UInt8) (o start : Nat)
    (hl : indices.val.length = o) (henc : y.take o = indices.val.map byte)
    (hs : start ≤ o) :
    (List.range (o - start)).all (fun j => y.toArray[start+j]! == 0) =
      (indices.val.drop start).all (fun x => byte x == 0) := by
  have hy : o ≤ y.length := by
    have := congrArg List.length henc
    simp [hl] at this
    omega
  have he : (List.range (o - start)).map (fun j => y.toArray[start+j]!) =
      (indices.val.drop start).map byte := by
    rw [List.map_drop, ← henc]
    apply List.ext_getElem
    · simp; omega
    · intro j h1 _
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_drop, List.getElem_take]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_toArray]
  simpa only [List.all_map, Function.comp_def] using congrArg (fun l : List UInt8 => l.all (· == 0)) he

theorem valid_step (p : Spec.Fips204.Params) (y : List UInt8)
    (indices seg : Slice Std.U8) (rs : List Row) (n start cut : Nat) (b : Bool) (r : Row)
    (hprev : prefixState p y n = some (rowsView rs, start))
    (hcut : (y.toArray[p.omega+n]!).toNat = cut)
    (hle : start ≤ cut) (hub : cut ≤ p.omega) (hsize : p.omega ≤ y.length)
    (hi : y.take p.omega = indices.val.map byte)
    (hseg : seg.val = (indices.val.drop start).take (cut-start))
    (hr : ((seg.val.map (·.val)).foldl specHintInnerStep (some (zeroRow.val.toArray, none))).map Prod.fst =
        if b then some r.val.toArray else none) :
    prefixState p y (n+1) = if b then some (rowsView (rs ++ [r]), cut) else none := by
  have hz : zeroRow.val.toArray = _root_.Array.replicate 256 false := by
    rw [zeroRow, Array.repeat_val]; rfl
  have eq := specHint_segment y p.omega start cut hle hub hsize
  rw [hi, List.map_map, ← List.map_drop, ← List.map_take] at eq
  have eq' : seg.val.map (·.val) =
      (List.range (cut - start)).map (fun o => (y.toArray[start + o]!).toNat) := by
    rw [eq, hseg]; rfl
  rw [hz, eq', List.foldl_map] at hr
  rw [advance, hprev]
  simp only [specHintOuterStep, hcut, Nat.not_lt.mpr hle, show ¬cut > p.omega by omega,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hv : rowsView (rs ++ [r]) = (rowsView rs).push r.val.toArray := by
    simp [rowsView]
  rw [hv]
  split <;> rename_i h <;> rw [h] at hr <;> cases b <;> simp_all only [Option.map_none,
    Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq]

theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b : Result Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

theorem usize_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, (a * b : Result Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val * b.val) = ok c ∧ c.val = a.val * b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val * b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val * b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

/-- Offset arithmetic wraps in release MIR. The same bounds that suffice
for the iterator's checked increment rule out any wraparound here. -/
theorem wrapping_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, Usize.wrapping_add a b = c ∧ c.val = a.val + b.val := by
  obtain ⟨c, _, hv⟩ := usize_add_ok a b h
  refine ⟨c, UScalar.eq_of_val_eq ?_, hv⟩
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, ← hv, Nat.mod_eq_of_lt c.hBounds]

theorem wrapping_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, Usize.wrapping_mul a b = c ∧ c.val = a.val * b.val := by
  obtain ⟨c, _, hv⟩ := usize_mul_ok a b h
  refine ⟨c, UScalar.eq_of_val_eq ?_, hv⟩
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def, ← hv, Nat.mod_eq_of_lt c.hBounds]

theorem slice_index_range_ok (sl : Slice Std.U8) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range sl { start := lo, «end» := hi } = ok sub ∧
      sub.val = (sl.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  simp only [hle', hhi, and_self, ↓reduceIte, List.slice]
  exact ⟨_, rfl, Slice.from_val _ _⟩


theorem loop_spec (p : Spec.Fips204.Params) (y : List UInt8)
    (indices cuts : Slice Std.U8) (hy : y.length = p.omega + p.k)
    (hi : y.take p.omega = indices.val.map byte) (hc : y.drop p.omega = cuts.val.map byte)
    (rem : Nat) (i start : Usize) (rs : List Row) (rows : Rows)
    (hrem : i.val + rem = p.k) (hstart : start.val ≤ p.omega)
    (hn : rs.length = i.val) (hrows : rows.val = rs ++ List.replicate rem zeroRow)
    (hprev : prefixState p y i.val = some (rowsView rs, start.val)) :
    ∃ b out, unpack_rows_loop indices cuts rows start i = ok (b,out) ∧
      out.val.length = p.k ∧
      Spec.Fips204.hintBitUnpack p y = if b then some (rowsView out.val) else none := by
  have hilen : indices.val.length = p.omega := by
    simpa [hy] using (congrArg List.length hi).symm
  have hclen : cuts.val.length = p.k := by
    simpa [hy] using (congrArg List.length hc).symm
  induction rem generalizing i start rs rows with
  | zero =>
    simp only [List.replicate_zero, List.append_nil] at hrows
    have hi0 : i.val = p.k := by omega
    have hnot : ¬ i < Slice.len cuts := by simp [hi0, hclen]
    have htail : Mono.slice_index_range_from indices {start} = ok (indices.drop start) := by
      unfold Mono.slice_index_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index
      simp [hilen, hstart]
    refine ⟨((indices.drop start).val.all (fun x => byte x == 0)), rows, ?_, by rw [hrows, hn, hi0], ?_⟩
    · unfold unpack_rows_loop
      rw [loop]
      simp only [unpack_rows_loop.body, hnot, ↓reduceIte, htail, bind_ok, padding_eq]
    · rw [hi0] at hprev
      rw [hintBitUnpack_eq_specHintBitUnpack]
      unfold specHintBitUnpack
      unfold prefixState at hprev
      simp only [hy, ne_eq, not_true_eq_false, ↓reduceIte, hprev,
        padding_match indices y p.omega start.val hilen hi hstart, hrows, Slice.drop]
      simp
  | succ rem ih =>
    have hik : i.val < p.k := by omega
    have hil : i.val < cuts.val.length := by omega
    let x := cuts.val[i.val]'hil
    let stop := core.convert.num.FromUsizeU8.from x
    have hlt : i < Slice.len cuts := by simp [hil]
    have hget : Slice.index_usize cuts i = ok x := by
      unfold Slice.index_usize; simp [hil, x]
    have hcut : (y.toArray[p.omega + i.val]!).toNat = stop.val := by
      have hx := congrArg (fun l : List UInt8 => l[i.val]?) hc
      have hlen : p.omega + i.val < y.length := by omega
      simp only [List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem hlen,
        List.getElem?_eq_getElem hil, Option.map_some, Option.some.injEq] at hx
      rw [toArray_getElem!_toNat y _ hlen, hx, show stop.val = x.val from cast_byte _]
      rfl
    have hlen : rows.val.length = p.k := by simp [hrows, hn, hrem]
    have hbad (bad : stop.val < start.val ∨ stop.val > p.omega) :
        Spec.Fips204.hintBitUnpack p y = none := by
      apply rejected p y (i.val+1) hik
      rw [advance, hprev]
      simp only [specHintOuterStep, hcut, Bool.or_eq_true, decide_eq_true_eq, bad, ↓reduceIte]
    by_cases bad : stop.val < start.val
    · refine ⟨false, rows, ?_, hlen, hbad (.inl bad)⟩
      unfold unpack_rows_loop; rw [loop]
      have hb : stop < start := bad
      simp only [unpack_rows_loop.body, hlt, ↓reduceIte, hget, bind_ok, lift,
        ← show stop = core.convert.num.FromUsizeU8.from x from rfl, hb]
    by_cases large : stop.val > p.omega
    · refine ⟨false, rows, ?_, hlen, hbad (.inr large)⟩
      unfold unpack_rows_loop; rw [loop]
      have hb : ¬stop < start := bad
      have ho : stop > Slice.len indices := by simpa [hilen] using large
      simp only [unpack_rows_loop.body, hlt, ↓reduceIte, hget, bind_ok, lift,
        ← show stop = core.convert.num.FromUsizeU8.from x from rfl, hb, ho]
    obtain ⟨seg, hseg, hval⟩ := slice_index_range_ok indices start stop (by omega) (by omega)
    have hmut : Slice.index_mut_usize rows i = ok (zeroRow, fun v => rows.set i v) := by
      unfold Slice.index_mut_usize Slice.index_usize
      have hv : rows.val[i.val]? = some zeroRow := by
        rw [hrows, List.getElem?_append_right (by omega), ← hn, Nat.sub_self]
        simp
      simp [hv]
    obtain ⟨b,r,hr,hv⟩ := row_eq seg zeroRow
    have hs := valid_step p y indices seg rs i.val start.val stop.val b r hprev hcut
      (by omega) (by omega) (by omega) hi hval hv
    have hb : ¬stop < start := bad
    have ho : ¬stop > Slice.len indices := by simpa [hilen] using large
    have hn' : (rows.set i r).val = rs ++ [r] ++ List.replicate rem zeroRow := by
      rw [Slice.set_val_eq, hrows, List.set_append_right _ _ (by omega), ← hn, Nat.sub_self,
        List.replicate_succ]
      simp
    cases b with
    | false =>
      refine ⟨false, rows.set i r, ?_, by simp [hlen], rejected p y (i.val+1) hik hs⟩
      unfold unpack_rows_loop; rw [loop]
      simp only [unpack_rows_loop.body, hlt, ↓reduceIte, hget, bind_ok, lift,
        ← show stop = core.convert.num.FromUsizeU8.from x from rfl, hb, ho, hseg, hmut]
      simp [hr]
    | true =>
      obtain ⟨i', hadd, he⟩ := wrapping_add_ok i 1#usize (by have := cuts.length_ineq; scalar_tac)
      have heq : i'.val = i.val + 1 := he
      rw [← heq] at hs
      obtain ⟨b,out,hout,hl,hspec⟩ := ih i' stop (rs ++ [r]) (rows.set i r)
        (by omega) (by omega) (by simp [hn, heq]) hn' hs
      refine ⟨b, out, ?_, hl, hspec⟩
      have hstep : unpack_rows_loop.body indices cuts rows start i = ok (cont (rows.set i r, stop, i')) := by
        simp only [unpack_rows_loop.body, hlt, ↓reduceIte, hget, bind_ok, lift,
          ← show stop = core.convert.num.FromUsizeU8.from x from rfl, hb, ho, hseg, hmut, hadd]
        simp [hr]
      unfold unpack_rows_loop at hout ⊢
      rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hout

end MlDsaGateA.DecodeStrict
