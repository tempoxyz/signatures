import SlhDsaGateA.Funs
import Spec.Fips205

/-! Byte views of generated values. The shared slice, array and checked-arithmetic
lemmas are adapted from SlhDsaExtracted.DecodeSpec. The component loops below
are proved by induction after unfolding the generated loop bodies. -/

namespace SlhDsaGateA.Wire
open Aeneas Aeneas.Std Result slh_dsa_gate_a

def byte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

def bytes (s : Slice Std.U8) : List UInt8 := s.val.map byte

theorem byte_injective : Function.Injective byte := by
  intro a b h
  unfold byte at h
  have hbv : a.bv = b.bv := by
    have := congrArg UInt8.toBitVec h
    simpa using this
  cases a; cases b; simp_all

theorem list_map_byte_injective :
    Function.Injective (List.map byte) :=
  List.map_injective_iff.mpr byte_injective

theorem cloneListLen_u8 (l : List Std.U8) :
    Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Aeneas.Std.Mono.cloneListLen
    rw [ih]
    simp [Aeneas.Std.Mono.MonoClone.clone, bind_ok]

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

/- The release MIR uses wrapping arithmetic for dynamic slice offsets.
Transport the existing bounds through the exact-width bitvector operations;
the range iterator and type-level SIZE constants still use checked arithmetic. -/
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

theorem usize_mul_16_2 : Usize.wrapping_mul 16#usize 2#usize = 32#usize := by
  obtain ⟨c, hc, hv⟩ := wrapping_mul_ok 16#usize 2#usize (by scalar_tac)
  rw [hc]
  exact UScalar.eq_of_val_eq hv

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

theorem slice_index_range_ok (sl : Slice Std.U8) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range sl { start := lo, «end» := hi } = ok sub ∧
      sub.val = (sl.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  simp only [hle', hhi, and_self, ↓reduceIte, List.slice]
  exact ⟨_, rfl, Slice.from_val _ _⟩

theorem flatten_chunks_eq (l : List Std.U8) (base w n : Nat)
    (h : base + n * w ≤ l.length) :
    ((List.range n).map fun i => (l.drop (base + i * w)).take w).flatten =
      (l.drop base).take (n * w) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
    have hm : base + m * w ≤ l.length := by nlinarith
    rw [ih hm]
    have hmul : (m + 1) * w = m * w + w := by ring
    rw [hmul, ← List.take_append_drop (m * w) ((l.drop base).take (m * w + w))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    · rw [List.drop_take, List.drop_drop]; simp

/-- Generic 16-byte chunk loop (used by ForsMTSig.auth, WotsSig, XmssSig.auth). -/
theorem chunk16_loop_spec {N : Usize} (sl : Slice Std.U8) (base : Usize)
    (_hN : N.val ≤ 64) (hbound : base.val + N.val * 16 ≤ sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array (Array Std.U8 16#usize) N)
    (hpre : ∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
      (sl.val.drop (base.val + j * 16)).take 16) :
    ∃ res : Array (Array Std.U8 16#usize) N,
      loop (fun (iter0, auth0) => do
        let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
        match o with
        | none => ok (ControlFlow.done auth0)
        | some i => do
          let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize auth0 i
          let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
          let i1 ← lift (Std.Usize.wrapping_mul i 16#usize)
          let i2 ← lift (Std.Usize.wrapping_add base i1)
          let i3 ← lift (Std.Usize.wrapping_add i 1#usize)
          let i4 ← lift (Std.Usize.wrapping_mul i3 16#usize)
          let i5 ← lift (Std.Usize.wrapping_add base i4)
          let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i2, «end» := i5 }
          let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
          ok (ControlFlow.cont (iter1, back1 (back2 s2))))
        ({ start := lo, «end» := N }, acc) = ok res ∧
      (res.val.map (·.val)).flatten = (sl.val.drop base.val).take (N.val * 16) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array (Array Std.U8 16#usize) N),
      (∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
        (sl.val.drop (base.val + j * 16)).take 16) →
      ∃ res : Array (Array Std.U8 16#usize) N,
        loop (fun (iter0, auth0) => do
          let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
          match o with
          | none => ok (ControlFlow.done auth0)
          | some i => do
            let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize auth0 i
            let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
            let i1 ← lift (Std.Usize.wrapping_mul i 16#usize)
            let i2 ← lift (Std.Usize.wrapping_add base i1)
            let i3 ← lift (Std.Usize.wrapping_add i 1#usize)
            let i4 ← lift (Std.Usize.wrapping_mul i3 16#usize)
            let i5 ← lift (Std.Usize.wrapping_add base i4)
            let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i2, «end» := i5 }
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            ok (ControlFlow.cont (iter1, back1 (back2 s2))))
          ({ start := lo, «end» := N }, acc) = ok res ∧
        (∀ j, (hj : j < N.val) → (res.val[j]'(by rw [res.property]; exact hj)).val =
          (sl.val.drop (base.val + j * 16)).take 16) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map (·.val) =
        (List.range N.val).map (fun j => (sl.val.drop (base.val + j * 16)).take 16) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val base.val 16 N.val hbound]
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    have hpre' : ∀ j, (hj : j < N.val) → (acc.val[j]'(by rw [acc.property]; exact hj)).val =
        (sl.val.drop (base.val + j * 16)).take 16 := by
      intro j hj; exact hpre j (by omega)
    refine ⟨acc, ?_, hpre'⟩
    rw [loop]
    simp [range_next_ge lo N hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    have h16 : (16#usize).val = 16 := rfl
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo N hlt
    obtain ⟨i1, hm1, hi1⟩ := wrapping_mul_ok lo 16#usize (by scalar_tac)
    rw [h16] at hi1
    obtain ⟨i2, ha1, hi2⟩ := wrapping_add_ok base i1 (by scalar_tac)
    obtain ⟨i3, ha2, hi3⟩ := wrapping_add_ok lo 1#usize (by scalar_tac)
    rw [h1] at hi3
    obtain ⟨i4, hm2, hi4⟩ := wrapping_mul_ok i3 16#usize (by scalar_tac)
    rw [h16] at hi4
    obtain ⟨i5, ha3, hi5⟩ := wrapping_add_ok base i4 (by scalar_tac)
    obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i5 (by omega) (by omega)
    have hsub_len : sub.val.length = (16#usize).val := by
      rw [hsub_val, List.length_take, List.length_drop, h16]; omega
    have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
    let acc1 : Array (Array Std.U8 16#usize) N := acc.set lo (Array.from sub.val hsub_len)
    have hpre1 : ∀ j, (hj : j < lo'.val) → (acc1.val[j]'(by rw [acc1.property]; omega)).val =
        (sl.val.drop (base.val + j * 16)).take 16 := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = Array.from sub.val hsub_len := by
          simp [acc1, List.getElem_set_self]
        rw [this, Array.from_val, hsub_val]
        have heq1 : i2.val = base.val + lo.val * 16 := by omega
        have heq2 : i5.val - i2.val = 16 := by omega
        rw [heq2, heq1]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop]
    dsimp only
    simp [hnext, bind_ok]
    have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo =
        ok (acc.val[lo.val]'hidx, fun v => acc.set lo v) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hidx]
    have hstep : (do
        let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice (acc.val[lo.val]'hidx)
        let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s sub
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize),
           acc.set lo (back2 s2)))) =
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize), acc1)) := by
      unfold Aeneas.Std.Mono.ha_as_mut_slice Aeneas.Std.Mono.slice_copy_from_slice
        core.slice.Slice.copy_from_slice Array.to_slice_mut
      have hlen_eq : (acc.val[lo.val]'hidx).to_slice.len = sub.len := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.to_slice, Slice.from_val, hsub_len, (acc.val[lo.val]'hidx).property]
      simp [bind_ok, hlen_eq, acc1]
      congr 1
      apply (Array.eq_iff _ _).mpr
      unfold Array.from_slice
      split_ifs
      simp [Array.from_val]
    simp [hmut, lift, bind_ok, hm1, ha1, ha2, hm2, ha3, hsub, hstep]
    simpa [lift] using hloop

/-- Variant of chunk16_loop_spec with base = 0 and no base+ addition (for WotsSig). -/
theorem chunk16_loop_zero_spec {N : Usize} (sl : Slice Std.U8)
    (_hN : N.val ≤ 64) (hbound : N.val * 16 ≤ sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array (Array Std.U8 16#usize) N)
    (hpre : ∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
      (sl.val.drop (j * 16)).take 16) :
    ∃ res : Array (Array Std.U8 16#usize) N,
      loop (fun (iter0, sig0) => do
        let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
        match o with
        | none => ok (ControlFlow.done sig0)
        | some i => do
          let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize sig0 i
          let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
          let i1 ← lift (Std.Usize.wrapping_mul i 16#usize)
          let i2 ← lift (Std.Usize.wrapping_add i 1#usize)
          let i3 ← lift (Std.Usize.wrapping_mul i2 16#usize)
          let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i1, «end» := i3 }
          let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
          ok (ControlFlow.cont (iter1, back1 (back2 s2))))
        ({ start := lo, «end» := N }, acc) = ok res ∧
      (res.val.map (·.val)).flatten = sl.val.take (N.val * 16) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array (Array Std.U8 16#usize) N),
      (∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
        (sl.val.drop (j * 16)).take 16) →
      ∃ res : Array (Array Std.U8 16#usize) N,
        loop (fun (iter0, sig0) => do
          let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
          match o with
          | none => ok (ControlFlow.done sig0)
          | some i => do
            let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize sig0 i
            let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
            let i1 ← lift (Std.Usize.wrapping_mul i 16#usize)
            let i2 ← lift (Std.Usize.wrapping_add i 1#usize)
            let i3 ← lift (Std.Usize.wrapping_mul i2 16#usize)
            let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i1, «end» := i3 }
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            ok (ControlFlow.cont (iter1, back1 (back2 s2))))
          ({ start := lo, «end» := N }, acc) = ok res ∧
        (∀ j, (hj : j < N.val) → (res.val[j]'(by rw [res.property]; exact hj)).val =
          (sl.val.drop (j * 16)).take 16) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map (·.val) =
        (List.range N.val).map (fun j => (sl.val.drop (0 + j * 16)).take 16) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val 0 16 N.val (by omega)]
    simp
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    refine ⟨acc, ?_, fun j hj => hpre j (by omega)⟩
    rw [loop]
    simp [range_next_ge lo N hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    have h16 : (16#usize).val = 16 := rfl
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo N hlt
    obtain ⟨i1, hm1, hi1⟩ := wrapping_mul_ok lo 16#usize (by scalar_tac)
    rw [h16] at hi1
    obtain ⟨i2, ha2, hi2⟩ := wrapping_add_ok lo 1#usize (by scalar_tac)
    rw [h1] at hi2
    obtain ⟨i3, hm2, hi3⟩ := wrapping_mul_ok i2 16#usize (by scalar_tac)
    rw [h16] at hi3
    obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i1 i3 (by omega) (by omega)
    have hsub_len : sub.val.length = (16#usize).val := by
      rw [hsub_val, List.length_take, List.length_drop, h16]; omega
    have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
    let acc1 : Array (Array Std.U8 16#usize) N := acc.set lo (Array.from sub.val hsub_len)
    have hpre1 : ∀ j, (hj : j < lo'.val) → (acc1.val[j]'(by rw [acc1.property]; omega)).val =
        (sl.val.drop (j * 16)).take 16 := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = Array.from sub.val hsub_len := by
          simp [acc1, List.getElem_set_self]
        rw [this, Array.from_val, hsub_val]
        have heq1 : i1.val = lo.val * 16 := by omega
        have heq2 : i3.val - i1.val = 16 := by omega
        rw [heq2, heq1]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop]
    dsimp only
    simp [hnext, bind_ok]
    have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo =
        ok (acc.val[lo.val]'hidx, fun v => acc.set lo v) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hidx]
    have hstep : (do
        let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice (acc.val[lo.val]'hidx)
        let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s sub
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize),
           acc.set lo (back2 s2)))) =
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize), acc1)) := by
      unfold Aeneas.Std.Mono.ha_as_mut_slice Aeneas.Std.Mono.slice_copy_from_slice
        core.slice.Slice.copy_from_slice Array.to_slice_mut
      have hlen_eq : (acc.val[lo.val]'hidx).to_slice.len = sub.len := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.to_slice, Slice.from_val, hsub_len, (acc.val[lo.val]'hidx).property]
      simp [bind_ok, hlen_eq, acc1]
      congr 1
      apply (Array.eq_iff _ _).mpr
      unfold Array.from_slice
      split_ifs
      simp [Array.from_val]
    simp [hmut, lift, bind_ok, hm1, ha2, hm2, hsub, hstep]
    simpa [lift] using hloop
theorem outer_try_from_loop_spec {T : Type} {N : Usize}
    (W : Usize) (toBytes : T → List Std.U8) (sl : Slice Std.U8)
    (body : core.ops.range.Range Std.Usize × Array T N →
      Result (ControlFlow (core.ops.range.Range Std.Usize × Array T N)
        (core.result.Result (Array T N) Unit)))
    (hdone : ∀ (lo : Usize) (acc : Array T N), ¬ lo.val < N.val →
      body ({ start := lo, «end» := N }, acc) = ok (ControlFlow.done (core.result.Result.Ok acc)))
    (hstep : ∀ (lo : Usize) (acc : Array T N), lo.val < N.val →
      ∃ (lo' : Usize) (v : T),
        lo'.val = lo.val + 1 ∧
        toBytes v = (sl.val.drop (lo.val * W.val)).take W.val ∧
        body ({ start := lo, «end» := N }, acc) =
          ok (ControlFlow.cont ({ start := lo', «end» := N }, acc.set lo v)))
    (hbound : N.val * W.val = sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array T N)
    (hpre : ∀ j, (hj : j < lo.val) →
      toBytes (acc.val[j]'(by rw [acc.property]; omega)) = (sl.val.drop (j * W.val)).take W.val) :
    ∃ res : Array T N,
      loop body ({ start := lo, «end» := N }, acc) = ok (.Ok res) ∧
      (res.val.map toBytes).flatten = sl.val := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array T N),
      (∀ j, (hj : j < lo.val) →
        toBytes (acc.val[j]'(by rw [acc.property]; omega)) = (sl.val.drop (j * W.val)).take W.val) →
      ∃ res : Array T N,
        loop body ({ start := lo, «end» := N }, acc) = ok (.Ok res) ∧
        (∀ j, (hj : j < N.val) →
          toBytes (res.val[j]'(by rw [res.property]; exact hj)) = (sl.val.drop (j * W.val)).take W.val) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map toBytes =
        (List.range N.val).map (fun j => (sl.val.drop (0 + j * W.val)).take W.val) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val 0 W.val N.val (by omega)]
    simp [hbound]
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    refine ⟨acc, ?_, fun j hj => hpre j (by omega)⟩
    rw [loop, hdone lo acc hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    obtain ⟨lo', v, hlo', hv_bytes, hbody⟩ := hstep lo acc hlt
    let acc1 : Array T N := acc.set lo v
    have hpre1 : ∀ j, (hj : j < lo'.val) →
        toBytes (acc1.val[j]'(by rw [acc1.property]; omega)) = (sl.val.drop (j * W.val)).take W.val := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = v := by
          simp [acc1, List.getElem_set_self]
        rw [this, hv_bytes]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop, hbody, bind_ok]
    exact hloop

theorem usize_16_eq : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
  unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_7_eq : typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE = 7#usize := by
  unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_14_eq : typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
  unfold typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_12_eq : typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.USIZE = 12#usize := by
  unfold typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_9_eq : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 9#usize := by
  unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_7856_eq : typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE = 7856#usize := by
  unfold typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
theorem usize_35_eq : typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE = 35#usize := by
  unfold typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

theorem slice_index_range_to_ok (sl : Slice Std.U8) (hi : Usize) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range_to sl { «end» := hi } = ok sub ∧
      sub.val = sl.val.take hi.val := by
  unfold Aeneas.Std.Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [hhi, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [Slice.from_val]
  simp [List.slice]

theorem ha_clone_from_slice_ok {N : Usize} (sl : Slice Std.U8) (hlen : sl.val.length = N.val) :
    ∃ a : Array Std.U8 N,
      Aeneas.Std.Mono.ha_clone_from_slice sl = ok a ∧
      a.val = sl.val := by
  unfold Aeneas.Std.Mono.ha_clone_from_slice
  rw [cloneListLen_u8]
  simp only [bind_ok, hlen, ↓reduceDIte]
  exact ⟨_, rfl, Array.from_val _ _⟩

theorem slice_len_bne_false (sl : Slice Std.U8) (n : Usize) (h : sl.val.length = n.val) :
    (Slice.len sl != n) = false := by
  have heq : Slice.len sl = n := UScalar.eq_of_val_eq (by simpa [Slice.len] using h)
  simp [heq]

theorem ha_default_array_ok {T : Type} {N : Usize} [Aeneas.Std.Mono.MonoDefault T]
    (h : ∃ d : T, Aeneas.Std.Mono.MonoDefault.default = ok d) :
    ∃ a : Array T N, Aeneas.Std.Mono.ha_default = ok a := by
  obtain ⟨d, hd⟩ := h
  refine ⟨Array.repeat N d, ?_⟩
  change (do let x ← Aeneas.Std.Mono.MonoDefault.default (T := T); ok (Array.repeat N x)) = _
  simp [hd]

theorem default_u8_ok : ∃ d : Std.U8, Aeneas.Std.Mono.MonoDefault.default = ok d :=
  ⟨0#u8, rfl⟩

theorem default_arr16_ok :
    ∃ d : Array Std.U8 16#usize, Aeneas.Std.Mono.MonoDefault.default = ok d :=
  ha_default_array_ok default_u8_ok

theorem slice_split_at_ok (sl : Slice Std.U8) (mid : Usize) (hle : mid.val ≤ sl.val.length) :
    ∃ a b : Slice Std.U8,
      core.slice.Slice.split_at sl mid = ok (a, b) ∧
      a.val = sl.val.take mid.val ∧
      b.val = sl.val.drop mid.val := by
  unfold core.slice.Slice.split_at
  simp only [hle, ↓reduceDIte, List.splitAt_eq]
  exact ⟨_, _, rfl, Slice.from_val _ _, Slice.from_val _ _⟩


/-- Bind the view of every successful result and also distinguish an ordinary
Rust decoding error from failure of the translated computation. -/
def agrees {T A : Type} (view : T → A) (r : Result (core.result.Result T signature.error.Error))
    (spec : Option A) : Prop :=
  ∃ v, r = ok v ∧ (match v with | .Ok x => some (view x) | .Err _ => none) = spec

theorem strict {T A : Type} {p : Spec.Fips205.Params}
    {dec : Slice Std.U8 → Result (core.result.Result T signature.error.Error)}
    {spec : Spec.Fips205.Params → List UInt8 → Option A} {view : T → A}
    (refines : ∀ s, agrees view (dec s) (spec p (bytes s)))
    (pack : A → List UInt8) (inv : ∀ b a, spec p b = some a → pack a = b)
    (x y : Slice Std.U8) (v : T)
    (hx : dec x = ok (.Ok v)) (hy : dec y = ok (.Ok v)) : x = y := by
  have use (s : Slice Std.U8) (h : dec s = ok (.Ok v)) : pack (view v) = bytes s := by
    obtain ⟨r, hr, he⟩ := refines s
    rw [h, Result.ok.injEq] at hr
    cases hr
    exact inv _ _ he.symm
  have he := (use x hx).symm.trans (use y hy)
  exact (Slice.eq_iff x y).mpr (list_map_byte_injective he)


end SlhDsaGateA.Wire
