import MlDsaExtracted.Funs
import MlDsaExtracted.DecodeSpec
import MlDsaExtracted.VcvioEncodingBridge
import LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# ML-DSA-65 `w1Encode` Refinement Against VCVio

Proves over the Aeneas-extracted Rust MIR:
1. `simple_bit_pack_refines_vcvio`: `ml_dsa.encode.simple_bit_pack` never panics on any
   polynomial and, for any polynomial whose coefficients lie in `[0, 15]`, produces the exact
   128 bytes of `MLDSA.Concrete.simpleBitPackPoly f 15`.
2. `encode_w1_refines_vcvio`: `ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.encode_w1`
   (`simple_bit_pack_vec`) never panics on any 6-polynomial vector and, for any vector whose
   coefficients lie in `[0, 15]`, produces the exact 768 bytes of
   `MLDSA.Concrete.w1EncodeBytes MLDSA.mldsa65 w1`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MLDSA MLDSA.Concrete
open MlDsaExtracted.VcvioEncodingBridge
open MlDsaExtracted.DecodeSpec

namespace MlDsaExtracted.W1EncodeSpec

/-! ## Helper lemmas -/

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2



private theorem ha_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a + b : Result Std.Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.add a b = ok c ∧ c.val = a.val + b.val
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem usize_mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
    ∃ c : Std.Usize, (a * b : Result Std.Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.mul a b = ok c ∧ c.val = a.val * b.val
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val * b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; scalar_tac
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem usize_div_ok (a b : Std.Usize) (hb : b.val ≠ 0) :
    ∃ c : Std.Usize, (a / b : Result Std.Usize) = ok c ∧ c.val = a.val / b.val := by
  change ∃ c, UScalar.div a b = ok c ∧ c.val = a.val / b.val
  unfold UScalar.div
  split_ifs with hz
  · refine ⟨_, rfl, ?_⟩
    change (a.bv / b.bv).toNat = a.bv.toNat / b.bv.toNat
    exact BitVec.toNat_udiv
  · exfalso; apply hz; simp only [bne_iff_ne, ne_eq]; intro hbv; exact hb (by simp [UScalar.val, hbv])

private theorem range_next_lt (s e : Std.Usize) (h : s.val < e.val) :
    ∃ s1 : Std.Usize,
      Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  have hlt : s < e := h
  obtain ⟨s1, hs1_eq, hs1_val⟩ := usize_add_ok s 1#usize (by have := e.hBounds; scalar_tac)
  refine ⟨s1, ?_, by simpa using hs1_val⟩
  unfold Aeneas.Std.Mono.range_next_usize
  simp only [hlt, ↓reduceIte, hs1_eq, bind_ok]

private theorem range_next_ge (s e : Std.Usize) (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hlt : ¬ (s < e) := h
  unfold Aeneas.Std.Mono.range_next_usize
  simp only [hlt, ↓reduceIte]

private theorem uint3_eq : typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
  unfold typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem uint4_eq : typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE = 2#usize := by
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem uint9_eq : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
  unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem uint22_eq : typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE = 128#usize := by
  unfold typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

/-- Updating a subslice `[off..off+len]` of a byte array via `array_index_mut_range` +
    `slice_copy_from_slice`. -/
private theorem copy_into_array_range {N : Std.Usize}
    (dst : Array Std.U8 N) (src : Slice Std.U8) (off len : Std.Usize)
    (hend : off.val + len.val ≤ N.val)
    (hsrc : src.val.length = len.val) :
    ∃ (dst' : Array Std.U8 N) (i_end : Std.Usize) (sub : Slice Std.U8) (back : Slice Std.U8 → Array Std.U8 N),
      (off + len : Result Std.Usize) = ok i_end ∧
      Aeneas.Std.Mono.array_index_mut_range dst { start := off, «end» := i_end } = ok (sub, back) ∧
      Aeneas.Std.Mono.slice_copy_from_slice sub src = ok src ∧
      back src = dst' ∧
      ∀ idx (hidx : idx < N.val),
        dst'.val[idx]'(by rw [dst'.property]; exact hidx) =
          if h : off.val ≤ idx ∧ idx < off.val + len.val then
            src.val[idx - off.val]'(by omega)
          else
            dst.val[idx]'(by rw [dst.property]; exact hidx) := by
  have hmax : off.val + len.val ≤ Std.Usize.max := by
    have := N.hBounds; scalar_tac
  obtain ⟨i_end, hi_eq, hi_val⟩ := usize_add_ok off len hmax
  have h_le1 : off.val ≤ i_end.val := by omega
  have h_le2 : i_end.val ≤ dst.val.length := by rw [dst.property]; omega
  have hdst_bound : dst.val.length ≤ Std.Usize.max := by
    rw [dst.property]; scalar_tac
  have hslice_bound : (List.slice off.val i_end.val dst.val).length ≤ Std.Usize.max := by
    unfold List.slice
    simp only [List.length_take, List.length_drop, dst.property]
    have := N.hBounds; scalar_tac
  set sub : Slice Std.U8 := Slice.from (List.slice off.val i_end.val dst.val) hslice_bound
  set back : Slice Std.U8 → Array Std.U8 N := fun s' =>
    dst.from_slice (Slice.from (dst.val.setSlice! off.val s'.val)
      (by rw [List.length_setSlice!]; exact hdst_bound))
  have hrange : Aeneas.Std.Mono.array_index_mut_range dst { start := off, «end» := i_end } =
      ok (sub, back) := by
    unfold Aeneas.Std.Mono.array_index_mut_range Aeneas.Std.Mono.slice_index_mut_range
    have hslice_mut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := off, «end» := i_end }
        (Array.to_slice dst) =
        ok (sub, fun s' => Slice.from (dst.val.setSlice! off.val s'.val)
          (by rw [List.length_setSlice!]; exact hdst_bound)) := by
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      have hle_u : off ≤ i_end := h_le1
      have hcond : off ≤ i_end ∧ i_end.val ≤ (Array.to_slice dst).val.length := by
        simpa [Array.to_slice, Slice.from_val] using And.intro hle_u h_le2
      simp only [Array.to_slice, Slice.length, Slice.from_val, hle_u, h_le2, and_self, ↓reduceIte]
      rfl
    unfold Array.to_slice_mut
    change (do
      let (s', b') ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := off, «end» := i_end } (Array.to_slice dst)
      ok (s', fun sub' => dst.from_slice (b' sub'))) = ok (sub, back)
    rw [hslice_mut, bind_ok]; rfl
  have hsub_len : sub.len = src.len := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, sub, Slice.from_val, List.slice, dst.property, hsrc]
    omega
  have hcopy : Aeneas.Std.Mono.slice_copy_from_slice sub src = ok src := by
    unfold Aeneas.Std.Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
    simp only [hsub_len, ↓reduceIte]
  let dst' : Array Std.U8 N := Array.from (dst.val.setSlice! off.val src.val)
    (by rw [List.length_setSlice!, dst.property])
  have hfrom_slice : back src = dst' := by
    dsimp only [back]
    unfold Array.from_slice
    have hlen_set : (Slice.from (dst.val.setSlice! off.val src.val)
        (by rw [List.length_setSlice!]; exact hdst_bound)).val.length = N.val := by
      simp [Slice.from_val, dst.property]
    rw [dite_eq_left hlen_set]
    simp only [dst', Slice.from_val]
  refine ⟨dst', i_end, sub, back, hi_eq, hrange, hcopy, hfrom_slice, ?_⟩
  intro idx hidx
  have hmin : min src.val.length (dst.val.length - off.val) = len.val := by
    rw [hsrc, dst.property]; omega
  have htake_len : (dst.val.take off.val).length = off.val := by
    rw [List.length_take, dst.property]; omega
  have hmid_len : (src.val.take len.val).length = len.val := by
    rw [List.length_take, hsrc]; omega
  have hleft_len : (dst.val.take off.val ++ src.val.take len.val).length = off.val + len.val := by
    rw [List.length_append, htake_len, hmid_len]
  simp only [dst', Array.from_val, List.setSlice!, hmin]
  by_cases h1 : idx < off.val
  · have hnot : ¬ (off.val ≤ idx ∧ idx < off.val + len.val) := by omega
    rw [dite_eq_right hnot]
    rw [List.getElem_append_left (by rw [hleft_len]; omega)]
    rw [List.getElem_append_left (by rw [htake_len]; omega)]
    rw [List.getElem_take]
  · by_cases h2 : idx < off.val + len.val
    · have hin : off.val ≤ idx ∧ idx < off.val + len.val := ⟨by omega, h2⟩
      rw [dite_eq_left hin]
      rw [List.getElem_append_left (by rw [hleft_len]; omega)]
      rw [List.getElem_append_right (by rw [htake_len]; omega)]
      rw [List.getElem_take]
      congr 1; omega
    · have hnot : ¬ (off.val ≤ idx ∧ idx < off.val + len.val) := by omega
      rw [dite_eq_right hnot]
      rw [List.getElem_append_right (by rw [hleft_len]; omega)]
      rw [List.getElem_drop]
      congr 1; omega

/-- Taking the first byte of `core.num.U128.to_le_bytes x` gives `x.val % 256`. -/
private theorem u128_to_le_bytes_get0 (x : Std.U128) :
    ((core.num.U128.to_le_bytes x).val[0]'(by simp [(core.num.U128.to_le_bytes x).property])).val =
      x.val % 256 := by
  simp only [core.num.U128.to_le_bytes, Array.from_val, List.getElem_map]
  change (x.bv.toLEBytes[0]'(by simp [BitVec.toLEBytes_length])).toNat = x.bv.toNat % 256
  simp [BitVec.toLEBytes]

private theorem u128_shift_left_ok (u : Std.U128) (s : Std.Usize) (hs : s.val < 128) :
    (u <<< s : Result Std.U128) = ok ⟨u.bv <<< s.val⟩ := by
  change UScalar.shiftLeft_UScalar u s = ok ⟨u.bv <<< s.val⟩
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  have hlt : s.val < UScalarTy.U128.numBits := hs
  rw [ite_eq_left hlt]
  rfl

private theorem from_u128_u32_val (e : Std.U32) :
    (core.convert.num.FromU128U32.from e).val = e.val := by
  change (BitVec.setWidth 128 e.bv).toNat = e.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := e.hBounds; omega)

/-- Packing two 4-bit values into a `U128` via `x = u128(e0) ||| (u128(e1) <<< 4)`. -/
private theorem pack_two_4bit_u128_val (e0 e1 : Std.U32) (h0 : e0.val < 16) (h1 : e1.val < 16) :
    let u0 := core.convert.num.FromU128U32.from e0
    let u1 := core.convert.num.FromU128U32.from e1
    let x1 : Std.U128 := 0#u128 ||| ⟨u0.bv <<< 0⟩
    let x2 : Std.U128 := x1 ||| ⟨u1.bv <<< 4⟩
    x2.val = e0.val + 16 * e1.val := by
  intro u0 u1 x1 x2
  have hu0_val : u0.bv.toNat = e0.val := from_u128_u32_val e0
  have hu1_val : u1.bv.toNat = e1.val := from_u128_u32_val e1
  have hx1_bv : x1.bv = u0.bv := by
    change (0#128 ||| (u0.bv <<< 0)) = u0.bv; simp
  have hx2_bv : x2.bv = u0.bv ||| (u1.bv <<< 4) := by
    change (x1.bv ||| (u1.bv <<< 4)) = _; rw [hx1_bv]
  change x2.bv.toNat = e0.val + 16 * e1.val
  rw [hx2_bv]
  have hdisj : u0.bv &&& (u1.bv <<< 4) = 0#128 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_zero]
    have hmod : u1.bv.toNat <<< 4 % 2 ^ 128 = u1.bv.toNat * 16 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [hmod]
    have hlt0 : u0.bv.toNat < 16 := by omega
    have hlt1 : u1.bv.toNat < 16 := by omega
    have hnat : ∀ a : Fin 16, ∀ b : Fin 16, a.val &&& (b.val * 16) = 0 := by decide
    exact hnat ⟨u0.bv.toNat, hlt0⟩ ⟨u1.bv.toNat, hlt1⟩
  have hadd := BitVec.add_eq_or_of_and_eq_zero u0.bv (u1.bv <<< 4) hdisj
  rw [← hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ## Part 1: `simple_bit_pack` (single polynomial, 4-bit packing → 128 bytes) -/

/-- Predicate: every coefficient of a Rust polynomial lies in `[0, 15]` (the `w1` range for ML-DSA-65). -/
def isW1Poly65 (p : module_lattice.algebra.Polynomial) : Prop :=
  ∀ i (hi : i < 256), (p.val[i]'(by rw [p.property]; exact hi)).val < 16

/-- Predicate: every polynomial in a 6-vector has coefficients in `[0, 15]`. -/
def isW1Vec65 (v : module_lattice.algebra.Vector_2) : Prop :=
  ∀ k (hk : k < 6), isW1Poly65 (v.val[k]'(by rw [v.property]; exact hk))

/-- Convert a Rust polynomial to VCVio `Rq`. -/
def polyToRq (p : module_lattice.algebra.Polynomial) : Rq :=
  Vector.ofFn fun i : Fin ringDegree =>
    ((p.val[i.val]'(by rw [p.property]; exact i.isLt)).val : Coeff)

/-- Convert a Rust 6-vector to VCVio `Vector High MLDSA.mldsa65.k`. -/
def vecToHigh65 (v : module_lattice.algebra.Vector_2) : Vector High MLDSA.mldsa65.k :=
  Vector.ofFn fun k : Fin MLDSA.mldsa65.k =>
    polyToRq (v.val[k.val]'(by rw [v.property]; exact k.isLt))

/-- Inner loop of `simple_bit_pack` is panic-free on ANY polynomial and packs 2 4-bit coeffs. -/
private theorem simple_bit_pack_inner_ok (poly : module_lattice.algebra.Polynomial)
    (block : Std.Usize) (hb : block.val < 128) :
    ∃ (v_off : Std.Usize) (x : Std.U128),
      (block * 2#usize : Result Std.Usize) = ok v_off ∧
      v_off.val = 2 * block.val ∧
      ml_dsa.encode.simple_bit_pack_loop0_loop0 { start := 0#usize, «end» := 2#usize } poly v_off 0#u128 =
        ok (poly, x) ∧
      (isW1Poly65 poly →
        x.val = (poly.val[2 * block.val]'(by rw [poly.property]; simp; omega)).val +
          16 * (poly.val[2 * block.val + 1]'(by rw [poly.property]; simp; omega)).val) := by
  obtain ⟨v_off, hv_eq, hv_val⟩ := usize_mul_ok block 2#usize (by have := block.hBounds; scalar_tac)
  have hv_val' : v_off.val = 2 * block.val := by simp at hv_val; omega
  obtain ⟨s1, hnext0, hs1⟩ := range_next_lt 0#usize 2#usize (by decide)
  have hs1_eq : s1 = 1#usize := by apply UScalar.eq_of_val_eq; simpa using hs1
  subst hs1_eq
  obtain ⟨s2, hnext1, hs2⟩ := range_next_lt 1#usize 2#usize (by decide)
  have hs2_eq : s2 = 2#usize := by apply UScalar.eq_of_val_eq; simpa using hs2
  subst hs2_eq
  have hnext2 := range_next_ge 2#usize 2#usize (by decide)
  have hadd0 : (v_off + 0#usize : Result Std.Usize) = ok v_off := by
    obtain ⟨z, hz_eq, hz_val⟩ := usize_add_ok v_off 0#usize (by have := v_off.hBounds; scalar_tac)
    have : z = v_off := by apply UScalar.eq_of_val_eq; simpa using hz_val
    subst this; exact hz_eq
  obtain ⟨v_off1, hadd1, hv1_val⟩ := usize_add_ok v_off 1#usize (by have := v_off.hBounds; scalar_tac)
  have hv1_val' : v_off1.val = 2 * block.val + 1 := by simp at hv1_val; omega
  have he0_ok := ha_index_ok poly v_off (by simp; omega)
  have he1_ok := ha_index_ok poly v_off1 (by simp; omega)
  set e0 := poly.val[v_off.val]'(by rw [poly.property]; simp; omega)
  set e1 := poly.val[v_off1.val]'(by rw [poly.property]; simp; omega)
  have hmul0 : (4#usize * 0#usize : Result Std.Usize) = ok 0#usize := by
    obtain ⟨z, hz_eq, hz_val⟩ := usize_mul_ok 4#usize 0#usize (by scalar_tac)
    have : z = 0#usize := by apply UScalar.eq_of_val_eq; simpa using hz_val
    subst this; exact hz_eq
  have hmul1 : (4#usize * 1#usize : Result Std.Usize) = ok 4#usize := by
    obtain ⟨z, hz_eq, hz_val⟩ := usize_mul_ok 4#usize 1#usize (by scalar_tac)
    have : z = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hz_val
    subst this; exact hz_eq
  set u0 := core.convert.num.FromU128U32.from e0
  set u1 := core.convert.num.FromU128U32.from e1
  have hsh0 := u128_shift_left_ok u0 0#usize (by decide)
  have hsh4 := u128_shift_left_ok u1 4#usize (by decide)
  let x1 : Std.U128 := 0#u128 ||| ⟨u0.bv <<< 0⟩
  let x2 : Std.U128 := x1 ||| ⟨u1.bv <<< 4⟩
  refine ⟨v_off, x2, hv_eq, hv_val', ?_, ?_⟩
  · unfold ml_dsa.encode.simple_bit_pack_loop0_loop0
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, poly, x1))
    · dsimp only
      unfold ml_dsa.encode.simple_bit_pack_loop0_loop0.body
      apply bind_step hnext0
      change (do
        let i ← v_off + 0#usize
        let e ← Aeneas.Std.Mono.ha_index_usize poly i
        let i1 ← lift (core.convert.num.FromU128U32.from e)
        let i2 ← typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE * 0#usize
        let i3 ← i1 <<< i2
        let x1 ← lift (0#u128 ||| i3)
        ok (cont (({ start := 1#usize, «end» := 2#usize } : core.ops.range.Range Std.Usize), poly, x1))) = _
      simp only [hadd0, bind_tc_ok, he0_ok, lift, uint3_eq, hmul0]
      rw [show core.convert.num.FromU128U32.from e0 = u0 from rfl, hsh0, bind_tc_ok]; rfl
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, poly, x2))
      · dsimp only
        unfold ml_dsa.encode.simple_bit_pack_loop0_loop0.body
        apply bind_step hnext1
        change (do
          let i ← v_off + 1#usize
          let e ← Aeneas.Std.Mono.ha_index_usize poly i
          let i1 ← lift (core.convert.num.FromU128U32.from e)
          let i2 ← typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE * 1#usize
          let i3 ← i1 <<< i2
          let x1 ← lift (x1 ||| i3)
          ok (cont (({ start := 2#usize, «end» := 2#usize } : core.ops.range.Range Std.Usize), poly, x1))) = _
        simp only [hadd1, bind_tc_ok, he1_ok, lift, uint3_eq, hmul1]
        rw [show core.convert.num.FromU128U32.from e1 = u1 from rfl, hsh4, bind_tc_ok]; rfl
      · apply loop_step_done
        dsimp only
        unfold ml_dsa.encode.simple_bit_pack_loop0_loop0.body
        rw [hnext2, bind_ok]; rfl
  · intro hw1
    have h0 : e0.val < 16 := hw1 v_off.val (by omega)
    have h1 : e1.val < 16 := hw1 v_off1.val (by omega)
    have hval := pack_two_4bit_u128_val e0 e1 h0 h1
    simpa only [x2, x1, u0, u1, e0, e1, hv_val', hv1_val'] using hval

/-- `ml_dsa.encode.simple_bit_pack` is panic-free on all polynomials and refines
    `MLDSA.Concrete.simpleBitPackPoly (polyToRq poly) 15` on all `w1` polynomials. -/
theorem simple_bit_pack_refines_vcvio (poly : module_lattice.algebra.Polynomial) :
    ∃ out : Array Std.U8 128#usize,
      ml_dsa.encode.simple_bit_pack poly = ok out ∧
      (isW1Poly65 poly →
        ∀ idx (hidx : idx < 128),
          (out.val[idx]'(by rw [out.property]; exact hidx)).val =
            ((simpleBitPackPoly (polyToRq poly) 15)[idx]'(by rw [simpleBitPackPoly_15_size]; exact hidx)).toNat) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 128 - start.val → start.val ≤ 128 →
      ∀ (acc : Array Std.U8 128#usize),
      ∃ out : Array Std.U8 128#usize,
        ml_dsa.encode.simple_bit_pack_loop0 { start := start, «end» := 128#usize } poly 2#usize 1#usize acc = ok out ∧
        (isW1Poly65 poly →
          ∀ idx (hidx : idx < 128),
            if start.val ≤ idx then
              (out.val[idx]'(by rw [out.property]; exact hidx)).val =
                (poly.val[2 * idx]'(by rw [poly.property]; simp; omega)).val +
                  16 * (poly.val[2 * idx + 1]'(by rw [poly.property]; simp; omega)).val
            else
              out.val[idx]'(by rw [out.property]; exact hidx) =
                acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      have hge : ¬ start.val < 128 := by omega
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.encode.simple_bit_pack_loop0
        apply loop_step_done
        dsimp only
        unfold ml_dsa.encode.simple_bit_pack_loop0.body
        rw [range_next_ge start 128#usize hge, bind_ok]; rfl
      · intro _ idx hidx
        rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 128 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 128#usize hs_lt
      obtain ⟨v_off, x, hv_eq, hv_val, hinner, hx_w1⟩ := simple_bit_pack_inner_ok poly start hs_lt
      have hb_mul : (start * 1#usize : Result Std.Usize) = ok start := by
        obtain ⟨z, hz_eq, hz_val⟩ := usize_mul_ok start 1#usize (by have := start.hBounds; scalar_tac)
        have : z = start := by apply UScalar.eq_of_val_eq; simpa using hz_val
        subst this; exact hz_eq
      set xb := core.num.U128.to_le_bytes x
      have hsrc_bound : (List.slice 0 1 xb.val).length ≤ Std.Usize.max := by
        unfold List.slice; simp [List.length_take, xb.property]; scalar_tac
      set src : Slice Std.U8 := Slice.from (List.slice 0 1 xb.val) hsrc_bound
      have hslice_to : Aeneas.Std.Mono.array_index_range_to xb { «end» := 1#usize } = ok src := by
        unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
          core.slice.index.SliceIndexRangeToUsizeSlice.index Array.to_slice
        have hle16 : (1#usize).val ≤ (Slice.from xb.val (by rw [xb.property]; scalar_tac)).length := by
          simp only [Slice.length, Slice.from_val, xb.property]; decide
        simp only [hle16, ↓reduceIte, src, Slice.from_val]; rfl
      have hsrc_len : src.val.length = 1 := by
        simp only [src, Slice.from_val]
        unfold List.slice
        simp [xb.property]
      obtain ⟨acc1, i_end, sub, back, hi_eq, hrange, hcopy, hback, hacc1_spec⟩ :=
        copy_into_array_range acc src start 1#usize (by simp; omega) hsrc_len
      obtain ⟨out, hloop', hout_spec⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨out, ?_, ?_⟩
      · unfold ml_dsa.encode.simple_bit_pack_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 128#usize }, poly, acc1))
        · dsimp only
          unfold ml_dsa.encode.simple_bit_pack_loop0.body
          apply bind_step hnext
          change (do
            let v_off ← start * 2#usize
            let b_off ← start * 1#usize
            let iter2 ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 2#usize }
            let (poly1, x) ← ml_dsa.encode.simple_bit_pack_loop0_loop0 iter2 poly v_off 0#u128
            let xb ← lift (core.num.U128.to_le_bytes x)
            let i ← b_off + 1#usize
            let (s, array_index_mut_range_back) ← Aeneas.Std.Mono.array_index_mut_range acc { start := b_off, «end» := i }
            let s1 ← Aeneas.Std.Mono.array_index_range_to xb { «end» := 1#usize }
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            let bytes1 := array_index_mut_range_back s2
            ok (cont (({ start := start1, «end» := 128#usize } : core.ops.range.Range Std.Usize), poly1, bytes1))) = _
          simp only [hv_eq, bind_tc_ok, hb_mul, Aeneas.Std.Mono.range_into_iter, hinner, lift,
            hi_eq, hrange]
          rw [show core.num.U128.to_le_bytes x = xb from rfl, hslice_to, bind_tc_ok, hcopy, bind_tc_ok, hback]
        · exact hloop'
      · intro hw1 idx hidx
        have hspec := hout_spec hw1 idx hidx
        by_cases hge : start.val ≤ idx
        · rw [ite_eq_left hge]
          by_cases hgt : start1.val ≤ idx
          · rw [ite_eq_left hgt] at hspec; exact hspec
          · have heq : idx = start.val := by omega
            subst heq
            rw [ite_eq_right hgt] at hspec
            rw [hspec, hacc1_spec start.val hidx]
            rw [dite_eq_left (by simp)]
            simp only [src, Slice.from_val, Nat.sub_self, List.slice, List.drop_zero, List.getElem_take]
            rw [u128_to_le_bytes_get0, hx_w1 hw1]
            have h0' := hw1 (2 * start.val) (by omega)
            have h1 := hw1 (2 * start.val + 1) (by omega)
            omega
        · rw [ite_eq_right hge]
          rw [ite_eq_right (by omega)] at hspec
          rw [hspec, hacc1_spec idx hidx]
          rw [dite_eq_right (by omega)]
  obtain ⟨out, hloop_ok, hout_spec⟩ := hloop 128 0#usize rfl (by decide) (Array.repeat 128#usize 0#u8)
  refine ⟨out, ?_, ?_⟩
  · unfold ml_dsa.encode.simple_bit_pack
    rw [uint3_eq, uint4_eq]
    have h1 : (4#usize * 2#usize : Result Std.Usize) = ok 8#usize := by
      obtain ⟨z, hz_eq, hz_val⟩ := usize_mul_ok 4#usize 2#usize (by scalar_tac)
      have : z = 8#usize := by apply UScalar.eq_of_val_eq; simpa using hz_val
      subst this; exact hz_eq
    have h2 : (8#usize / 8#usize : Result Std.Usize) = ok 1#usize := by
      obtain ⟨z, hz_eq, hz_val⟩ := usize_div_ok 8#usize 8#usize (by decide)
      have : z = 1#usize := by apply UScalar.eq_of_val_eq; simpa using hz_val
      subst this; exact hz_eq
    have h3 : (256#usize / 2#usize : Result Std.Usize) = ok 128#usize := by
      obtain ⟨z, hz_eq, hz_val⟩ := usize_div_ok 256#usize 2#usize (by decide)
      have : z = 128#usize := by apply UScalar.eq_of_val_eq; simpa using hz_val
      subst this; exact hz_eq
    have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 128#usize)) =
        ok (Array.repeat 128#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [h1, h2, h3, hdef, Aeneas.Std.Mono.range_into_iter, bind_ok]
    exact hloop_ok
  · intro hw1 idx hidx
    have hs := hout_spec hw1 idx hidx
    simp only [show (0#usize).val ≤ idx from Nat.zero_le _, ↓reduceIte] at hs
    rw [hs, simpleBitPackPoly_15_getElem (polyToRq poly) idx hidx]
    simp only [polyToRq, Vector.get_ofFn]
    have hmod : MLDSA.modulus = 8380417 := rfl
    have h0 : (poly.val[2 * idx]'(by rw [poly.property]; simp; omega)).val < 16 := hw1 (2 * idx) (by omega)
    have h1 : (poly.val[2 * idx + 1]'(by rw [poly.property]; simp; omega)).val < 16 := hw1 (2 * idx + 1) (by omega)
    have hv0 : ((poly.val[2 * idx]'(by rw [poly.property]; simp; omega)).val : Coeff).val =
        (poly.val[2 * idx]'(by rw [poly.property]; simp; omega)).val :=
      ZMod.val_natCast_of_lt (by rw [hmod]; omega)
    have hv1 : ((poly.val[2 * idx + 1]'(by rw [poly.property]; simp; omega)).val : Coeff).val =
        (poly.val[2 * idx + 1]'(by rw [poly.property]; simp; omega)).val :=
      ZMod.val_natCast_of_lt (by rw [hmod]; omega)
    rw [hv0, hv1, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1]
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (show (poly.val[2 * idx]'(by rw [poly.property]; simp; omega)).val + 16 * (poly.val[2 * idx + 1]'(by rw [poly.property]; simp; omega)).val < 256 by omega)]

/-! ## Part 2: `encode_w1` / `simple_bit_pack_vec` (6 polynomials → 768 bytes) -/

/-- `ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.encode_w1` is panic-free on all vectors
    and refines `MLDSA.Concrete.w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1)` on all `w1` vectors. -/
theorem encode_w1_refines_vcvio (w1 : module_lattice.algebra.Vector_2) :
    ∃ out : Array Std.U8 768#usize,
      ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.encode_w1 w1 = ok out ∧
      (isW1Vec65 w1 →
        ∀ idx (hidx : idx < 768),
          (out.val[idx]'(by rw [out.property]; exact hidx)).val =
            ((w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1))[idx]'(by rw [w1EncodeBytes_mldsa65_size]; exact hidx)).toNat) := by
  have hloop : ∀ (rem : ℕ) (start : Std.Usize), rem = 6 - start.val → start.val ≤ 6 →
      ∀ (acc : Array Std.U8 768#usize),
      ∃ out : Array Std.U8 768#usize,
        ml_dsa.encode.simple_bit_pack_vec_loop { start := start, «end» := 6#usize } w1 128#usize acc = ok out ∧
        (isW1Vec65 w1 →
          ∀ idx (hidx : idx < 768),
            if start.val * 128 ≤ idx then
              (out.val[idx]'(by rw [out.property]; exact hidx)).val =
                ((w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1))[idx]'(by rw [w1EncodeBytes_mldsa65_size]; exact hidx)).toNat
            else
              out.val[idx]'(by rw [out.property]; exact hidx) =
                acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      have hge : ¬ start.val < 6 := by omega
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.encode.simple_bit_pack_vec_loop
        apply loop_step_done
        dsimp only
        unfold ml_dsa.encode.simple_bit_pack_vec_loop.body
        rw [range_next_ge start 6#usize hge, bind_ok]; rfl
      · intro _ idx hidx
        rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 6 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 6#usize hs_lt
      have hp_ok := ha_index_ok w1 start (by simp; omega)
      set p := w1.val[start.val]'(by rw [w1.property]; exact hs_lt)
      obtain ⟨enc, henc_ok, henc_spec⟩ := simple_bit_pack_refines_vcvio p
      obtain ⟨off, hoff_eq, hoff_val⟩ := usize_mul_ok start 128#usize (by have := start.hBounds; scalar_tac)
      have hoff_val' : off.val = start.val * 128 := by simpa using hoff_val
      set src := Array.to_slice enc
      have hsrc_len : src.val.length = 128 := by simp [src, Array.to_slice, enc.property]
      obtain ⟨acc1, i_end, sub, back, hi_eq, hrange, hcopy, hback, hacc1_spec⟩ :=
        copy_into_array_range acc src off 128#usize (by simp; omega) hsrc_len
      obtain ⟨out, hloop', hout_spec⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨out, ?_, ?_⟩
      · unfold ml_dsa.encode.simple_bit_pack_vec_loop
        apply loop_step_cont (a' := ({ start := start1, «end» := 6#usize }, w1, acc1))
        · dsimp only
          unfold ml_dsa.encode.simple_bit_pack_vec_loop.body
          apply bind_step hnext
          change (do
            let p ← Aeneas.Std.Mono.ha_index_usize w1 start
            let enc ← ml_dsa.encode.simple_bit_pack p
            let off ← start * 128#usize
            let i1 ← off + 128#usize
            let (s, array_index_mut_range_back) ← Aeneas.Std.Mono.array_index_mut_range acc { start := off, «end» := i1 }
            let s1 ← Aeneas.Std.Mono.ha_as_slice enc
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            let out1 := array_index_mut_range_back s2
            ok (cont (({ start := start1, «end» := 6#usize } : core.ops.range.Range Std.Usize), w1, out1))) = _
          simp only [hp_ok, bind_tc_ok, henc_ok, hoff_eq, hi_eq, hrange,
            Aeneas.Std.Mono.ha_as_slice]
          rw [show Array.to_slice enc = src from rfl, hcopy, bind_tc_ok, hback]
        · exact hloop'
      · intro hw1 idx hidx
        have hspec := hout_spec hw1 idx hidx
        by_cases hge : start.val * 128 ≤ idx
        · rw [ite_eq_left hge]
          by_cases hgt : start1.val * 128 ≤ idx
          · rw [ite_eq_left hgt] at hspec; exact hspec
          · rw [ite_eq_right hgt] at hspec
            rw [hspec, hacc1_spec idx hidx]
            rw [dite_eq_left (by simp [hoff_val']; omega)]
            simp only [src, Array.to_slice, Slice.from_val, hoff_val']
            have hrem_lt : idx - start.val * 128 < 128 := by omega
            have hpoly_spec := henc_spec (hw1 start.val hs_lt) (idx - start.val * 128) hrem_lt
            rw [hpoly_spec, simpleBitPackPoly_15_getElem _ _ hrem_lt]
            have hw1_get := w1EncodeBytes_mldsa65_getElem (vecToHigh65 w1) start.val (idx - start.val * 128) hs_lt hrem_lt
            have hba_eq : (w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1))[idx]'(by rw [w1EncodeBytes_mldsa65_size]; exact hidx) =
                (w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1))[start.val * 128 + (idx - start.val * 128)]'(by rw [w1EncodeBytes_mldsa65_size]; omega) := by
              congr 1; omega
            rw [hba_eq, hw1_get]
            simp only [vecToHigh65, Vector.get_ofFn]
            rfl
        · rw [ite_eq_right hge]
          rw [ite_eq_right (by omega)] at hspec
          rw [hspec, hacc1_spec idx hidx]
          rw [dite_eq_right (by simp [hoff_val']; omega)]
  obtain ⟨out, hloop_ok, hout_spec⟩ := hloop 6 0#usize rfl (by decide) (Array.repeat 768#usize 0#u8)
  refine ⟨out, ?_, ?_⟩
  · unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.encode_w1 ml_dsa.encode.simple_bit_pack_vec
    rw [uint9_eq, uint22_eq]
    have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 768#usize)) =
        ok (Array.repeat 768#usize 0#u8) := by
      simp only [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    simp only [hdef, Aeneas.Std.Mono.range_into_iter, bind_ok]
    exact hloop_ok
  · intro hw1 idx hidx
    have hs := hout_spec hw1 idx hidx
    simpa using hs

end MlDsaExtracted.W1EncodeSpec
