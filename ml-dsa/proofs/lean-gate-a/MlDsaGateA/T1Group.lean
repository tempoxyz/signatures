import MlDsaGateA.Arithmetic

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

/-! Prefix of the shared specification's 64-step fold. -/
def pkPrefix (bytes : _root_.Array UInt8) (offset n : Nat) : _root_.Array Nat :=
  (List.range n).foldl (fun acc g =>
    let base := offset + 5 * g
    let v := bytes[base]!.toNat + bytes[base+1]!.toNat * 256 +
      bytes[base+2]!.toNat * 65536 + bytes[base+3]!.toNat * 16777216 +
      bytes[base+4]!.toNat * 4294967296
    acc.push (v % 1024) |>.push ((v / 1024) % 1024) |>.push ((v / 1048576) % 1024)
      |>.push ((v / 1073741824) % 1024)) #[]

theorem pkPrefix_full (bytes : _root_.Array UInt8) (offset : Nat) :
    pkPrefix bytes offset 64 = Spec.Fips204.simpleBitUnpack10 bytes offset := rfl

def coeffPrefix (out : Polynomial) (n : Nat) : _root_.Array Nat :=
  ((out.val.take n).map (·.val)).toArray

theorem write (out : Polynomial) (i : Usize) (x : Elem) (n : Nat) (hi : i.val = n) (hn : n < 256) :
    coeffPrefix (out.set i x) (n + 1) = (coeffPrefix out n).push x.val := by
  subst n
  unfold coeffPrefix
  rw [Array.set_val_eq, prefix_write _ _ _ (by rw [out.property]; exact hn)]
  simp

theorem get_byte (enc : Slice Std.U8) (ys : List UInt8) (off : Nat)
    (hs : enc.val.map byte = (ys.drop off).take 5) (hlen : off + 5 ≤ ys.length)
    (i : Usize) (h : i.val < 5) :
    ∃ x, Slice.index_usize enc i = ok x ∧ x.val = (ys.toArray[off+i.val]!).toNat := by
  have hi : i.val < enc.val.length := by
    have he := congrArg List.length hs
    simp only [List.length_map, List.length_take, List.length_drop] at he
    omega
  refine ⟨_, slice_index_ok enc i hi, ?_⟩
  have hx := congrArg (fun l => l[i.val]?) hs
  have hy : off + i.val < ys.length := by omega
  simp only [List.getElem?_map, List.getElem?_take, h, ↓reduceIte, List.getElem?_drop,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hy, Option.map_some, Option.some.injEq] at hx
  rw [HintFacts.toArray_getElem!_toNat ys _ hy, ← hx]; rfl

set_option maxHeartbeats 2400000 in
theorem t1_step (enc : Slice Std.U8) (ys : List UInt8) (off : Nat)
    (henc : enc.val.map byte = (ys.drop off).take 320) (hsize : off + 320 ≤ ys.length)
    (i : Usize) (hi : i.val < 64) (out : Polynomial)
    (hp : coeffPrefix out (4*i.val) = pkPrefix ys.toArray off i.val) :
    ∃ i' out', decode_t1_poly_inline_loop.body enc {start := i, «end» := 64#usize} out =
      ok (cont ({start := i', «end» := 64#usize}, out')) ∧
      i'.val = i.val + 1 ∧ coeffPrefix out' (4*i'.val) = pkPrefix ys.toArray off i'.val := by
  have hlen : enc.val.length = 320 := by
    have he := congrArg List.length henc
    simp only [List.length_map, List.length_take, List.length_drop] at he
    omega
  obtain ⟨i', hnext, hi'⟩ := range_next_lt i 64#usize hi
  obtain ⟨st, hst, hsv⟩ := usize_mul_ok 5#usize i (by scalar_tac)
  obtain ⟨en, hen, hev⟩ := usize_add_ok st 5#usize (by scalar_tac)
  change st.val = 5 * i.val at hsv
  change en.val = st.val + 5 at hev
  obtain ⟨s, hs, hval⟩ := slice_index_range_ok enc st en (by omega) (by omega)
  have hslice : s.val.map byte = (ys.drop (off + 5 * i.val)).take 5 := by
    rw [hval, List.map_take, List.map_drop, henc, List.drop_take, List.drop_drop, List.take_take,
      hsv, show en.val - 5 * i.val = 5 from by omega, Nat.min_eq_left (by omega)]
  have hidx : (off + 5 * i.val) + 5 ≤ ys.length := by omega
  obtain ⟨b0, hb0, hv0⟩ := get_byte s ys _ hslice hidx 0#usize (by decide)
  have hl0 : b0.val < 256 := by scalar_tac
  obtain ⟨b1, hb1, hv1⟩ := get_byte s ys _ hslice hidx 1#usize (by decide)
  have hl1 : b1.val < 256 := by scalar_tac
  obtain ⟨b2, hb2, hv2⟩ := get_byte s ys _ hslice hidx 2#usize (by decide)
  have hl2 : b2.val < 256 := by scalar_tac
  obtain ⟨b3, hb3, hv3⟩ := get_byte s ys _ hslice hidx 3#usize (by decide)
  have hl3 : b3.val < 256 := by scalar_tac
  obtain ⟨b4, hb4, hv4⟩ := get_byte s ys _ hslice hidx 4#usize (by decide)
  have hl4 : b4.val < 256 := by scalar_tac
  let v0 := core.convert.num.FromU64U8.from b0
  have hw0 : v0.val = b0.val := from_u64_u8_val _
  obtain ⟨t1, ht1, hw1⟩ := shifted_byte v0 b1 8#i32 8 rfl (by decide) (by omega)
  let v1 := v0 ||| t1
  change v1.val = v0.val + b1.val * 256 at hw1
  obtain ⟨t2, ht2, hw2⟩ := shifted_byte v1 b2 16#i32 16 rfl (by decide) (by omega)
  let v2 := v1 ||| t2
  change v2.val = v1.val + b2.val * 65536 at hw2
  obtain ⟨t3, ht3, hw3⟩ := shifted_byte v2 b3 24#i32 24 rfl (by decide) (by omega)
  let v3 := v2 ||| t3
  change v3.val = v2.val + b3.val * 16777216 at hw3
  obtain ⟨t4, ht4, hw4⟩ := shifted_byte v3 b4 32#i32 32 rfl (by decide) (by omega)
  let v4 := v3 ||| t4
  change v4.val = v3.val + b4.val * 4294967296 at hw4
  have hv : v4.val = b0.val + b1.val * 256 + b2.val * 65536 +
      b3.val * 16777216 + b4.val * 4294967296 := by rw [hw4, hw3, hw2, hw1, hw0]
  obtain ⟨c0, hc0, hcv0⟩ := trunc10 v4
  obtain ⟨u1, hu1, huv1⟩ := u64_shr_i32_ok v4 10#i32 (by decide) (by decide)
  change u1.val = v4.val / 1024 at huv1
  obtain ⟨c1, hc1, hcv1⟩ := trunc10 u1
  obtain ⟨u2, hu2, huv2⟩ := u64_shr_i32_ok v4 20#i32 (by decide) (by decide)
  change u2.val = v4.val / 1048576 at huv2
  obtain ⟨c2, hc2, hcv2⟩ := trunc10 u2
  obtain ⟨u3, hu3, huv3⟩ := u64_shr_i32_ok v4 30#i32 (by decide) (by decide)
  change u3.val = v4.val / 1073741824 at huv3
  obtain ⟨c3, hc3, hcv3⟩ := trunc10 u3
  obtain ⟨j0,hj0,hjv0⟩ := usize_mul_ok 4#usize i (by scalar_tac)
  change j0.val = 4 * i.val at hjv0
  have hmut0 := array_index_mut_ok out j0 (by change j0.val < 256; omega)
  let p0 := out.set j0 c0
  have hp0 : coeffPrefix p0 (4*i.val+0+1) = (coeffPrefix out (4*i.val+0)).push c0.val :=
    write out j0 c0 _ (by omega) (by omega)
  obtain ⟨j1,hj1,hjv1⟩ := usize_add_ok j0 1#usize (by scalar_tac)
  change j1.val = j0.val + 1 at hjv1
  have hmut1 := array_index_mut_ok p0 j1 (by change j1.val < 256; omega)
  let p1 := p0.set j1 c1
  have hp1 : coeffPrefix p1 (4*i.val+1+1) = (coeffPrefix p0 (4*i.val+1)).push c1.val :=
    write p0 j1 c1 _ (by omega) (by omega)
  obtain ⟨j2,hj2,hjv2⟩ := usize_add_ok j0 2#usize (by scalar_tac)
  change j2.val = j0.val + 2 at hjv2
  have hmut2 := array_index_mut_ok p1 j2 (by change j2.val < 256; omega)
  let p2 := p1.set j2 c2
  have hp2 : coeffPrefix p2 (4*i.val+2+1) = (coeffPrefix p1 (4*i.val+2)).push c2.val :=
    write p1 j2 c2 _ (by omega) (by omega)
  obtain ⟨j3,hj3,hjv3⟩ := usize_add_ok j0 3#usize (by scalar_tac)
  change j3.val = j0.val + 3 at hjv3
  have hmut3 := array_index_mut_ok p2 j3 (by change j3.val < 256; omega)
  let p3 := p2.set j3 c3
  have hp3 : coeffPrefix p3 (4*i.val+3+1) = (coeffPrefix p2 (4*i.val+3)).push c3.val :=
    write p2 j3 c3 _ (by omega) (by omega)
  refine ⟨i', p3, ?_, hi', ?_⟩
  · unfold decode_t1_poly_inline_loop.body
    simp [hnext, lift, zero_shift, module_lattice.algebra.ElemBaseField.new]
    apply bind_step hst
    apply bind_step hen
    apply bind_step hs
    apply bind_step hb0
    apply bind_step hb1
    apply bind_step ht1
    apply bind_step hb2
    apply bind_step ht2
    apply bind_step hb3
    apply bind_step ht3
    apply bind_step hb4
    apply bind_step ht4
    apply bind_step hc0
    apply bind_step hu1
    apply bind_step hc1
    apply bind_step hu2
    apply bind_step hc2
    apply bind_step hu3
    apply bind_step hc3
    apply bind_step hj0
    apply bind_step hmut0
    apply bind_step hj1
    apply bind_step hmut1
    apply bind_step hj2
    apply bind_step hmut2
    apply bind_step hj3
    apply bind_step hmut3
    rfl
  · rw [hi', show 4*(i.val+1) = 4*i.val+3+1 by omega, hp3, hp2, hp1, hp0, Nat.add_zero, hp]
    rw [hcv0,hcv1,hcv2,hcv3,huv1,huv2,huv3,hv,hv0,hv1,hv2,hv3,hv4]
    unfold pkPrefix
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

end MlDsaGateA.DecodeStrict
