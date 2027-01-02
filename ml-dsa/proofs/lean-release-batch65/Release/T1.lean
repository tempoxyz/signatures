import Release.ZGroup
import Release.Verify

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a
open ml_dsa.encode module_lattice.algebra Spec.Fips204

namespace MlRelease.DecodeStrict
open Wire

set_option maxHeartbeats 2200000

private def scaled (x : Nat) : Nat := x * Spec.Rounding.twoPowD % Spec.Ntt.q

private theorem shift_coeff (v : Std.U64) :
    ∃ u, U32.Insts.Module_latticeTruncateTruncateU64.truncate (v &&& 1023#u64) = ok u ∧
      (Std.U32.wrapping_shl u 13#u32).val = scaled (v.val % 1024) := by
  obtain ⟨u, hu, eu⟩ := raw_coeff v 1023#u64 10 (by decide) rfl
  refine ⟨u, hu, ?_⟩
  change (u.bv <<< (13 : Nat)).toNat = v.val % 1024 * 8192 % 8380417
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat, eu]
  have h : v.val % 1024 < 1024 := Nat.mod_lt _ (by decide)
  change (v.val % 1024 * 8192) % 4294967296 = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : v.val % 1024 * 8192 < 8380417)]

private def combine (a b c d e : U8) : Std.U64 :=
  let f := core.convert.num.FromU64U8.from
  f a ||| (f b).wrapping_shl 8#u32 ||| (f c).wrapping_shl 16#u32 |||
    (f d).wrapping_shl 24#u32 ||| (f e).wrapping_shl 32#u32

private theorem combine_val (a b c d e : U8) :
    (combine a b c d e).val =
      a.val + b.val * 2^8 + c.val * 2^16 + d.val * 2^24 + e.val * 2^32 := by
  let x := core.convert.num.FromU64U8.from a
  have hx : x.val = a.val := from_u64_u8_val _
  have ha : a.val < 256 := a.hBounds
  have hb : b.val < 256 := b.hBounds
  have hc : c.val < 256 := c.hBounds
  have hd : d.val < 256 := d.hBounds
  obtain ⟨y,hy,ey⟩ := shifted_byte x b 8#u32 8 rfl (by decide) (by omega)
  obtain ⟨z,hz,ez⟩ := shifted_byte (x ||| y) c 16#u32 16 rfl (by decide) (by omega)
  obtain ⟨w,hw,ew⟩ := shifted_byte (x ||| y ||| z) d 24#u32 24 rfl (by decide) (by omega)
  obtain ⟨t,ht,et⟩ := shifted_byte (x ||| y ||| z ||| w) e 32#u32 32 rfl (by decide) (by omega)
  unfold combine
  dsimp only
  rw [hy,hz,hw,ht,et,ew,ez,ey,hx]

private def tPrefix (ys : Bytes) (off n : Nat) : _root_.Array Nat :=
  (List.range n).foldl (fun acc g =>
    let v := word5 ys.toArray (off + 5*g)
    acc.push (v % 1024) |>.push (v / 1024 % 1024) |>.push (v / 1048576 % 1024)
      |>.push (v / 1073741824 % 1024)) #[]

private def tInv (ys : Bytes) (off i : Nat) (out : Polynomial) : Prop :=
  ((out.val.take (4*i)).map (·.val)).toArray = (tPrefix ys off i).map scaled

private theorem write_t (out : Polynomial) (j : Usize) (x : Elem) (i : Nat)
    (hj : j.val = i) (hi : i < 256) :
    (out.set j x).val.take (i+1) = out.val.take i ++ [x] := by
  subst i
  rw [Array.set_val_eq, prefix_write _ _ _ (by rw [out.property]; exact hi)]

private theorem t_step (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (i : Usize) (hi : i.val < 64) (out : Polynomial) (hp : tInv ys off i.val out) :
    ∃ i' out', decode_t1_poly_inline_loop.body enc ⟨i,64#usize⟩ out =
      ok (cont (⟨i',64#usize⟩,out')) ∧ i'.val = i.val + 1 ∧ tInv ys off i'.val out' := by
  have hlen : enc.val.length = 320 := by
    have h := congrArg List.length he
    simp only [bytes, List.length_map, List.length_take, List.length_drop] at h; omega
  obtain ⟨i',hn,ei⟩ := range_next_lt i 64#usize hi
  obtain ⟨base,hb,eb⟩ := wrapping_mul_ok 5#usize i (by scalar_tac)
  change base.val = 5*i.val at eb
  obtain ⟨stop,ht,et⟩ := wrapping_add_ok base 5#usize (by scalar_tac)
  change stop.val = base.val+5 at et
  obtain ⟨s,hs,es⟩ := slice_index_range_ok enc base stop (by omega) (by omega)
  have hv : s.val.map byte = (ys.drop (off+5*i.val)).take 5 := by
    unfold bytes at he
    rw [es, List.map_take, List.map_drop, he, List.drop_take, List.drop_drop, List.take_take,
      show stop.val-base.val = 5 by omega, eb, Nat.min_eq_left (by omega)]
  have hidx : off+5*i.val+5 ≤ ys.length := by omega
  obtain ⟨b0,hb0,ev0⟩ := group_get s ys _ _ hv hidx 0#usize (by decide)
  change b0.val = ys.toArray[off+5*i.val+0]!.toNat at ev0
  obtain ⟨b1,hb1,ev1⟩ := group_get s ys _ _ hv hidx 1#usize (by decide)
  change b1.val = ys.toArray[off+5*i.val+1]!.toNat at ev1
  obtain ⟨b2,hb2,ev2⟩ := group_get s ys _ _ hv hidx 2#usize (by decide)
  change b2.val = ys.toArray[off+5*i.val+2]!.toNat at ev2
  obtain ⟨b3,hb3,ev3⟩ := group_get s ys _ _ hv hidx 3#usize (by decide)
  change b3.val = ys.toArray[off+5*i.val+3]!.toNat at ev3
  obtain ⟨b4,hb4,ev4⟩ := group_get s ys _ _ hv hidx 4#usize (by decide)
  change b4.val = ys.toArray[off+5*i.val+4]!.toNat at ev4
  let v := combine b0 b1 b2 b3 b4
  have ev : v.val = word5 ys.toArray (off+5*i.val) := by
    unfold v word5
    rw [combine_val,ev0,ev1,ev2,ev3,ev4]; rfl
  obtain ⟨j0,hj0,ej0⟩ := wrapping_mul_ok 4#usize i (by scalar_tac)
  change j0.val = 4*i.val at ej0
  obtain ⟨u0,hu0,eu0⟩ := shift_coeff v
  let o0 := out.set j0 (Std.U32.wrapping_shl u0 13#u32)
  have hm0 := array_index_mut_ok out j0 (by change j0.val < 256; omega)
  have hw0 := write_t out j0 (Std.U32.wrapping_shl u0 13#u32) (4*i.val+0) (by omega) (by omega)
  obtain ⟨j1,hj1,ej1⟩ := wrapping_add_ok j0 1#usize (by scalar_tac)
  change j1.val = j0.val + 1 at ej1
  obtain ⟨v1,hv1,es1⟩ := u64_shr_ok v 10#u32 (by decide)
  change v1.val = v.val / 1024 at es1
  obtain ⟨u1,hu1,eu1⟩ := shift_coeff v1
  let o1 := o0.set j1 (Std.U32.wrapping_shl u1 13#u32)
  have hm1 := array_index_mut_ok o0 j1 (by change j1.val < 256; omega)
  have hw1 := write_t o0 j1 (Std.U32.wrapping_shl u1 13#u32) (4*i.val+1) (by omega) (by omega)
  obtain ⟨j2,hj2,ej2⟩ := wrapping_add_ok j0 2#usize (by scalar_tac)
  change j2.val = j0.val + 2 at ej2
  obtain ⟨v2,hv2,es2⟩ := u64_shr_ok v 20#u32 (by decide)
  change v2.val = v.val / 1048576 at es2
  obtain ⟨u2,hu2,eu2⟩ := shift_coeff v2
  let o2 := o1.set j2 (Std.U32.wrapping_shl u2 13#u32)
  have hm2 := array_index_mut_ok o1 j2 (by change j2.val < 256; omega)
  have hw2 := write_t o1 j2 (Std.U32.wrapping_shl u2 13#u32) (4*i.val+2) (by omega) (by omega)
  obtain ⟨j3,hj3,ej3⟩ := wrapping_add_ok j0 3#usize (by scalar_tac)
  change j3.val = j0.val + 3 at ej3
  obtain ⟨v3,hv3,es3⟩ := u64_shr_ok v 30#u32 (by decide)
  change v3.val = v.val / 1073741824 at es3
  obtain ⟨u3,hu3,eu3⟩ := shift_coeff v3
  let o3 := o2.set j3 (Std.U32.wrapping_shl u3 13#u32)
  have hm3 := array_index_mut_ok o2 j3 (by change j3.val < 256; omega)
  have hw3 := write_t o2 j3 (Std.U32.wrapping_shl u3 13#u32) (4*i.val+3) (by omega) (by omega)
  refine ⟨i',o3,?_,ei,?_⟩
  · unfold decode_t1_poly_inline_loop.body
    simp [hn, lift, hb, ht, hs, hb0, hb1, hb2, hb3, hb4, hj0, hj1, hj2, hj3]
    apply bind_step hu0
    rw [show IScalar.hcast .U32 10#i32 = 10#u32 by rfl,
        show IScalar.hcast .U32 20#i32 = 20#u32 by rfl,
        show IScalar.hcast .U32 30#i32 = 30#u32 by rfl]
    erw [hv1, hu1, bind_ok, hv2, hu2, bind_ok, hv3, hu3, bind_ok]
    simp [ElemBaseField.new, hm0, o0, o1, o2, o3, hm1, hm2, hm3]
  · unfold tInv at hp ⊢
    rw [ei, show 4*(i.val+1) = 4*i.val+3+1 by omega]
    unfold o3
    rw [hw3, hw2, hw1, hw0, Nat.add_zero]
    simp only [List.map_append, List.map_singleton,
      eu0, eu1, eu2, eu3, es1, es2, es3, ev, tPrefix, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, _root_.Array.map_push]
    unfold tPrefix at hp
    rw [← hp]; simp

private theorem t_loop (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (rem : Nat) (i : Usize) (hi : i.val + rem = 64) (out : Polynomial)
    (hp : tInv ys off i.val out) :
    ∃ r, decode_t1_poly_inline_loop ⟨i,64#usize⟩ enc out = ok r ∧ tInv ys off 64 r := by
  induction rem generalizing i out with
  | zero =>
    have hv : i.val = 64 := by omega
    refine ⟨out, ?_, hv ▸ hp⟩
    unfold decode_t1_poly_inline_loop
    rw [loop]; simp [decode_t1_poly_inline_loop.body, range_next_ge i 64#usize
      (by change ¬ i.val < 64; omega)]
  | succ rem ih =>
    obtain ⟨i',o,hs,ei,hp'⟩ := t_step enc ys off he hl i (by omega) out hp
    obtain ⟨r,hr,er⟩ := ih i' (by omega) o hp'
    refine ⟨r, ?_, er⟩
    unfold decode_t1_poly_inline_loop at hr ⊢
    rw [loop]; dsimp only; rw [hs, bind_ok]; exact hr

/-- Each 320-byte public-key row is unpacked and scaled by 2^d in the
scalar verifier, overwriting every coefficient of its scratch array. -/
theorem t1_refines (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (out : Polynomial) :
    ∃ r, decode_t1_poly enc out = ok r ∧ canonicalPoly r ∧
      (r.val.map (·.val)).toArray = (simpleBitUnpack10 ys.toArray off).map
        (fun coeff => coeff * Spec.Rounding.twoPowD % Spec.Ntt.q) := by
  have hs : enc.len = 320#usize := by
    apply UScalar.eq_of_val_eq
    have h := congrArg List.length he
    simp only [bytes, List.length_map, List.length_take, List.length_drop] at h
    change enc.val.length = 320
    omega
  obtain ⟨r, hr, er⟩ := t_loop enc ys off he hl 64 0#usize rfl out (by simp [tInv, tPrefix])
  unfold tInv at er
  rw [List.take_of_length_le (by rw [r.property]; decide)] at er
  refine ⟨r, ?_, ?_, er⟩
  · simp [decode_t1_poly, ml_dsa.ntt.kernel.has_avx512, ml_dsa.ntt.kernel.has_avx2,
      decode_t1_poly_inline, hs, massert, Mono.range_into_iter, hr]
  · intro x hx
    have hm : x.val ∈ (r.val.map (·.val)).toArray := by
      simp only [List.mem_toArray]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [er] at hm
    obtain ⟨y,_,hy⟩ := _root_.Array.mem_map.mp hm
    rw [← hy]
    exact Nat.mod_lt _ (by decide : 0 < Spec.Ntt.q)

/-- Relate the scalar row decoder to the row selected by Algorithm 23. -/
theorem pk65_refines (key : Array U8 1952#usize) :
    ∃ pk, decodePk mlDsa65 (wire key) = some pk ∧ pk.rho = (wire key).take 32 ∧
      ∀ (i : Nat), i < 6 → ∀ (enc : Slice U8), bytes enc = ((wire key).drop (32+320*i)).take 320 →
        ∀ out, ∃ r, decode_t1_poly enc out = ok r ∧ canonicalPoly r ∧
          (r.val.map (·.val)).toArray = pk.t1[i]!.map
            (fun coeff => coeff * Spec.Rounding.twoPowD % Spec.Ntt.q) := by
  have hl : (wire key).length = 1952 := by simp [wire]
  rw [decodePk, ite_eq_right (not_not.mpr (show (wire key).length = mlDsa65.pkBytes from hl))]
  refine ⟨_,rfl,rfl,?_⟩
  intro i hi enc he out
  dsimp only
  rw [getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hi), _root_.Array.getElem_ofFn]
  exact t1_refines enc (wire key) _ he (by omega) out

private theorem shift_zero (x : Std.U32) : x.wrapping_shl 0#u32 = x := by
  apply UScalar.eq_of_val_eq
  change (x.bv <<< (0 : Nat)).toNat = x.val
  rw [BitVec.shiftLeft_zero];rfl

private def cacheInv (ys : Bytes) (off i : Nat) (out : Polynomial) : Prop :=
  ((out.val.take (4*i)).map (fun v => (Std.U32.wrapping_shl v 13#u32).val)).toArray = (tPrefix ys off i).map scaled

private theorem cache_step (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (i : Usize) (hi : i.val < 64) (out : Polynomial) (hp : cacheInv ys off i.val out) :
    ∃ i' out', decode_t1_poly_inline_1_loop.body enc ⟨i,64#usize⟩ out =
      ok (cont (⟨i',64#usize⟩,out')) ∧ i'.val = i.val + 1 ∧ cacheInv ys off i'.val out' := by
  have hlen : enc.val.length = 320 := by
    have h := congrArg List.length he
    simp only [bytes, List.length_map, List.length_take, List.length_drop] at h; omega
  obtain ⟨i',hn,ei⟩ := range_next_lt i 64#usize hi
  obtain ⟨base,hb,eb⟩ := wrapping_mul_ok 5#usize i (by scalar_tac)
  change base.val = 5*i.val at eb
  obtain ⟨stop,ht,et⟩ := wrapping_add_ok base 5#usize (by scalar_tac)
  change stop.val = base.val+5 at et
  obtain ⟨s,hs,es⟩ := slice_index_range_ok enc base stop (by omega) (by omega)
  have hv : s.val.map byte = (ys.drop (off+5*i.val)).take 5 := by
    unfold bytes at he
    rw [es, List.map_take, List.map_drop, he, List.drop_take, List.drop_drop, List.take_take,
      show stop.val-base.val = 5 by omega, eb, Nat.min_eq_left (by omega)]
  have hidx : off+5*i.val+5 ≤ ys.length := by omega
  obtain ⟨b0,hb0,ev0⟩ := group_get s ys _ _ hv hidx 0#usize (by decide)
  change b0.val = ys.toArray[off+5*i.val+0]!.toNat at ev0
  obtain ⟨b1,hb1,ev1⟩ := group_get s ys _ _ hv hidx 1#usize (by decide)
  change b1.val = ys.toArray[off+5*i.val+1]!.toNat at ev1
  obtain ⟨b2,hb2,ev2⟩ := group_get s ys _ _ hv hidx 2#usize (by decide)
  change b2.val = ys.toArray[off+5*i.val+2]!.toNat at ev2
  obtain ⟨b3,hb3,ev3⟩ := group_get s ys _ _ hv hidx 3#usize (by decide)
  change b3.val = ys.toArray[off+5*i.val+3]!.toNat at ev3
  obtain ⟨b4,hb4,ev4⟩ := group_get s ys _ _ hv hidx 4#usize (by decide)
  change b4.val = ys.toArray[off+5*i.val+4]!.toNat at ev4
  let v := combine b0 b1 b2 b3 b4
  have ev : v.val = word5 ys.toArray (off+5*i.val) := by
    unfold v word5
    rw [combine_val,ev0,ev1,ev2,ev3,ev4]; rfl
  obtain ⟨j0,hj0,ej0⟩ := wrapping_mul_ok 4#usize i (by scalar_tac)
  change j0.val = 4*i.val at ej0
  obtain ⟨u0,hu0,eu0⟩ := shift_coeff v
  let o0 := out.set j0 u0
  have hm0 := array_index_mut_ok out j0 (by change j0.val < 256; omega)
  have hw0 := write_t out j0 u0 (4*i.val+0) (by omega) (by omega)
  obtain ⟨j1,hj1,ej1⟩ := wrapping_add_ok j0 1#usize (by scalar_tac)
  change j1.val = j0.val + 1 at ej1
  obtain ⟨v1,hv1,es1⟩ := u64_shr_ok v 10#u32 (by decide)
  change v1.val = v.val / 1024 at es1
  obtain ⟨u1,hu1,eu1⟩ := shift_coeff v1
  let o1 := o0.set j1 u1
  have hm1 := array_index_mut_ok o0 j1 (by change j1.val < 256; omega)
  have hw1 := write_t o0 j1 u1 (4*i.val+1) (by omega) (by omega)
  obtain ⟨j2,hj2,ej2⟩ := wrapping_add_ok j0 2#usize (by scalar_tac)
  change j2.val = j0.val + 2 at ej2
  obtain ⟨v2,hv2,es2⟩ := u64_shr_ok v 20#u32 (by decide)
  change v2.val = v.val / 1048576 at es2
  obtain ⟨u2,hu2,eu2⟩ := shift_coeff v2
  let o2 := o1.set j2 u2
  have hm2 := array_index_mut_ok o1 j2 (by change j2.val < 256; omega)
  have hw2 := write_t o1 j2 u2 (4*i.val+2) (by omega) (by omega)
  obtain ⟨j3,hj3,ej3⟩ := wrapping_add_ok j0 3#usize (by scalar_tac)
  change j3.val = j0.val + 3 at ej3
  obtain ⟨v3,hv3,es3⟩ := u64_shr_ok v 30#u32 (by decide)
  change v3.val = v.val / 1073741824 at es3
  obtain ⟨u3,hu3,eu3⟩ := shift_coeff v3
  let o3 := o2.set j3 u3
  have hm3 := array_index_mut_ok o2 j3 (by change j3.val < 256; omega)
  have hw3 := write_t o2 j3 u3 (4*i.val+3) (by omega) (by omega)
  refine ⟨i',o3,?_,ei,?_⟩
  · unfold decode_t1_poly_inline_1_loop.body
    simp [hn, lift, hb, ht, hs, hb0, hb1, hb2, hb3, hb4, hj0, hj1, hj2, hj3]
    apply bind_step hu0
    rw [show IScalar.hcast .U32 10#i32 = 10#u32 by rfl,
        show IScalar.hcast .U32 20#i32 = 20#u32 by rfl,
        show IScalar.hcast .U32 30#i32 = 30#u32 by rfl]
    erw [hv1, hu1, bind_ok, hv2, hu2, bind_ok, hv3, hu3, bind_ok]
    simp [ElemBaseField.new, shift_zero, hm0, o0, o1, o2, o3, hm1, hm2, hm3]
  · unfold cacheInv at hp ⊢
    rw [ei, show 4*(i.val+1) = 4*i.val+3+1 by omega]
    unfold o3
    rw [hw3, hw2, hw1, hw0, Nat.add_zero]
    simp only [List.map_append, List.map_singleton,
      eu0, eu1, eu2, eu3, es1, es2, es3, ev, tPrefix, List.range_succ,
      List.foldl_append, List.foldl_cons, List.foldl_nil, _root_.Array.map_push]
    unfold tPrefix at hp
    rw [← hp]; simp

private theorem cache_loop (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (rem : Nat) (i : Usize) (hi : i.val + rem = 64) (out : Polynomial)
    (hp : cacheInv ys off i.val out) :
    ∃ r, decode_t1_poly_inline_1_loop ⟨i,64#usize⟩ enc out = ok r ∧ cacheInv ys off 64 r := by
  induction rem generalizing i out with
  | zero =>
    have hv : i.val = 64 := by omega
    refine ⟨out, ?_, hv ▸ hp⟩
    unfold decode_t1_poly_inline_1_loop
    rw [loop]; simp [decode_t1_poly_inline_1_loop.body, range_next_ge i 64#usize
      (by change ¬ i.val < 64; omega)]
  | succ rem ih =>
    obtain ⟨i',o,hs,ei,hp'⟩ := cache_step enc ys off he hl i (by omega) out hp
    obtain ⟨r,hr,er⟩ := ih i' (by omega) o hp'
    refine ⟨r, ?_, er⟩
    unfold decode_t1_poly_inline_1_loop at hr ⊢
    rw [loop]; dsimp only; rw [hs, bind_ok]; exact hr

/-- The cached-key decoder writes unshifted coefficients. Its result
after the separate left shift agrees with the same FIPS row. -/
theorem unshifted_refines (enc : Slice U8) (ys : Bytes) (off : Nat)
    (he : bytes enc = (ys.drop off).take 320) (hl : off+320 ≤ ys.length)
    (out : Polynomial) :
    ∃ r, decode_t1_poly_1 enc out = ok r ∧
      (r.val.map (fun v => (Std.U32.wrapping_shl v 13#u32).val)).toArray = (simpleBitUnpack10 ys.toArray off).map
        (fun coeff => coeff * Spec.Rounding.twoPowD % Spec.Ntt.q) := by
  have hs : enc.len = 320#usize := by
    apply UScalar.eq_of_val_eq
    have h := congrArg List.length he
    simp only [bytes, List.length_map, List.length_take, List.length_drop] at h
    change enc.val.length = 320
    omega
  obtain ⟨r, hr, er⟩ := cache_loop enc ys off he hl 64 0#usize rfl out (by simp [cacheInv, tPrefix])
  unfold cacheInv at er
  rw [List.take_of_length_le (by rw [r.property]; decide)] at er
  refine ⟨r, ?_, er⟩
  · simp [decode_t1_poly_1, ml_dsa.ntt.kernel.has_avx512, ml_dsa.ntt.kernel.has_avx2,
      decode_t1_poly_inline_1, hs, massert, Mono.range_into_iter, hr]

end MlRelease.DecodeStrict
