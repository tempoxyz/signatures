import MlDsaGateA.ZBlock

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

variable {p : Spec.Fips204.Params} {bits stride : Usize} {mask : Std.U64} {b : Std.U32}

theorem group_get (s : Slice Std.U8) (ys : List UInt8) (off w : Nat)
    (he : s.val.map byte = (ys.drop off).take w) (hlen : off + w ≤ ys.length)
    (j : Usize) (hj : j.val < w) :
    ∃ x, Slice.index_usize s j = ok x ∧ x.val = ys.toArray[off + j.val]!.toNat := by
  have hi : j.val < s.val.length := by
    have h := congrArg List.length he
    simp only [List.length_map, List.length_take, List.length_drop] at h; omega
  refine ⟨_, slice_index_ok s j hi, ?_⟩
  have hx := congrArg (fun l => l[j.val]?) he
  have hy : off + j.val < ys.length := by omega
  simp only [List.getElem?_map, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hy, Option.map_some, Option.some.injEq] at hx
  rw [HintFacts.toArray_getElem!_toNat ys _ hy, ← hx]; rfl

theorem high_bytes (h : ZLayout p bits stride mask b) (s : Slice Std.U8)
    (ys : List UInt8) (off i : Nat)
    (hs : s.val.map byte = (ys.drop (off+i*stride.val)).take stride.val)
    (hl : off+i*stride.val+stride.val ≤ ys.length) :
    ∃ hi : Std.U64, (if bits = 18#usize then do
        let x ← Slice.index_usize s 8#usize
        ok (core.convert.num.FromU64U8.from x)
      else do
        let x ← Slice.index_usize s 8#usize
        let y ← Slice.index_usize s 9#usize
        let z ← core.convert.num.FromU64U8.from y <<< 8#i32
        ok (core.convert.num.FromU64U8.from x ||| z)) = ok hi ∧
      hi.val < 65536 ∧ hi.val = ys.toArray[off+i*stride.val+8]!.toNat +
        if bits.val = 18 then 0 else ys.toArray[off+i*stride.val+9]!.toNat * 256 := by
  obtain ⟨hw,_,_,h9,_,_⟩ := h.facts
  obtain ⟨x,hx,hxv⟩ := group_get s ys _ _ hs hl 8#usize (by change 8 < _; omega)
  change x.val = ys.toArray[off+i*stride.val+8]!.toNat at hxv
  have hxx : x.val < 256 := by scalar_tac
  by_cases hc : bits = 18#usize
  · refine ⟨core.convert.num.FromU64U8.from x, ?_, ?_, ?_⟩
    · simp [hc,hx]
    · rw [from_u64_u8_val]; omega
    · simp [hc, hxv]
  · have h18 : bits.val ≠ 18 := fun e => hc (UScalar.eq_of_val_eq e)
    obtain ⟨y,hy,hyv⟩ := group_get s ys _ _ hs hl 9#usize
      (by change 9 < _; rcases hw with h | h <;> omega)
    change y.val = ys.toArray[off+i*stride.val+9]!.toNat at hyv
    have hyy : y.val < 256 := by scalar_tac
    obtain ⟨z,hz,hzv⟩ := shifted_byte (core.convert.num.FromU64U8.from x) y 8#i32 8 rfl
      (by decide) (by rw [from_u64_u8_val]; exact hxx)
    rw [from_u64_u8_val] at hzv
    refine ⟨core.convert.num.FromU64U8.from x ||| z, ?_, ?_, ?_⟩
    · simp [h18, hx, hy, hz]
    · rw [hzv]; omega
    · rw [hzv, hxv, hyv, ite_eq_right h18]; rfl

def ZPrefixOk (p : Spec.Fips204.Params) (ys : List UInt8) (off i : Nat)
    (out neg : Polynomial) : Prop :=
  (∀ x ∈ corrected out neg (4*i), validZ p x) ∧
  ((corrected out neg (4*i)).map center).toArray = zPrefix p ys.toArray off i

set_option maxHeartbeats 3200000 in
theorem z_step (h : ZLayout p bits stride mask b) (enc : Slice Std.U8)
    (ys : List UInt8) (off : Nat)
    (he : enc.val.map byte = (ys.drop off).take p.zPolyBytes) (hl : off+p.zPolyBytes ≤ ys.length)
    (i : Usize) (hi : i.val < 64) (out neg : Polynomial) (hp : ZPrefixOk p ys off i.val out neg) :
    ∃ i' out' neg', unpack_z_coeffs_inline_loop0.body enc bits b mask stride
       { start := i, «end» := 64#usize } out neg =
       ok (cont ({ start := i', «end» := 64#usize },out',neg')) ∧
       i'.val = i.val + 1 ∧ ZPrefixOk p ys off i'.val out' neg' := by
  obtain ⟨hw,_,_,h9,h10,hsz⟩ := h.facts
  have hlen : enc.val.length = p.zPolyBytes := by
    have h' := congrArg List.length he
    simp only [List.length_map, List.length_take, List.length_drop] at h'; omega
  have hlim : i.val * stride.val + stride.val ≤ p.zPolyBytes := by
    rw [hsz, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  obtain ⟨i',hnext,hi'⟩ := range_next_lt i 64#usize hi
  obtain ⟨base,hbase,hbv⟩ := usize_mul_ok i stride (by
    have := enc.length_ineq; omega)
  obtain ⟨stop,hstop,hsv⟩ := usize_add_ok base stride (by have := enc.length_ineq; omega)
  obtain ⟨s,hs,hval⟩ := slice_index_range_ok enc base stop (by omega) (by omega)
  have hslice : s.val.map byte = (ys.drop (off+i.val*stride.val)).take stride.val := by
    rw [hval, List.map_take, List.map_drop, he, List.drop_take, List.drop_drop, List.take_take,
      show stop.val-base.val = stride.val by omega, hbv, Nat.min_eq_left (by omega)]
  have hidx : off+i.val*stride.val+stride.val ≤ ys.length := by omega
  obtain ⟨b0,hb0,hv0⟩ := group_get s ys _ _ hslice hidx 0#usize (by change 0 < _; omega)
  change b0.val = ys.toArray[off+i.val*stride.val+0]!.toNat at hv0
  obtain ⟨b1,hb1,hv1⟩ := group_get s ys _ _ hslice hidx 1#usize (by change 1 < _; omega)
  change b1.val = ys.toArray[off+i.val*stride.val+1]!.toNat at hv1
  obtain ⟨b2,hb2,hv2⟩ := group_get s ys _ _ hslice hidx 2#usize (by change 2 < _; omega)
  change b2.val = ys.toArray[off+i.val*stride.val+2]!.toNat at hv2
  obtain ⟨b3,hb3,hv3⟩ := group_get s ys _ _ hslice hidx 3#usize (by change 3 < _; omega)
  change b3.val = ys.toArray[off+i.val*stride.val+3]!.toNat at hv3
  obtain ⟨b4,hb4,hv4⟩ := group_get s ys _ _ hslice hidx 4#usize (by change 4 < _; omega)
  change b4.val = ys.toArray[off+i.val*stride.val+4]!.toNat at hv4
  obtain ⟨b5,hb5,hv5⟩ := group_get s ys _ _ hslice hidx 5#usize (by change 5 < _; omega)
  change b5.val = ys.toArray[off+i.val*stride.val+5]!.toNat at hv5
  obtain ⟨b6,hb6,hv6⟩ := group_get s ys _ _ hslice hidx 6#usize (by change 6 < _; omega)
  change b6.val = ys.toArray[off+i.val*stride.val+6]!.toNat at hv6
  obtain ⟨b7,hb7,hv7⟩ := group_get s ys _ _ hslice hidx 7#usize (by change 7 < _; omega)
  change b7.val = ys.toArray[off+i.val*stride.val+7]!.toNat at hv7
  let lo := core.num.U64.from_le_bytes (Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7])
  obtain ⟨high,hh,hhlim,hvalhi⟩ := high_bytes h s ys off i.val hslice hidx
  have hword : blockWord p ys.toArray off i.val = lo.val + 2^64 * high.val := by
    unfold lo blockWord
    rw [u64_from_le_bytes_val, Array.make_val, hvalhi, ← h.width]
    simp only [leBytesNat, hv0,hv1,hv2,hv3,hv4,hv5,hv6,hv7]
    rcases hw with ⟨hw1,hw2,_⟩ | ⟨hw1,hw2,_⟩
    · simp only [hw1,hw2,↓reduceIte,word9,Nat.mul_comm 9 i.val,Nat.add_zero]
      omega
    · have hA : 5*(2*i.val) = i.val*10 := by omega
      have hB : off + 5*(2*i.val+1) = off + i.val*10 + 5 := by omega
      simp only [hw1,hw2,show ¬(20:Nat) = 18 by decide,↓reduceIte,word5,hA,hB,Nat.add_zero]
      rw [show off+i.val*10+5+1 = off+i.val*10+6 by omega, show off+i.val*10+5+2 = off+i.val*10+7 by omega, show off+i.val*10+5+3 = off+i.val*10+8 by omega, show off+i.val*10+5+4 = off+i.val*10+9 by omega]
      omega
  obtain ⟨t,a,u,x,y,v1,v2,ht,hx,ha,hy,hv1',hu,hv2',h1,h2,h3⟩ := split_high h lo high hhlim
  let v3 := x ||| y
  have hpush := zPrefix_step h ys.toArray off i.val lo v1 v2 v3 high hword h1 h2 h3
  obtain ⟨j0,hj0,hjv0⟩ := usize_mul_ok 4#usize i (by scalar_tac)
  change j0.val = 4 * i.val at hjv0
  obtain ⟨c0,n0,hc0,hvalid0,hcenter0⟩ := coeff_ok h lo
  have hm0 := array_index_mut_ok out j0 (by change j0.val < 256; omega)
  have hn0 := array_index_mut_ok neg j0 (by change j0.val < 256; omega)
  let out0 := out.set j0 c0
  let neg0 := neg.set j0 n0
  have hp0 : corrected out0 neg0 (4*i.val+0+1) =
      corrected out neg (4*i.val+0) ++ [adjust c0 n0] :=
    corrected_set _ _ _ _ _ _ (by omega) (by omega)
  obtain ⟨j1,hj1,hjv1⟩ := usize_add_ok j0 1#usize (by scalar_tac)
  change j1.val = j0.val + 1 at hjv1
  obtain ⟨c1,n1,hc1,hvalid1,hcenter1⟩ := coeff_ok h v1
  have hm1 := array_index_mut_ok out0 j1 (by change j1.val < 256; omega)
  have hn1 := array_index_mut_ok neg0 j1 (by change j1.val < 256; omega)
  let out1 := out0.set j1 c1
  let neg1 := neg0.set j1 n1
  have hp1 : corrected out1 neg1 (4*i.val+1+1) =
      corrected out0 neg0 (4*i.val+1) ++ [adjust c1 n1] :=
    corrected_set _ _ _ _ _ _ (by omega) (by omega)
  obtain ⟨j2,hj2,hjv2⟩ := usize_add_ok j0 2#usize (by scalar_tac)
  change j2.val = j0.val + 2 at hjv2
  obtain ⟨c2,n2,hc2,hvalid2,hcenter2⟩ := coeff_ok h v2
  have hm2 := array_index_mut_ok out1 j2 (by change j2.val < 256; omega)
  have hn2 := array_index_mut_ok neg1 j2 (by change j2.val < 256; omega)
  let out2 := out1.set j2 c2
  let neg2 := neg1.set j2 n2
  have hp2 : corrected out2 neg2 (4*i.val+2+1) =
      corrected out1 neg1 (4*i.val+2) ++ [adjust c2 n2] :=
    corrected_set _ _ _ _ _ _ (by omega) (by omega)
  obtain ⟨j3,hj3,hjv3⟩ := usize_add_ok j0 3#usize (by scalar_tac)
  change j3.val = j0.val + 3 at hjv3
  obtain ⟨c3,n3,hc3,hvalid3,hcenter3⟩ := coeff_ok h v3
  have hm3 := array_index_mut_ok out2 j3 (by change j3.val < 256; omega)
  have hn3 := array_index_mut_ok neg2 j3 (by change j3.val < 256; omega)
  let out3 := out2.set j3 c3
  let neg3 := neg2.set j3 n3
  have hp3 : corrected out3 neg3 (4*i.val+3+1) =
      corrected out2 neg2 (4*i.val+3) ++ [adjust c3 n3] :=
    corrected_set _ _ _ _ _ _ (by omega) (by omega)
  refine ⟨i',out3,neg3,?_,hi',?_⟩
  · unfold unpack_z_coeffs_inline_loop0.body
    simp [hnext, lift] at hh ⊢
    apply bind_step hbase
    apply bind_step hstop
    apply bind_step hs
    apply bind_step hb0
    apply bind_step hb1
    apply bind_step hb2
    apply bind_step hb3
    apply bind_step hb4
    apply bind_step hb5
    apply bind_step hb6
    apply bind_step hb7
    apply bind_step hh
    apply bind_step ht
    apply bind_step hx
    apply bind_step ha
    apply bind_step hy
    apply bind_step hj0
    apply bind_step hc0
    apply bind_step hm0
    apply bind_step hn0
    apply bind_step hv1'
    apply bind_step hc1
    apply bind_step hj1
    apply bind_step hm1
    apply bind_step hn1
    apply bind_step hu
    apply bind_step hv2'
    apply bind_step hc2
    apply bind_step hj2
    apply bind_step hm2
    apply bind_step hn2
    apply bind_step hc3
    apply bind_step hj3
    apply bind_step hm3
    apply bind_step hn3
    rfl
  · unfold ZPrefixOk
    rw [hi', show 4*(i.val+1) = 4*i.val+3+1 by omega, hp3, hp2, hp1, hp0, Nat.add_zero]
    constructor
    · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
      exact ⟨⟨⟨⟨hp.1,hvalid0⟩,hvalid1⟩,hvalid2⟩,hvalid3⟩
    · rw [hpush]
      simp only [List.map_append, List.map_singleton, hcenter0, hcenter1, hcenter2, hcenter3]
      rw [← hp.2]; simp

end MlDsaGateA.DecodeStrict
