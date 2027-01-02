import Release.Partial

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 SlhSignRelease.Sponge

namespace SlhSignRelease.Split
set_option maxHeartbeats 2000000

def bytes {n : Usize} (a : Array U8 n) : Bytes := a.val.map Wire.byte

theorem bv_and_toNat {w : Nat} (x y : BitVec w) :
    (BitVec.and x y).toNat = x.toNat &&& y.toNat :=
  BitVec.toNat_and (x := x) (y := y)

theorem nat_or_shl_eq_add (x y k : Nat) (hx : x < 2 ^ k) :
    (x ||| (y <<< k)) = x + y * 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hdiv : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have h1 := ih (x / 2) hdiv
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hsucc : Nat.testBit (x + y * 2 ^ (k + 1)) (i + 1) = Nat.testBit (x / 2 + y * 2 ^ k) i := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by omega)]
      rw [hsucc, ← h1, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ]
      simp [Nat.succ_sub_succ]

theorem fromLEBytes_toNat_eq (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + acc * 256) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b bs ih =>
    simp only [BitVec.fromLEBytes, List.foldr_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, List.length_cons]
    have hlt_b : b.toNat < 2 ^ (8 * (bs.length + 1)) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_bs : (BitVec.fromLEBytes bs).toNat * 256 < 2 ^ (8 * (bs.length + 1)) := by
      have h1 := (BitVec.fromLEBytes bs).isLt
      rw [Nat.mul_add, Nat.pow_add]; norm_num; omega
    have hmod_bs : (BitVec.fromLEBytes bs).toNat < 2 ^ (8 * (bs.length + 1)) := by omega
    rw [Nat.mod_eq_of_lt hlt_b, Nat.mod_eq_of_lt hmod_bs, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simpa using hlt_bs), ← Nat.shiftLeft_eq,
      nat_or_shl_eq_add b.toNat _ 8 b.isLt, ih]
    rfl

theorem fromBEBytes_toNat_eq (l : List Std.U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = toInt (l.map Wire.byte) := by
  unfold BitVec.fromBEBytes toInt
  rw [BitVec.toNat_cast, fromLEBytes_toNat_eq, List.foldr_reverse]
  have hfold : ∀ (xs : List Std.U8) (acc : Nat),
      xs.foldl (fun a b => b.bv.toNat + a * 256) acc =
      (xs.map Wire.byte).foldl (fun a b => 256 * a + b.toNat) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons]
      have hx : (Wire.byte x).toNat = x.bv.toNat := by unfold Wire.byte; rfl
      rw [hx, Nat.add_comm (x.bv.toNat) (acc * 256), Nat.mul_comm 256 acc]
      exact ih _
  simpa [List.foldl_map] using hfold l 0

theorem u64_from_be_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = toInt (a.val.map Wire.byte) := by
  unfold core.num.U64.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val

theorem u32_from_be_bytes_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = toInt (a.val.map Wire.byte) := by
  unfold core.num.U32.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val


theorem split_digest_refines_fips (digest : Array Std.U8 30#usize) :
    ∃ md idx_tree idx_leaf,
      slh_dsa.util.split_digest digest = ok (md, idx_tree, idx_leaf) ∧
      bytes md = (bytes digest).take shake_128s.mdBytes ∧
      idx_tree.val = digestTree shake_128s (bytes digest) ∧
      idx_leaf.val = digestLeaf shake_128s (bytes digest) := by
  have h21 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 21#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63u : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 63#usize := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63_32 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 63#u32 := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  have h9u : typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE = 9#usize := by
    unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h9_32 : typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32 = 9#u32 := by
    unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  -- Step 1: md = digest[0..21]
  obtain ⟨s_md, hs_md, hs_md_val⟩ := success
    (r := Aeneas.Std.Mono.array_index_range_to digest { «end» := 21#usize })
    (p := fun s => s.val = digest.val.take 21)
    (by
      unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  have hmd_len : s_md.val.length = (21#usize).val := by rw [hs_md_val, List.length_take, digest.property]; decide
  set md : Array Std.U8 21#usize := Array.from s_md.val hmd_len
  have hfrom_md : hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice s_md = ok md := by
    unfold hybrid_array.Array_2U8UInt_9UInt_10UInt_11UInt_3UInt_4UTermB1B0B1B0B1.from_slice
    rw [dite_eq_left hmd_len]
  -- Arithmetic constants
  have hsub54 : Usize.wrapping_sub 63#usize 9#usize = 54#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hdc7 : core.num.Usize.div_ceil 54#usize 8#usize = ok 7#usize := by
    obtain ⟨u, hu, huv⟩ := success (r := core.num.Usize.div_ceil 54#usize 8#usize) (p := fun u => u.val = 7) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc2 : core.num.Usize.div_ceil 9#usize 8#usize = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := success (r := core.num.Usize.div_ceil 9#usize 8#usize) (p := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub1 : Usize.wrapping_sub 8#usize 7#usize = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hadd28 : Usize.wrapping_add 21#usize 7#usize = 28#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hsub2 : Usize.wrapping_sub 4#usize 2#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hadd30 : Usize.wrapping_add 28#usize 2#usize = 30#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hsub54_32 : U32.wrapping_sub 63#u32 9#u32 = 54#u32 := by decide
  -- Step 2: idx_tree_bytes[1..8] := digest[21..28]
  set tree0 : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8
  obtain ⟨⟨s1, back1⟩, hs1, hs1_len, hback1⟩ := success
    (r := Aeneas.Std.Mono.array_index_mut_range_from tree0 { start := 1#usize })
    (p := fun q => q.1.val.length = 7 ∧ ∀ x : Slice Std.U8, x.val.length = 7 → (q.2 x).val = 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen8 : (wb x).val.length = (8#usize).val := by
        rw [hw]; simp [List.length_setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen8]
      simp [Array.from_val, hw, List.setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s2, hs2, hs2_val⟩ := success
    (r := Aeneas.Std.Mono.array_index_range digest { start := 21#usize, «end» := 28#usize })
    (p := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s3, hs3, hs3_val⟩ := success
    (r := Aeneas.Std.Mono.slice_copy_from_slice s1 s2)
    (p := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs2_len : s2.length = 7 := by simp [Slice.length, hs2_val, digest.property]
      have hs1_l : s1.length = 7 := by simp [Slice.length, hs1_len]
      step as ⟨u, hu⟩; simp [hu, hs2_val])
  -- Step 3: idx_leaf_bytes[2..4] := digest[28..30]
  set leaf0 : Array Std.U8 4#usize := Array.repeat 4#usize 0#u8
  obtain ⟨⟨s4, back2⟩, hs4, hs4_len, hback2⟩ := success
    (r := Aeneas.Std.Mono.array_index_mut_range_from leaf0 { start := 2#usize })
    (p := fun q => q.1.val.length = 2 ∧ ∀ x : Slice Std.U8, x.val.length = 2 → (q.2 x).val = 0#u8 :: 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen4 : (wb x).val.length = (4#usize).val := by
        rw [hw]; simp [List.length_setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen4]
      simp [Array.from_val, hw, List.setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s5, hs5, hs5_val⟩ := success
    (r := Aeneas.Std.Mono.array_index_range digest { start := 28#usize, «end» := 30#usize })
    (p := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s6, hs6, hs6_val⟩ := success
    (r := Aeneas.Std.Mono.slice_copy_from_slice s4 s5)
    (p := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs5_len : s5.length = 2 := by simp [Slice.length, hs5_val, digest.property]
      have hs4_l : s4.length = 2 := by simp [Slice.length, hs4_len]
      step as ⟨u, hu⟩; simp [hu, hs5_val])
  -- Masks
  have hshl54 : core.num.U64.checked_shl 1#u64 54#u32 = some (18014398509481984#u64) := by decide
  have hmask : core.num.U64.wrapping_sub (core.option.Option.unwrap_or (some 18014398509481984#u64) 0#u64) 1#u64 =
      18014398509481983#u64 := by decide
  have hcast : UScalar.cast .U32 9#usize = 9#u32 := by
    apply UScalar.eq_of_val_eq
    change ((9#usize).bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat]; simp
  have hshl9 : U32.wrapping_shl 1#u32 9#u32 = 512#u32 := by decide
  have hmask9 : U32.wrapping_sub 512#u32 1#u32 = 511#u32 := by decide
  set idx_tree_bytes1 := back1 s3
  set idx_leaf_bytes1 := back2 s6
  set idx_tree : U64 := core.num.U64.from_be_bytes idx_tree_bytes1 &&& 18014398509481983#u64
  set idx_leaf : U32 := core.num.U32.from_be_bytes idx_leaf_bytes1 &&& 511#u32
  refine ⟨md, idx_tree, idx_leaf, ?_, ?_, ?_, ?_⟩
  · unfold slh_dsa.util.split_digest
    rw [h21, h63u, h63_32, h9u, h9_32]
    simp only [lift, bind_ok, hs_md, hfrom_md, hsub54, hdc7, hdc2, hsub1, hadd28, hsub2,
      hadd30, hsub54_32, hshl54, hmask, hcast, hshl9, hmask9]
    rw [hs1, bind_pair, hs2, bind_ok, hs3, bind_ok, hs4, bind_pair, hs5, bind_ok, hs6, bind_ok]
  · change bytes md = (bytes digest).take 21
    simp [md, bytes, Array.from_val, hs_md_val, List.map_take]
  · have hs3_len : s3.val.length = 7 := by rw [hs3_val, List.length_take, List.length_drop, digest.property]; decide
    have htb : idx_tree_bytes1.val = 0#u8 :: (digest.val.drop 21).take 7 := by
      rw [hback1 s3 hs3_len, hs3_val]
    have hbe := u64_from_be_bytes_val idx_tree_bytes1
    rw [htb, List.map_cons] at hbe
    have htoInt0 : toInt (Wire.byte 0#u8 :: List.map Wire.byte ((digest.val.drop 21).take 7)) =
        toInt (List.map Wire.byte ((digest.val.drop 21).take 7)) := by
      unfold toInt; simp [Wire.byte]
    rw [htoInt0] at hbe
    have hand : idx_tree.val = (core.num.U64.from_be_bytes idx_tree_bytes1).val % 2 ^ 54 := by
      change (BitVec.and (core.num.U64.from_be_bytes idx_tree_bytes1).bv (18014398509481983#u64).bv).toNat = _
      rw [bv_and_toNat, show (18014398509481983#u64).bv.toNat = 2 ^ 54 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 54
    rw [hand, hbe]
    change _ = toInt (((bytes digest).drop 21).take 7) % 2 ^ 54
    simp only [bytes, List.map_take, List.map_drop]
  · have hs6_len : s6.val.length = 2 := by rw [hs6_val, List.length_take, List.length_drop, digest.property]; decide
    have hlb : idx_leaf_bytes1.val = 0#u8 :: 0#u8 :: (digest.val.drop 28).take 2 := by
      rw [hback2 s6 hs6_len, hs6_val]
    have hbe := u32_from_be_bytes_val idx_leaf_bytes1
    rw [hlb, List.map_cons, List.map_cons] at hbe
    have htoInt0 : toInt (Wire.byte 0#u8 :: Wire.byte 0#u8 :: List.map Wire.byte ((digest.val.drop 28).take 2)) =
        toInt (List.map Wire.byte ((digest.val.drop 28).take 2)) := by
      unfold toInt; simp [Wire.byte]
    rw [htoInt0] at hbe
    have hand : idx_leaf.val = (core.num.U32.from_be_bytes idx_leaf_bytes1).val % 2 ^ 9 := by
      change (BitVec.and (core.num.U32.from_be_bytes idx_leaf_bytes1).bv (511#u32).bv).toNat = _
      rw [bv_and_toNat, show (511#u32).bv.toNat = 2 ^ 9 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 9
    rw [hand, hbe]
    change _ = toInt (((bytes digest).drop 28).take 2) % 2 ^ 9
    simp only [bytes, List.map_take, List.map_drop]

end SlhSignRelease.Split
