import Release.Chain
import Release.Seek

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Wots
open Direct Sponge Batch Lanes
set_option maxHeartbeats 60000
set_option maxRecDepth 6000

abbrev Address := slh_dsa.address.WotsHash
abbrev Scratch8 := Array U64 8#usize
def blank := Array.repeat 8#usize 0#u64

def view (a : Address) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.chain_adrs.val.val, a.hash_adrs.val.val⟩

theorem address_bytes (a : Address) :
    ∃ ab, slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (view a).bytes := by
  unfold slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes_5.default ReleaseAdapters.address
  refine ⟨_,rfl,?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, SlhSignRelease.Address.be32_bytes,
    SlhSignRelease.Address.be64_bytes, view, Adrs.bytes, SlhSignRelease.Address.tree_bytes
      a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, List.append_assoc]

theorem clone_address (a : Address) : slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone a = ok a := by
  simp only [slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,zerocopy.byteorder.U64.Insts.CoreCloneClone.clone,bind_ok]

theorem chain_address (a : Address) (i : Usize) (hi : i.val < 35) :
    ∃ b : Address,
      slh_dsa.wots.WotsParams.wots_sign.closure_3.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
        () (a,i) = ok b ∧ view b = {view a with word2 := i.val} := by
  refine ⟨{a with chain_adrs := ⟨UScalar.cast .U32 i⟩},?_,?_⟩
  · unfold slh_dsa.wots.WotsParams.wots_sign.closure_3.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
    change Std.bind (slh_dsa.wots.chain i) _ = _
    rw [slh_dsa.wots.chain,Mono.try_u32,core.num.tryFromUScalar,
      ite_eq_left (by scalar_tac),bind_ok,Mono.result_expect,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  · have e : (UScalar.cast .U32 i).val = i.val := by
      change (i.bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
    simp only [view,e]

theorem slots :
    ∃ (da : Slice U64) (fa : Slice U64 → Scratch8),
      Mono.array_index_mut_range_to blank ⟨4#usize⟩ = ok (da,fa) ∧ da.val.length = 4 ∧
      ∀ wa : Slice U64, wa.val.length = 4 →
        ∃ (dm : Slice U64) (fm : Slice U64 → Scratch8),
          Mono.array_index_mut_range (fa wa) ⟨4#usize,6#usize⟩ = ok (dm,fm) ∧ dm.val.length = 2 ∧
          ∀ wm : Slice U64, wm.val.length = 2 → (fm wm).val.take 6 = wa.val ++ wm.val := by
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range_to blank.to_slice ⟨4#usize⟩) _ =
    ok (dst,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range_to,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp),bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice],?_⟩
  intro wa ha
  let u := Array.from_slice blank (Slice.from (blank.to_slice.val.setSlice! 0 wa.val) (by simp; scalar_tac))
  have eu : u.val = wa.val ++ blank.val.drop 4 := by
    simp [u,Array.from_slice,Slice.from_val,List.setSlice!,ha,List.take_of_length_le ha.le]
  change ∃ dm fm, Std.bind (Mono.slice_index_mut_range u.to_slice ⟨4#usize,6#usize⟩) _ =
    ok (dm,fm) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    ite_eq_left (by simp),bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice],?_⟩
  intro wm hm
  simp [Array.from_slice,Slice.from_val,List.setSlice!,eu,ha,hm,List.take_of_length_le hm.le,
    List.take_left' ha]
  rw [← List.append_assoc,← show (wa.val ++ wm.val).length = 6 by simp [ha,hm],List.take_left]

theorem loaded_input (t : State) (a : Adrs) (x : Node) (wa wm : Slice U64)
    (ha : a.bytes.foldl (absorbByte 136) (t,16) = bytePos (rateWords (t,2) wa 4))
    (hm : (Split.bytes x).foldl (absorbByte 136) ((rateWords (t,2) wa 4).1,48) =
      bytePos (rateWords ((rateWords (t,2) wa 4).1,6) wm 2)) :
    (rateWords (rateWords (t,2) wa 4) wm 2).1 = Advance.input t a (Split.bytes x) := by
  have ee : rateWords (t,2) wa 4 = ((rateWords (t,2) wa 4).1,6) := rfl
  have e := Advance.input_fold t a (Split.bytes x) (node_length x)
  rw [List.foldl_append,ha,ee] at e
  rw [ee]
  change (Split.bytes x).foldl (absorbByte 136) ((rateWords (t,2) wa 4).1,48) = _ at e
  rw [hm] at e
  have extract (p : State × Nat) (z : State) (h : bytePos p = (z,64)) : p.1 = z := congrArg Prod.fst h
  exact extract _ _ e

theorem build (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (b : Rows)
    (h : Frame (state t) 6 b) (a : Address) (x : Node) :
    ∃ (ab : Slice U8) (da : Slice U64) (fa : Slice U64 → Scratch8) (wa dm : Slice U64)
      (fm : Slice U64 → Scratch8) (wm : Slice U64) (fin : State),
      slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Mono.array_index_mut_range_to blank ⟨4#usize⟩ = ok (da,fa) ∧ load ab da = ok wa ∧
      Mono.array_index_mut_range (fa wa) ⟨4#usize,6#usize⟩ = ok (dm,fm) ∧ load x.to_slice dm = ok wm ∧
      putWords ⟨0#usize,6#usize⟩ b 0#usize (fm wm) = ok (rateColumns fin) ∧
      Frame (state t) 6 (rateColumns fin) ∧ clearCapacity fin = fin ∧
      fin = Advance.input (state t) (view a) (Split.bytes x) := by
  obtain ⟨ab,hab,eab⟩ := address_bytes a
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes,Adrs.bytes,Spec.Fips205.toByte] using congrArg List.length eab
  obtain ⟨da,fa,hd,dal,get⟩ := slots
  obtain ⟨wa,hwa,ewa,_⟩ := load_absorb_refines_fips205 ab da (state t) 2 (.inr al) (by decide) (.inr dal)
  obtain ⟨_,hwa',la,_⟩ := load_refines_fips205 ab da (.inr al) (.inr dal)
  rw [hwa] at hwa'
  have wal : wa.val.length = 4 := by rw [Result.ok_injective hwa',la,dal]
  obtain ⟨dm,fm,hm,dml,put⟩ := get wa wal
  obtain ⟨wm,hwm,ewm,_⟩ := load_absorb_refines_fips205 x.to_slice dm (rateWords (state t,2) wa 4).1 6
    (.inl (by simp)) (by decide) (.inl (by simp [dml]))
  obtain ⟨_,hwm',lm',_⟩ := load_refines_fips205 x.to_slice dm (.inl (by simp)) (.inl (by simp [dml]))
  rw [hwm] at hwm'
  have wml : wm.val.length = 2 := by rw [Result.ok_injective hwm',lm',dml]
  obtain ⟨hc,ec,cap⟩ := leaf_columns seed hs t ht b h (fm wm) (by decide) wa wm (put wm wml) wal wml
  refine ⟨ab,da,fa,wa,dm,fm,wm,_,hab,hd,hwa,hm,hwm,hc,ec,cap,?_⟩
  rw [al,eab,show 32/8 = 4 by decide] at ewa
  simp only [Wire.bytes,Array.val_to_slice,Array.property,show (16#usize).val = 16 by rfl,
    show 16 / 8 = 2 by decide] at ewm
  exact loaded_input (state t) (view a) x wa wm ewa ewm

end SlhSignRelease.Wots
