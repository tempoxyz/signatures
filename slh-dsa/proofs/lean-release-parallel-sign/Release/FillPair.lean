import Release.Fill
import Release.Sibling

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes
open h_many.closure.Insts.CoreOpsFunctionFnTupleMutForsTreeUsizeSharedArrayU816MutSliceU64

def joined (p : Node × Node) := p.1.val.map Wire.byte ++ p.2.val.map Wire.byte

theorem fill_pair (idx : Indices) (level : U32) (fs : Forest) (lv : level.val < 12) (ft : Tree) (i : Usize) (hi : i.val < 14) (x : Node)
    (dst : Slice U64) (hl : dst.val.length = 8) (t : State) :
    ∃ (a : Tree) (ws wa wm wr : Slice U64),
      call ((idx,level,fs,idx),2#usize) (ft,i,x,dst) = ok (a,ws) ∧
      treeView a = { treeView ft with word3 := parent idx level i.val } ∧
      ws.val = wa.val ++ wm.val ++ wr.val ∧ wa.val.length = 4 ∧ wm.val.length = 2 ∧ wr.val.length = 2 ∧
      ((treeView a).bytes ++ joined (pair idx level fs i.val hi lv x)).foldl (absorbByte 136) (t,16) =
        bytePos (rateWords (rateWords (rateWords (t,2) wa 4) wm 2) wr 2) := by
  obtain ⟨a,ha,ea⟩ := select_pair idx level fs ft i hi lv x
  obtain ⟨⟨left,right⟩,ep⟩ : ∃ y, pair idx level fs i.val hi lv x = y := ⟨_,rfl⟩
  rw [ep] at ha ⊢
  obtain ⟨ab,hab,eab⟩ := tree_bytes a
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes, Adrs.bytes, Spec.Fips205.toByte] using congrArg List.length eab
  obtain ⟨⟨da,fa⟩,hd,_,ld,hfa⟩ :=
    success (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨4#usize⟩ dst (by simp [Slice.length,hl]))
  have dal : da.val.length = 4 := ld
  obtain ⟨wa,hwa,ewa,_⟩ := load_absorb_refines_fips205 ab da t 2 (.inr al) (by decide) (.inr dal)
  obtain ⟨_,hwa',la,_⟩ := load_refines_fips205 ab da (.inr al) (.inr dal)
  rw [hwa] at hwa'
  have wal : wa.val.length = 4 := by rw [Result.ok_injective hwa',la,dal]
  have fl : (fa wa).val.length = 8 := by rw [hfa]; simp [hl]
  obtain ⟨⟨dm,fm⟩,hm,_,lm,hfm⟩ :=
    success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨4#usize,6#usize⟩ (fa wa) (by simp) (by simp [Slice.length,fl]))
  have dml : dm.val.length = 2 := lm
  obtain ⟨wm,hwm,ewm,_⟩ := load_absorb_refines_fips205 left.to_slice dm (rateWords (t,2) wa 4).1 6
    (.inl (by simp)) (by decide) (.inl (by simp [dml]))
  obtain ⟨_,hwm',lm',_⟩ := load_refines_fips205 left.to_slice dm (.inl (by simp)) (.inl (by simp [dml]))
  rw [hwm] at hwm'
  have wml : wm.val.length = 2 := by rw [Result.ok_injective hwm',lm',dml]
  have ml : (fm wm).val.length = 8 := by rw [hfm]; simp [Slice.setSlice!,Slice.from_val,fl]
  obtain ⟨⟨dr,fr⟩,hr,_,lr,hfr⟩ :=
    success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨6#usize,8#usize⟩ (fm wm) (by simp) (by simp [Slice.length,ml]))
  have drl : dr.val.length = 2 := lr
  obtain ⟨wr,hwr,ewr,_⟩ := load_absorb_refines_fips205 right.to_slice dr
    (rateWords (rateWords (t,2) wa 4) wm 2).1 8
    (.inl (by simp)) (by decide) (.inl (by simp [drl]))
  obtain ⟨_,hwr',lr',_⟩ := load_refines_fips205 right.to_slice dr (.inl (by simp)) (.inl (by simp [drl]))
  rw [hwr] at hwr'
  have wrl : wr.val.length = 2 := by rw [Result.ok_injective hwr',lr',drl]
  refine ⟨a,fr wr,wa,wm,wr,?_,ea,?_,wal,wml,wrl,?_⟩
  · have add : Usize.wrapping_add ADRS 2#usize = 6#usize := by
      apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    have add8 : Usize.wrapping_add ADRS (Usize.wrapping_mul 2#usize 2#usize) = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    unfold call
    change Std.bind
      (slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_3.Insts.CoreOpsFunctionFnTupleMutForsTreeUsizeSharedArrayU816.call
        (idx,level,fs,idx) (ft,i,x)) _ = _
    erw [ha,bind_ok]
    change Std.bind (MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref a) _ = _
    erw [hab,bind_ok,Mono.slice_index_mut_range_to]
    unfold ADRS at add add8
    simp only [lift, bind_ok, add, add8, ADRS, Mono.ha_as_slice, Mono.slice_index_mut_range]
    erw [hd,bind_pair,hwa,bind_ok,hm,bind_pair,hwm,bind_ok,hr,bind_pair,hwr,bind_ok]
  · rw [hfr,hfm]
    simp [Slice.setSlice!, Slice.from_val, hfa, List.setSlice!, hl, wal, wml, wrl,
      List.take_of_length_le (le_of_eq wal), List.take_of_length_le (le_of_eq wml),
      List.take_of_length_le (le_of_eq wrl)]
    have eq : 6 = (wa.val ++ wm.val).length := by simp [wal,wml]
    rw [← List.append_assoc, eq, List.take_left, List.append_assoc]
  · rw [al,eab] at ewa
    rw [List.foldl_append,ewa,joined,List.foldl_append]
    simp only [Wire.bytes, Array.val_to_slice, Array.property, show (16#usize).val = 16 by rfl,
      show 16 / 8 = 2 by decide] at ewm ewr
    change (left.val.map Wire.byte).foldl (absorbByte 136) (bytePos (rateWords (t,2) wa (32/8))) = _ at ewm
    rw [ewm]
    exact ewr

end SlhSignRelease.Batch
