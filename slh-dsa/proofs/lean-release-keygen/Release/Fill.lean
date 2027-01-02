import Release.Index
import Release.LeafBlock
import Release.Suite

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhKeygenRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0WotsPrfclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0WotsPrfclosureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhKeygenRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes
open prf_sk_many.closure.Insts.CoreOpsFunctionFnTupleMutWotsPrfUsizeSharedArrayU816MutSliceU64

def emptyPayload : Payload := Array.repeat 12#usize 0#u64

theorem payload_slice (n : Usize) (hn : n.val ≤ 12) :
    ∃ (dst : Slice U64) (back : Slice U64 → Payload),
      Mono.array_index_mut_range_to emptyPayload ⟨n⟩ = ok (dst,back) ∧
      dst.val.length = n.val ∧ ∀ ws : Slice U64, ws.val.length = n.val →
        ((back ws).val.take n.val) = ws.val := by
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range_to emptyPayload.to_slice ⟨n⟩) _ =
    ok (dst,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range_to, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp [hn]), bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice,hn],?_⟩
  intro ws hw
  simp [Array.from_slice, Slice.from_val, List.setSlice!, hw, Nat.min_eq_left hn, show n.val + (12 - n.val) = 12 by omega]

theorem fill_leaf (idx : Job) (ft : PrfAddr) (i : Usize) (hi : i.val < 280) (x : Node)
    (dst : Slice U64) (hl : dst.val.length = 6) (t : State) :
    ∃ (a : PrfAddr) (ws wa wm : Slice U64),
      call (idx.atFn,idx.sk,2#usize) (ft,i,x,dst) = ok (a,ws) ∧
      Address.prfView a = stamp (Address.prfView ft) idx.first.val i.val ∧
      ws.val = wa.val ++ wm.val ∧ wa.val.length = 4 ∧ wm.val.length = 2 ∧
      ((Address.prfView a).bytes ++ idx.sk.val.map Wire.byte).foldl (absorbByte 136) (t,16) =
        bytePos (rateWords (rateWords (t,2) wa 4) wm 2) := by
  obtain ⟨a,ha,ea⟩ := select_prf idx ft i hi
  obtain ⟨ab,hab,eab⟩ := Address.prf_bytes a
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
  have fl : (fa wa).val.length = 6 := by rw [hfa]; simp [hl]
  obtain ⟨⟨dm,fm⟩,hm,_,lm,hfm⟩ :=
    success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ⟨4#usize,6#usize⟩ (fa wa) (by simp) (by simp [Slice.length,fl]))
  have dml : dm.val.length = 2 := lm
  obtain ⟨wm,hwm,ewm,_⟩ := load_absorb_refines_fips205 idx.sk.to_slice dm (rateWords (t,2) wa 4).1 6
    (.inl (by simp)) (by decide) (.inl (by simp [dml]))
  obtain ⟨_,hwm',lm',_⟩ := load_refines_fips205 idx.sk.to_slice dm (.inl (by simp)) (.inl (by simp [dml]))
  rw [hwm] at hwm'
  have wml : wm.val.length = 2 := by rw [Result.ok_injective hwm',lm',dml]
  refine ⟨a,fm wm,wa,wm,?_,ea,?_,wal,wml,?_⟩
  · have add : Usize.wrapping_add ADRS 2#usize = 6#usize := by
      apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    unfold call
    change Std.bind
      (slh_dsa.wots.WotsParams.wots_pk_gen_many.closure.Insts.CoreOpsFunctionFnPairMutWotsPrfUsize.call
        idx.atFn (ft,i)) _ = _
    erw [ha,bind_ok,hab,bind_ok,Mono.slice_index_mut_range_to, add, ADRS,hd,bind_pair,
      hwa,bind_ok,slh_dsa.signing_key.SkSeed.Insts.CoreConvertAsRefSliceU8.as_ref,Mono.ha_as_slice,bind_ok,lift,bind_ok,Mono.slice_index_mut_range,hm,bind_pair,hwm,bind_ok]
  · rw [hfm]
    simp [Slice.setSlice!, Slice.from_val, hfa, List.setSlice!, hl, wal, wml]
    rw [List.take_of_length_le (le_of_eq wal), List.take_of_length_le (le_of_eq wml)]
  · rw [al,eab] at ewa
    rw [List.foldl_append,ewa]
    simp only [Wire.bytes, Array.val_to_slice, Array.property, show (16#usize).val = 16 by rfl,
      show 16 / 8 = 2 by decide] at ewm
    exact ewm

end SlhKeygenRelease.Batch
