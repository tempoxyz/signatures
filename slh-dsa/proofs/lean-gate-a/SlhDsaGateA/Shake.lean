import SlhDsaGateA.Wire

namespace SlhDsaGateA.Wire.Shake
open Aeneas Aeneas.Std Result slh_dsa_gate_a

private theorem shake_key_len32 (s : Slice Std.U8) (hlen : s.val.length = 32) :
    ∃ vk : slh_dsa.verifying_key.VerifyingKey,
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from s = ok (.Ok vk) ∧
      vk.pk_seed.val = s.val.take 16 ∧
      vk.pk_root.val = s.val.drop 16 := by
  have h16 : (s.val.take 16).length = 16 := by simp [hlen]
  have h16' : (s.val.drop 16).length = 16 := by simp [hlen]
  let pk_seed : Array Std.U8 16#usize := Array.from (s.val.take 16) h16
  let pk_root : Array Std.U8 16#usize := Array.from (s.val.drop 16) h16'
  refine ⟨{ pk_seed := pk_seed, pk_root := pk_root }, ?_, ?_, ?_⟩
  · unfold slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
      typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    have hlenU : Slice.len s = 32#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, hlen]
    have hidx1 : Aeneas.Std.Mono.slice_index_range_to s { «end» := 16#usize } =
        ok (Slice.from (s.val.take 16) (by simp [hlen]; scalar_tac)) := by
      unfold Aeneas.Std.Mono.slice_index_range_to
        core.slice.index.SliceIndexRangeToUsizeSlice.index
      simp [hlen, List.slice]
    have hidx2 : Aeneas.Std.Mono.slice_index_range_from s { start := 16#usize } =
        ok (Slice.from (s.val.drop 16) (by simp [hlen]; scalar_tac)) := by
      unfold Aeneas.Std.Mono.slice_index_range_from
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      simp [hlen, Slice.drop]
    have hclone1 : Aeneas.Std.Mono.ha_clone_from_slice
        (Slice.from (s.val.take 16) (by simp [hlen]; scalar_tac)) = ok pk_seed := by
      unfold Aeneas.Std.Mono.ha_clone_from_slice
      rw [cloneListLen_u8]
      simp [pk_seed, h16]
    have hclone2 : Aeneas.Std.Mono.ha_clone_from_slice
        (Slice.from (s.val.drop 16) (by simp [hlen]; scalar_tac)) = ok pk_root := by
      unfold Aeneas.Std.Mono.ha_clone_from_slice
      rw [cloneListLen_u8]
      simp [pk_root, h16']
    simp [usize_mul_16_2, lift, hlenU, hidx1, hidx2, hclone1, hclone2]
  · simp [pk_seed]
  · simp [pk_root]

def forsTreeBytesList (t : slh_dsa.fors.ForsMTSig) : List Std.U8 :=
  t.sk.val ++ (t.auth.val.map (·.val)).flatten

/-- Canonical byte serialization of an extracted `ForsSignature`. -/
def forsBytesList (f : slh_dsa.fors.ForsSignature) : List Std.U8 :=
  (f.val.map forsTreeBytesList).flatten

/-- Canonical byte serialization of an extracted `XmssSig`. -/
def xmssBytesList (x : slh_dsa.xmss.XmssSig) : List Std.U8 :=
  (x.sig.val.map (·.val)).flatten ++ (x.auth.val.map (·.val)).flatten

/-- Canonical byte serialization of an extracted `HypertreeSig`. -/
def htBytesList (ht : slh_dsa.hypertree.HypertreeSig) : List Std.U8 :=
  (ht.val.map xmssBytesList).flatten

private theorem fors_mt_size_eq :
    slh_dsa.fors.ForsMTSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 208#usize := by
  unfold slh_dsa.fors.ForsMTSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_12_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 12#usize 16#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_add_ok 16#usize c1 (by scalar_tac)
  simp only [hc1, bind_ok, hc2]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem fors_sig_size_eq :
    slh_dsa.fors.ForsSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 2912#usize := by
  unfold slh_dsa.fors.ForsSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_12_eq, usize_14_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_add_ok 12#usize 1#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_mul_ok 14#usize c1 (by scalar_tac)
  obtain ⟨c3, hc3, hv3⟩ := usize_mul_ok c2 16#usize (by scalar_tac)
  simp only [hc1, bind_ok, hc2, hc3]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem wots_sig_size_eq :
    slh_dsa.wots.WotsSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 560#usize := by
  unfold slh_dsa.wots.WotsSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_16_eq, usize_35_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 16#usize 35#usize (by scalar_tac)
  rw [hc1]; congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem xmss_sig_size_eq :
    slh_dsa.xmss.XmssSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 704#usize := by
  unfold slh_dsa.xmss.XmssSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [wots_sig_size_eq, usize_9_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 9#usize 16#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_add_ok 560#usize c1 (by scalar_tac)
  simp only [hc1, bind_ok, hc2]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem ht_sig_size_eq :
    slh_dsa.hypertree.HypertreeSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 4928#usize := by
  unfold slh_dsa.hypertree.HypertreeSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [xmss_sig_size_eq, usize_7_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 704#usize 7#usize (by scalar_tac)
  simp only [bind_ok, hc1]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem fors_mt_try_from_len208 (sl : Slice Std.U8) (hlen : sl.val.length = 208) :
    ∃ t : slh_dsa.fors.ForsMTSig,
      slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok t) ∧
      forsTreeBytesList t = sl.val := by
  unfold slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [fors_mt_size_eq, usize_16_eq, usize_12_eq]
  have hneq : (Slice.len sl != 208#usize) = false := slice_len_bne_false sl 208#usize hlen
  obtain ⟨sks, hsks, hsks_val⟩ := slice_index_range_to_ok sl 16#usize (by change 16 ≤ _; omega)
  have hsks_len : sks.val.length = (16#usize).val := by
    rw [hsks_val, List.length_take]; change min 16 sl.val.length = 16; omega
  obtain ⟨sk, hsk, hsk_val⟩ := ha_clone_from_slice_ok sks hsks_len
  obtain ⟨auth0, hauth0⟩ := ha_default_array_ok (N := 12#usize) default_arr16_ok
  obtain ⟨auth1, hloop, hauth1_val⟩ :=
    chunk16_loop_spec (N := 12#usize) sl 16#usize (by decide) (by change 16 + 12 * 16 ≤ _; omega)
      0#usize (by decide) auth0 (fun j hj => by simp at hj)
  refine ⟨{ sk, auth := auth1 }, ?_, ?_⟩
  · have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 12#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 12#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsks, hsk, hauth0, hiter]
    have hloop' : slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        { start := 0#usize, «end» := 12#usize } sl auth0 = ok auth1 := by
      unfold slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · simp only [forsTreeBytesList, hsk_val, hsks_val, hauth1_val]
    have h16 : (16#usize).val = 16 := rfl
    have h12 : (12#usize).val = 12 := rfl
    rw [h16, h12]
    have htake : (sl.val.drop 16).take (12 * 16) = sl.val.drop 16 :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, List.take_append_drop]

private theorem wots_sig_try_from_len560 (sl : Slice Std.U8) (hlen : sl.val.length = 560) :
    ∃ w : slh_dsa.wots.WotsSig,
      slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok w) ∧
      (w.val.map (·.val)).flatten = sl.val := by
  unfold slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [wots_sig_size_eq, usize_35_eq]
  have hneq : (Slice.len sl != 560#usize) = false := slice_len_bne_false sl 560#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 35#usize) default_arr16_ok
  obtain ⟨w, hloop, hw_val⟩ :=
    chunk16_loop_zero_spec (N := 35#usize) sl (by decide) (by change 35 * 16 ≤ _; omega)
      0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨w, ?_, ?_⟩
  · have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 35#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 35#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
    have hloop' : slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        { start := 0#usize, «end» := 35#usize } sl sig0 = ok w := by
      unfold slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · rw [hw_val]
    have h35 : (35#usize).val = 35 := rfl
    rw [h35]
    exact List.take_of_length_le (by omega)

private theorem xmss_sig_try_from_len704 (sl : Slice Std.U8) (hlen : sl.val.length = 704) :
    ∃ x : slh_dsa.xmss.XmssSig,
      slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok x) ∧
      xmssBytesList x = sl.val := by
  unfold slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [xmss_sig_size_eq, wots_sig_size_eq, usize_9_eq]
  have hneq : (Slice.len sl != 704#usize) = false := slice_len_bne_false sl 704#usize hlen
  obtain ⟨ws, hws, hws_val⟩ := slice_index_range_to_ok sl 560#usize (by change 560 ≤ _; omega)
  have hws_len : ws.val.length = 560 := by
    rw [hws_val, List.length_take]; change min 560 sl.val.length = 560; omega
  obtain ⟨w, hw, hw_val⟩ := wots_sig_try_from_len560 ws hws_len
  obtain ⟨auth0, hauth0⟩ := ha_default_array_ok (N := 9#usize) default_arr16_ok
  obtain ⟨auth1, hloop, hauth1_val⟩ :=
    chunk16_loop_spec (N := 9#usize) sl 560#usize (by decide) (by change 560 + 9 * 16 ≤ _; omega)
      0#usize (by decide) auth0 (fun j hj => by simp at hj)
  refine ⟨{ sig := w, auth := auth1 }, ?_, ?_⟩
  · have hbranch : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok w : core.result.Result slh_dsa.wots.WotsSig Unit) =
        ok (core.ops.control_flow.ControlFlow.Continue w) := rfl
    have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 9#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 9#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hws, hw, hbranch, hauth0, hiter]
    have hloop' : slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        560#usize { start := 0#usize, «end» := 9#usize } sl auth0 = ok auth1 := by
      unfold slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · simp only [xmssBytesList, hw_val, hws_val, hauth1_val]
    have h560 : (560#usize).val = 560 := rfl
    have h9 : (9#usize).val = 9 := rfl
    rw [h560, h9]
    have htake : (sl.val.drop 560).take (9 * 16) = sl.val.drop 560 :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, List.take_append_drop]


private theorem default_fors_mt_ok :
    ∃ d : slh_dsa.fors.ForsMTSig, Aeneas.Std.Mono.MonoDefault.default = ok d := by
  obtain ⟨sk, hsk⟩ := default_arr16_ok
  obtain ⟨auth, hauth⟩ := ha_default_array_ok (N := 12#usize) default_arr16_ok
  unfold Aeneas.Std.Mono.ha_default at hauth
  refine ⟨{ sk, auth }, ?_⟩
  change (do let f0 ← Aeneas.Std.Mono.MonoDefault.default
             let f1 ← Aeneas.Std.Mono.MonoDefault.default
             ok ({ sk := f0, auth := f1 } : slh_dsa.fors.ForsMTSig)) = _
  simp [hsk, hauth]

private theorem default_xmss_ok :
    ∃ d : slh_dsa.xmss.XmssSig, Aeneas.Std.Mono.MonoDefault.default = ok d := by
  obtain ⟨w, hw⟩ := ha_default_array_ok (N := 35#usize) default_arr16_ok
  obtain ⟨a, ha⟩ := ha_default_array_ok (N := 9#usize) default_arr16_ok
  unfold Aeneas.Std.Mono.ha_default at hw ha
  refine ⟨{ sig := w, auth := a }, ?_⟩
  change (do let f0 ← Aeneas.Std.Mono.MonoDefault.default
             let f1 ← Aeneas.Std.Mono.MonoDefault.default
             ok ({ sig := f0, auth := f1 } : slh_dsa.xmss.XmssSig)) = _
  simp [hw, ha]

private theorem fors_sig_try_from_len2912 (sl : Slice Std.U8) (hlen : sl.val.length = 2912) :
    ∃ f : slh_dsa.fors.ForsSignature,
      slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok f) ∧
      forsBytesList f = sl.val := by
  unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [fors_sig_size_eq, usize_14_eq]
  have hneq : (Slice.len sl != 2912#usize) = false := slice_len_bne_false sl 2912#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 14#usize) default_fors_mt_ok
  obtain ⟨f, hloop, hf_val⟩ :=
    outer_try_from_loop_spec (N := 14#usize) 208#usize forsTreeBytesList sl
      (fun (iter1, sig1) =>
        slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body sl iter1 sig1)
      (fun lo acc hge => by
        unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
        simp [range_next_ge lo 14#usize hge, bind_ok])
      (fun lo acc hlt => by
        have h208 : (208#usize).val = 208 := rfl
        have h1 : (1#usize).val = 1 := rfl
        have h14 : (14#usize).val = 14 := rfl
        obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 14#usize hlt
        obtain ⟨i2, hm1, hi2⟩ := wrapping_mul_ok lo 208#usize (by scalar_tac)
        obtain ⟨i3, ha2, hi3⟩ := usize_add_ok lo 1#usize (by scalar_tac)
        obtain ⟨i4, hm2, hi4⟩ := usize_mul_ok i3 208#usize (by scalar_tac)
        rw [h208] at hi2 hi4; rw [h1] at hi3
        obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i4 (by omega) (by omega)
        have hsub_len : sub.val.length = 208 := by rw [hsub_val, List.length_take, List.length_drop]; omega
        obtain ⟨v, hv_ok, hv_bytes⟩ := fors_mt_try_from_len208 sub hsub_len
        have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
        have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo = ok (acc.val[lo.val]'hidx, fun val => acc.set lo val) := by
          unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
          simp [List.getElem?_eq_getElem hidx]
        refine ⟨lo', v, hlo', ?_, ?_⟩
        · rw [hv_bytes, hsub_val, h208]
          have hd : i4.val - i2.val = 208 := by omega
          rw [hd, hi2]
        · obtain ⟨i2_1, ha_i2_add, hi2_1⟩ := wrapping_add_ok i2 208#usize (by scalar_tac)
          rw [h208] at hi2_1
          have hi2_1_eq : i2_1 = i4 :=
            UScalar.eq_of_val_eq (by rw [hi2_1, hi4, hi3, hi2]; ring)
          subst hi2_1_eq
          unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
          simp [hnext, lift, bind_ok, fors_mt_size_eq, hm1, ha_i2_add, hsub, hv_ok, hmut])
      (by change 14 * 208 = _; omega) 0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨f, ?_, hf_val⟩
  have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 14#usize } : core.ops.range.Range Std.Usize) =
      ok { start := 0#usize, «end» := 14#usize } := rfl
  simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
  unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
  exact hloop

private theorem ht_sig_try_from_len4928 (sl : Slice Std.U8) (hlen : sl.val.length = 4928) :
    ∃ ht : slh_dsa.hypertree.HypertreeSig,
      slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok ht) ∧
      htBytesList ht = sl.val := by
  unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [ht_sig_size_eq, usize_7_eq]
  have hneq : (Slice.len sl != 4928#usize) = false := slice_len_bne_false sl 4928#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 7#usize) default_xmss_ok
  obtain ⟨ht, hloop, hht_val⟩ :=
    outer_try_from_loop_spec (N := 7#usize) 704#usize xmssBytesList sl
      (fun (iter1, sig1) =>
        slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body sl iter1 sig1)
      (fun lo acc hge => by
        unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
        simp [range_next_ge lo 7#usize hge, bind_ok])
      (fun lo acc hlt => by
        have h704 : (704#usize).val = 704 := rfl
        have h1 : (1#usize).val = 1 := rfl
        have h7 : (7#usize).val = 7 := rfl
        obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 7#usize hlt
        obtain ⟨i2, hm1, hi2⟩ := wrapping_mul_ok lo 704#usize (by scalar_tac)
        obtain ⟨i3, ha2, hi3⟩ := usize_add_ok lo 1#usize (by scalar_tac)
        obtain ⟨i4, hm2, hi4⟩ := usize_mul_ok i3 704#usize (by scalar_tac)
        rw [h704] at hi2 hi4; rw [h1] at hi3
        obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i4 (by omega) (by omega)
        have hsub_len : sub.val.length = 704 := by rw [hsub_val, List.length_take, List.length_drop]; omega
        obtain ⟨v, hv_ok, hv_bytes⟩ := xmss_sig_try_from_len704 sub hsub_len
        have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
        have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo = ok (acc.val[lo.val]'hidx, fun val => acc.set lo val) := by
          unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
          simp [List.getElem?_eq_getElem hidx]
        refine ⟨lo', v, hlo', ?_, ?_⟩
        · rw [hv_bytes, hsub_val, h704]
          have hd : i4.val - i2.val = 704 := by omega
          rw [hd, hi2]
        · obtain ⟨i2_1, ha_i2_add, hi2_1⟩ := wrapping_add_ok i2 704#usize (by scalar_tac)
          rw [h704] at hi2_1
          have hi2_1_eq : i2_1 = i4 :=
            UScalar.eq_of_val_eq (by rw [hi2_1, hi4, hi3, hi2]; ring)
          subst hi2_1_eq
          unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
          simp [hnext, lift, bind_ok, xmss_sig_size_eq, hm1, ha_i2_add, hsub, hv_ok, hmut])
      (by change 7 * 704 = _; omega) 0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨ht, ?_, hht_val⟩
  have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Std.Usize) =
      ok { start := 0#usize, «end» := 7#usize } := rfl
  simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
  unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
  exact hloop

private theorem shake_sig_len7856 (sl : Slice Std.U8) (hlen : sl.val.length = 7856) :
    ∃ sig : slh_dsa.signature_encoding.Signature,
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok sig) ∧
      sig.randomizer.val = sl.val.take 16 ∧
      forsBytesList sig.fors_sig = (sl.val.drop 16).take 2912 ∧
      htBytesList sig.ht_sig = sl.val.drop 2928 := by
  unfold slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [usize_7856_eq, usize_16_eq]
  have hneq : (Slice.len sl != 7856#usize) = false := slice_len_bne_false sl 7856#usize hlen
  obtain ⟨rand_s, rest_s, hsplit1, hrand_s, hrest_s⟩ :=
    slice_split_at_ok sl 16#usize (by change 16 ≤ _; omega)
  have hrand_len : rand_s.val.length = (16#usize).val := by
    rw [hrand_s, List.length_take]; change min 16 sl.val.length = 16; omega
  obtain ⟨rand, hrand, hrand_val⟩ := ha_clone_from_slice_ok rand_s hrand_len
  have hrest_len : rest_s.val.length = 7840 := by
    rw [hrest_s, List.length_drop]; change sl.val.length - 16 = 7840; omega
  obtain ⟨fors_s, ht_s, hsplit2, hfors_s, hht_s⟩ :=
    slice_split_at_ok rest_s 2912#usize (by change 2912 ≤ _; omega)
  have hfors_len : fors_s.val.length = 2912 := by
    rw [hfors_s, List.length_take]; change min 2912 rest_s.val.length = 2912; omega
  have hht_len : ht_s.val.length = 4928 := by
    rw [hht_s, List.length_drop]; change rest_s.val.length - 2912 = 4928; omega
  obtain ⟨fors_sig, hfors, hfors_val⟩ := fors_sig_try_from_len2912 fors_s hfors_len
  obtain ⟨ht_sig, hht, hht_val⟩ := ht_sig_try_from_len4928 ht_s hht_len
  refine ⟨{ randomizer := rand, fors_sig, ht_sig }, ?_, ?_⟩
  · simp [hneq, hsplit1, bind_ok, hrand, fors_sig_size_eq, hsplit2, hfors, hht]
  · simp only [hrand_val, hrand_s, hfors_val, hfors_s, hht_val, hht_s, hrest_s, List.drop_drop]
    exact ⟨rfl, rfl, rfl⟩

def keyView (k : slh_dsa.verifying_key.VerifyingKey) : Spec.Fips205.PublicKey :=
  ⟨k.pk_seed.val.map byte, k.pk_root.val.map byte⟩

def sigView (s : slh_dsa.signature_encoding.Signature) : Spec.Fips205.Signature :=
  ⟨s.randomizer.val.map byte, (forsBytesList s.fors_sig).map byte, (htBytesList s.ht_sig).map byte⟩

theorem key_refines (s : Slice Std.U8) :
    agrees keyView (slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from s) (Spec.Fips205.decodePk Spec.Fips205.shake_128s (bytes s)) := by
  unfold Spec.Fips205.decodePk
  change agrees keyView _ (if (bytes s).length ≠ 32 then none else some ⟨(bytes s).take 16, (bytes s).drop 16⟩)
  by_cases h : s.val.length = 32
  · obtain ⟨k, hk, hs, hr⟩ := shake_key_len32 s h
    refine ⟨.Ok k, hk, ?_⟩
    simp [bytes, h, keyView, hs, hr]
  · refine ⟨.Err (), ?_, by simp [bytes, h]⟩
    unfold slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
    simp [usize_16_eq, usize_mul_16_2, lift, h, signature.error.Error.new,
      signature.error.Error.Insts.CoreDefaultDefault.default]

theorem sig_refines (s : Slice Std.U8) :
    agrees sigView (slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from s) (Spec.Fips205.decodeSig Spec.Fips205.shake_128s (bytes s)) := by
  unfold Spec.Fips205.decodeSig
  change agrees sigView _ (if (bytes s).length ≠ 7856 then none else
    some ⟨(bytes s).take 16, ((bytes s).drop 16).take 2912, (bytes s).drop 2928⟩)
  by_cases h : s.val.length = 7856
  · obtain ⟨v, hv, hr, hf, ht⟩ := shake_sig_len7856 s h
    refine ⟨.Ok v, hv, ?_⟩
    simp [bytes, h, sigView, hr, hf, ht]
  · refine ⟨.Err (), ?_, by simp [bytes, h]⟩
    have hn : Slice.len s ≠ 7856#usize := by
      intro e
      apply h
      simpa [Slice.len] using congrArg UScalar.val e
    unfold slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from
    simp [usize_7856_eq, hn, signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]

theorem key_strict (x y : Slice Std.U8) (k : slh_dsa.verifying_key.VerifyingKey)
    (hx : slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from x = ok (.Ok k)) (hy : slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from y = ok (.Ok k)) : x = y := by
  refine strict key_refines (fun pk => pk.pkSeed ++ pk.pkRoot) ?_ x y k hx hy
  intro b a ha
  unfold Spec.Fips205.decodePk at ha
  split at ha
  · cases ha
  · cases ha; exact List.take_append_drop _ _

theorem sig_strict (x y : Slice Std.U8) (v : slh_dsa.signature_encoding.Signature)
    (hx : slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from x = ok (.Ok v)) (hy : slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from y = ok (.Ok v)) : x = y := by
  refine strict sig_refines (fun s => s.randomizer ++ (s.forsSig ++ s.htSig)) ?_ x y v hx hy
  intro b a ha
  unfold Spec.Fips205.decodeSig at ha
  split at ha
  · cases ha
  · cases ha
    simp only [← List.drop_drop, List.take_append_drop]

/-- For arbitrary verifier inputs both production decoders return normally.
Each ordinary error agrees with rejection; each success has the FIPS fields
and re-encodes to the entire input, including the final byte. -/
theorem decode_strict (pk sig : Slice Std.U8) :
    ∃ k s,
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from pk = ok k ∧
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig = ok s ∧
      (match k with | .Ok x => some (keyView x, bytes pk) | .Err _ => none) =
        (Spec.Fips205.decodePk Spec.Fips205.shake_128s (bytes pk)).map
          (fun x => (x, Spec.Fips205.encodePk x)) ∧
      (match s with | .Ok x => some (sigView x, bytes sig) | .Err _ => none) =
        (Spec.Fips205.decodeSig Spec.Fips205.shake_128s (bytes sig)).map
          (fun x => (x, Spec.Fips205.encodeSig x)) := by
  obtain ⟨k, hk, hpk⟩ := key_refines pk
  obtain ⟨s, hs, hsig⟩ := sig_refines sig
  refine ⟨k, s, hk, hs, ?_, ?_⟩
  · rw [← hpk]
    cases k with
    | Err _ => rfl
    | Ok x =>
      change some (keyView x) = _ at hpk
      unfold Spec.Fips205.decodePk at hpk
      split at hpk
      · cases hpk
      · simp only [Option.some.inj hpk, Option.map_some, Spec.Fips205.encodePk,
          List.take_append_drop]
  · rw [← hsig]
    cases s with
    | Err _ => rfl
    | Ok x =>
      change some (sigView x) = _ at hsig
      unfold Spec.Fips205.decodeSig at hsig
      split at hsig
      · cases hsig
      · simp only [Option.some.inj hsig, Option.map_some, Spec.Fips205.encodeSig,
          List.append_assoc, ← List.drop_drop, List.take_append_drop]

/-! SHAKE-128s verifier inputs. These indices are in the generated arrays,
not in an independently parsed batch view. -/

private theorem row_entry {α β : Type} (f : α → List β) (n : Nat) (hf : ∀ x, (f x).length = n)
    (xs : List α) (i j : Nat) {x : α} {y : β}
    (hx : xs[i]? = some x) (hy : (f x)[j]? = some y) :
    (xs.flatMap f)[i * n + j]? = some y := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst x
      obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hy
      rw [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem?_append_left hj, hy]
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      rw [List.flatMap_cons, Nat.succ_mul, List.getElem?_append_right (by rw [hf]; omega),
        hf, show i * n + n + j - n = i * n + j by omega]
      exact ih i hx

private theorem lane_block {α : Type} (f : α → List UInt8) (hf : ∀ x, (f x).length = 16)
    (xs : List α) (i : Nat) {x : α} (hx : xs[i]? = some x) :
    f x = Spec.Fips205.block Spec.Fips205.shake_128s (xs.flatMap f) i := by
  change f x = ((xs.flatMap f).drop (i * 16)).take 16
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst x
      rw [Nat.zero_mul, List.drop_zero, List.flatMap_cons, ← hf a, List.take_left]
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.flatMap_cons,
        show List.drop 16 (f a ++ xs.flatMap f) = xs.flatMap f by rw [← hf a, List.drop_left]]
      exact ih i hx

/-- Every FORS secret and sibling, WOTS+ chain input and XMSS sibling returned
by the Rust decoder is the corresponding FIPS 205 block. This is an input
layout theorem, not a claim about hashing, scheduling or root comparison. -/
theorem sig_lanes_refine_fips205 (s : Slice Std.U8) (hlen : s.val.length = 7856) :
    ∃ sig, slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from s =
        ok (.Ok sig) ∧
      (∀ i < 14, ∃ t, sig.fors_sig.val[i]? = some t ∧
        t.sk.val.map byte = Spec.Fips205.block Spec.Fips205.shake_128s
          (((bytes s).drop 16).take 2912) (i * 13) ∧
        ∀ j < 12, ∃ v, t.auth.val[j]? = some v ∧
          v.val.map byte = Spec.Fips205.block Spec.Fips205.shake_128s
            (((bytes s).drop 16).take 2912) (i * 13 + (j + 1))) ∧
      (∀ i < 7, ∃ t, sig.ht_sig.val[i]? = some t ∧
        (∀ j < 35, ∃ v, t.sig.val[j]? = some v ∧
          v.val.map byte = Spec.Fips205.block Spec.Fips205.shake_128s
            ((bytes s).drop 2928) (i * 44 + j)) ∧
        (∀ j < 9, ∃ v, t.auth.val[j]? = some v ∧
          v.val.map byte = Spec.Fips205.block Spec.Fips205.shake_128s
            ((bytes s).drop 2928) (i * 44 + (35 + j)))) := by
  obtain ⟨sig, hs, _, hf, hh⟩ := shake_sig_len7856 s hlen
  let octets := fun v : Array Std.U8 16#usize => v.val.map byte
  have ho : ∀ v, (octets v).length = 16 := by
    intro v
    rw [show octets v = v.val.map byte from rfl, List.length_map, v.property]
    rfl
  refine ⟨sig, hs, ?_, ?_⟩
  · let row := fun t : slh_dsa.fors.ForsMTSig => t.sk :: t.auth.val
    have hr : ∀ t, (row t).length = 13 := by
      intro t
      change (t.sk :: t.auth.val).length = 13
      rw [List.length_cons, t.auth.property]
      rfl
    have he : (sig.fors_sig.val.flatMap row).flatMap octets = ((bytes s).drop 16).take 2912 := by
      rw [show ((bytes s).drop 16).take 2912 = (forsBytesList sig.fors_sig).map byte by
        rw [hf, List.map_take, List.map_drop]; rfl]
      simp only [forsBytesList, forsTreeBytesList, row, octets, ← List.flatMap_def,
        List.flatMap_assoc, List.flatMap_cons, List.map_flatMap, List.map_append]
    intro i hi
    have hi' : i < sig.fors_sig.val.length := by rw [sig.fors_sig.property]; exact hi
    let t := sig.fors_sig.val[i]
    have ht : sig.fors_sig.val[i]? = some t := List.getElem?_eq_getElem hi'
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← he]
      exact lane_block octets ho _ _ (row_entry row 13 hr _ i 0 ht (y := t.sk) rfl)
    · intro j hj
      have hj' : j < t.auth.val.length := by rw [t.auth.property]; exact hj
      have hv := List.getElem?_eq_getElem hj'
      refine ⟨_, hv, ?_⟩
      rw [← he]
      exact lane_block octets ho _ _ (row_entry row 13 hr _ i (j + 1) ht hv)
  · let row := fun t : slh_dsa.xmss.XmssSig => t.sig.val ++ t.auth.val
    have hr : ∀ t, (row t).length = 44 := by
      intro t
      change (t.sig.val ++ t.auth.val).length = 44
      rw [List.length_append, t.sig.property, t.auth.property]
      rfl
    have he : (sig.ht_sig.val.flatMap row).flatMap octets = (bytes s).drop 2928 := by
      rw [show (bytes s).drop 2928 = (htBytesList sig.ht_sig).map byte by
        rw [hh, List.map_drop]; rfl]
      simp only [htBytesList, xmssBytesList, row, octets, ← List.flatMap_def,
        List.flatMap_assoc, List.flatMap_append, List.map_flatMap, List.map_append]
    intro i hi
    have hi' : i < sig.ht_sig.val.length := by rw [sig.ht_sig.property]; exact hi
    let t := sig.ht_sig.val[i]
    have ht : sig.ht_sig.val[i]? = some t := List.getElem?_eq_getElem hi'
    have hw : t.sig.val.length = 35 := t.sig.property
    refine ⟨t, ht, ?_, ?_⟩
    · intro j hj
      have hj' : j < t.sig.val.length := by omega
      have hv := List.getElem?_eq_getElem hj'
      refine ⟨_, hv, ?_⟩
      rw [← he]
      exact lane_block octets ho _ _ (row_entry row 44 hr _ i j ht
        ((List.getElem?_append_left hj').trans hv))
    · intro j hj
      have hj' : j < t.auth.val.length := by rw [t.auth.property]; exact hj
      have hv := List.getElem?_eq_getElem hj'
      refine ⟨_, hv, ?_⟩
      rw [← he]
      apply lane_block octets ho
      apply row_entry row 44 hr _ i (35 + j) ht
      unfold row
      rw [List.getElem?_append_right (by omega), hw, Nat.add_sub_cancel_left, hv]

end SlhDsaGateA.Wire.Shake
