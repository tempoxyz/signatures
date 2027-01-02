import Release.Path.ConsecutiveFill

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_14UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0WotsPrfclosure_4UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0WotsPrfclosureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Path.Consecutive.Batch
open SlhSignRelease.Batch (Rows Frame leaf_columns payload_slice one_next add_zero)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes

theorem leaf_block (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (b : Rows)
    (h : Frame (state t) 6 b) (idx : Job) (ft : PrfAddr) (s : Slice Node)
    (i : Usize) (hi : i.val < 280) (hl : i.val < s.val.length) :
    ∃ (a : PrfAddr) (out : Rows),
      run_24_loop0_loop0 idx.atFn ⟨0#usize,1#usize⟩ ft idx.sk 2#usize s 2#usize b i = ok (a,out) ∧
      Address.prfView a = stamp (Address.prfView ft) idx.first.val i.val ∧ Frame (state t) 6 out ∧
      ∀ d, first_block_6 out d =
        ok (firstColumns (finalize 136 31 (absorb 136
          (seed ++ (Address.prfView a).bytes ++ idx.sk.val.map Wire.byte)))) := by
  obtain ⟨dst,back,hd,ld,hp⟩ := payload_slice 6#usize (by decide)
  obtain ⟨a,ws,wa,wm,hf,ea,ew,la,lm,ef⟩ := fill_leaf idx ft i hi s.val[i.val] dst ld (state t)
  have hw : (back ws).val.take 6 = wa.val ++ wm.val := by
    rw [← ew]
    exact hp ws (by simp [ew,la,lm])
  obtain ⟨hc,ec,cap⟩ := leaf_columns seed hs t ht b h (back ws) (by decide) wa wm hw la lm
  let fin := (rateWords (rateWords (state t,2) wa 4) wm 2).1
  have add : Usize.wrapping_add ADRS 2#usize = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  obtain ⟨_,hr,rfl⟩ := success (Slice.index_usize_spec s i hl)
  have body : run_24_loop0_loop0.body idx.atFn idx.sk 2#usize s 2#usize i ⟨0#usize,1#usize⟩ ft b =
      ok (.cont (⟨1#usize,1#usize⟩,a,rateColumns fin)) := by
    rw [run_24_loop0_loop0.body, one_next, bind_pair]
    simp only [lift, add_zero, add, bind_ok, hr]
    have same : run_24_loop0_loop0_loop0 ⟨0#usize,6#usize⟩ b 0#usize (back ws) =
        ok (rateColumns fin) := hc
    erw [hd, bind_pair, hf, bind_pair, Mono.range_into_iter, bind_ok, same, bind_ok]
  have done : run_24_loop0_loop0.body idx.atFn idx.sk 2#usize s 2#usize i ⟨1#usize,1#usize⟩ a (rateColumns fin) =
      ok (.done (a,rateColumns fin)) := by
    rw [run_24_loop0_loop0.body, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  refine ⟨a,rateColumns fin,?_,ea,ec,?_⟩
  · unfold run_24_loop0_loop0
    rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  · intro d
    have ml : (idx.sk.val.map Wire.byte).length = 16 := by simp
    obtain ⟨t',he,_,ep,_⟩ := template_refines_fips205 seed (Address.prfView a) _ hs (.inl ml)
    rw [ite_eq_left ml, ht] at he
    obtain rfl := Result.ok_injective he
    change ((Address.prfView a).bytes ++ idx.sk.val.map Wire.byte).foldl (absorbByte 136)
      (lanes t,16) = _ at ef
    rw [ef] at ep
    rw [first_block_refines, ← ep]
    exact congrArg (fun z => ok (firstColumns (keccakF1600 z))) cap

end SlhSignRelease.Path.Consecutive.Batch
