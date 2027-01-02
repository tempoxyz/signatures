import Release.PairBlock
import Release.FillPair

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_1UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct Lanes

theorem pair_block (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 4#usize = ok t) (b : Rows)
    (h : Frame (state t) 8 b) (idx : Indices) (level : U32) (fs : Forest) (lv : level.val < 12) (ft : Tree) (s : Slice Node)
    (i : Usize) (hi : i.val < 14) (hl : i.val < s.val.length) :
    ∃ (a : Tree) (out : Rows),
      run_6_loop0_loop0 idx level fs idx ⟨0#usize,1#usize⟩ ft 2#usize s 4#usize b i = ok (a,out) ∧
      treeView a = { treeView ft with word3 := parent idx level i.val } ∧ Frame (state t) 8 out ∧
      ∀ d, first_block_6 out d =
        ok (firstColumns (finalize 136 31 (absorb 136
          (seed ++ (treeView a).bytes ++ joined (pair idx level fs i.val hi lv s.val[i.val]))))) := by
  obtain ⟨dst,back,hd,ld,hp⟩ := payload_slice 8#usize (by decide)
  obtain ⟨a,ws,wa,wm,wr,hf,ea,ew,la,lm,lr,ef⟩ := fill_pair idx level fs lv ft i hi s.val[i.val] dst ld (state t)
  have hw : (back ws).val.take 8 = wa.val ++ wm.val ++ wr.val := by
    rw [← ew]
    exact hp ws (by simp [ew,la,lm,lr])
  obtain ⟨hc,ec,cap⟩ := pair_columns seed hs t ht b h (back ws) wa wm wr hw la lm lr
  let fin := (rateWords (rateWords (rateWords (state t,2) wa 4) wm 2) wr 2).1
  have add : Usize.wrapping_add ADRS 4#usize = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  obtain ⟨_,hr,rfl⟩ := success (Slice.index_usize_spec s i hl)
  have body : run_6_loop0_loop0.body idx level fs idx 2#usize s 4#usize i ⟨0#usize,1#usize⟩ ft b =
      ok (.cont (⟨1#usize,1#usize⟩,a,rateColumns fin)) := by
    rw [run_6_loop0_loop0.body, one_next, bind_pair]
    simp only [lift, add_zero, add, bind_ok, hr]
    have same : run_6_loop0_loop0_loop0 ⟨0#usize,8#usize⟩ b 0#usize (back ws) =
        ok (rateColumns fin) := hc
    erw [hd, bind_pair, hf, bind_pair, Mono.range_into_iter, bind_ok, same, bind_ok]
  have done : run_6_loop0_loop0.body idx level fs idx 2#usize s 4#usize i ⟨1#usize,1#usize⟩ a (rateColumns fin) =
      ok (.done (a,rateColumns fin)) := by
    rw [run_6_loop0_loop0.body, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  refine ⟨a,rateColumns fin,?_,ea,ec,?_⟩
  · unfold run_6_loop0_loop0
    rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  · intro d
    have ml : (joined (pair idx level fs i.val hi lv s.val[i.val])).length = 32 := by simp [joined]
    obtain ⟨t',he,_,ep,_⟩ := template_refines_fips205 seed (treeView a) _ hs (.inr ml)
    rw [ite_eq_right (by omega), ht] at he
    obtain rfl := Result.ok_injective he
    change ((treeView a).bytes ++ joined (pair idx level fs i.val hi lv s.val[i.val])).foldl (absorbByte 136)
      (lanes t,16) = _ at ef
    rw [ef] at ep
    rw [first_block_refines, ← ep]
    exact congrArg (fun z => ok (firstColumns (keccakF1600 z))) cap

end SlhSignRelease.Batch
