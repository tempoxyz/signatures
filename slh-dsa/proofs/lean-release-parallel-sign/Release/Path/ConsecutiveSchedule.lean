import Release.Path.ConsecutiveAssign

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_4UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Path.Consecutive.Wots
open SlhSignRelease.Batch (Rows Frame)
open SlhSignRelease.Wots (Address lane finish_lane view)
open Direct Sponge SlhSignRelease.Path.Consecutive.Batch Lanes
set_option maxHeartbeats 185000
set_option maxRecDepth 6000

theorem schedule (idx : Job) (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (a : Address) (start steps : Slice U32) (valid : Valid start steps 280)
    (n : Nat) (s : Slice Node) (b : Rows) (old : Usize) (want : U32) (next : Usize)
    (len : s.val.length = 280) (h : Frame (state t) 6 b)
    (hw : want.val ≤ 15) (hn : next.val ≤ 280) (fuel : want.val * 281 + 280 - next.val ≤ n) :
    ∃ out, run_15_loop0 a idx.first 35#usize s start steps b (lane old 0#u32) want next = ok out ∧
      out.val.length = 280 ∧ ∀ i (hi : i < 280),
        let v := steps.val[i]'(by rw [valid.2.1];exact hi)
        let d := start.val[i]'(by rw [valid.1];exact hi)
        let z := Split.bytes (s.val[i]'(by omega))
        let y := Split.bytes (out.val[i]?.getD (s.val[i]'(by omega)))
        (Pending want next i v → y = chain shake_128s z d.val v.val seed (stamp (view a) idx.first.val i)) ∧
        (¬ Pending want next i v → y = z) := by
  obtain ⟨la,ls,good⟩ := valid
  induction n using Nat.strong_induction_on generalizing s b old want next with
  | ind n ih =>
    obtain ⟨w,j,search,dec,bound,eq,hit⟩ := seek s steps want next len ls hn hw
    by_cases pos : 0 < w.val
    · obtain ⟨hj,ew⟩ := hit pos
      obtain ⟨st,k,get,ek,frame,cap,est⟩ :=
        assign idx seed hs t ht b h a s start steps old want next w j hj (by omega) (by omega) search pos (by omega)
      have sum := good j.val (by omega) (by omega)
      rw [ew] at sum
      let ad := stamp (view a) idx.first.val j.val
      obtain ⟨_,_,_,hf,saved⟩ := Advance.chain_rounds seed hs t ht st cap frame ad
        (Split.bytes (s.val[j.val]'(by omega))) (node_length _) (start.val[j.val]'(by omega)).val
        w.val sum.le est
      obtain ⟨x,hx,ex⟩ := finish_lane seed _ _ (saved pos) s j (by omega) w pos
      have doneLane : run_15_loop0_loop1 ⟨0#usize,1#usize⟩ s (rateColumns (Advance.rounds st w.val)) (lane j w) w =
          ok (s.set j x,lane j 0#u32) := hx
      have ne : w ≠ core.num.U32.MAX := by
        intro e; have : w.val = 4294967295 := congrArg UScalar.val e;omega
      have step : run_15_loop0.body a idx.first 35#usize start steps s b (lane old 0#u32) want next =
          ok (.cont (s.set j x,rateColumns (Advance.rounds st w.val),lane j 0#u32,w,k)) := by
        rw [run_15_loop0.body,Mono.range_into_iter,bind_ok,typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE,
          get,bind_ok];simp [ne];rw [Advance.advance_refines _ _ (by omega),bind_ok,doneLane,bind_pair]
      obtain ⟨out,ho,lo,eo⟩ := ih (w.val * 281 + 280 - k.val) (by omega)
        (s.set j x) _ j w k (by simp [len]) hf (by omega) (by omega) le_rfl
      refine ⟨out,?_,lo,?_⟩
      · unfold run_15_loop0 at ho ⊢
        rw [loop.eq_1]; dsimp only;rw [step,bind_ok];exact ho
      intro i hi
      have e := eo i hi
      dsimp only at e ⊢
      simp only [List.getElem?_eq_getElem (show i < out.val.length by omega),
        Option.getD_some,Slice.set_val_eq] at e ⊢
      rw [← eq i (by omega)]
      by_cases ij : i = j.val
      · subst i
        rw [ew,List.getElem_set_self] at e
        rw [ew]
        have hp : Pending w j j.val w := ⟨pos,.inr ⟨rfl,le_rfl⟩⟩
        have np : ¬ Pending w k j.val w := by unfold Pending;omega
        exact ⟨fun _ => (e.2 np).trans ex,fun nh => False.elim (nh hp)⟩
      · rw [List.getElem_set_ne (by omega)] at e
        have same : Pending w j i (steps.val[i]'(by omega)) ↔ Pending w k i (steps.val[i]'(by omega)) := by
          unfold Pending;omega
        rw [same];exact e
    · have ez : w = 0#u32 := UScalar.eq_of_val_eq (by simp;omega)
      subst w
      have empty := no_work idx a s start steps b old want next j search
      have done : run_15_loop0.body a idx.first 35#usize start steps s b (lane old 0#u32) want next = ok (.done s) := by
        rw [run_15_loop0.body,Mono.range_into_iter,bind_ok,typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE,
          empty,bind_ok]; simp
      refine ⟨s,?_,len,?_⟩
      · unfold run_15_loop0;rw [loop.eq_1];dsimp only;rw [done,bind_ok]
      intro i hi
      dsimp only
      rw [← eq i (by omega),List.getElem?_eq_getElem (show i < s.val.length by omega)]
      refine ⟨fun p => False.elim ?_,fun _ => rfl⟩
      simp [Pending] at p;omega

end SlhSignRelease.Path.Consecutive.Wots
