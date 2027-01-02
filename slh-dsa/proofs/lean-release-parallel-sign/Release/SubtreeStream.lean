import Release.ReduceJobs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Path
open SlhSignRelease.Path.Xmss (treeAddr)
namespace SlhParallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem subtree_stream (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (first : U32)
    (cnt : Usize) (hc : first.val + cnt.val ≤ 16)
    (n : Nat) (i : Usize) (hi : i.val+n = cnt.val)
    (v : Tasks) (hv : v.val.length+n ≤ 256) :
    ∃ w xs, build_jobs_loop1_loop0_loop0 ⟨i,cnt⟩ v j t first = ok w ∧
      w.val.length = v.val.length+n ∧ Writes (run_job s sk a) v w xs ∧
      ∀ it tail (init : Buf Node), rest it = xs ++ tail → init.val.length = i.val →
        level (base j t) sk pk first.val 5 init →
        ∃ nodes it', collect_subtrees_loop ⟨i,cnt⟩ it init = ok (.Ok nodes,it') ∧
          rest it' = tail ∧ nodes.val.length = cnt.val ∧ level (base j t) sk pk first.val 5 nodes := by
  induction n generalizing i v with
  | zero =>
    refine ⟨v,[],?_,rfl,Writes.empty _ _,?_⟩
    · rw [build_jobs_loop1_loop0_loop0,loop.eq_1];dsimp only
      rw [build_jobs_loop1_loop0_loop0.body,Wire.range_next_ge _ _ (by omega),bind_pair,bind_ok]
    · intro it tail init h l e
      refine ⟨init,it,?_,h,by omega,e⟩
      rw [collect_subtrees_loop,loop.eq_1];dsimp only
      rw [collect_subtrees_loop.body,Wire.range_next_ge _ _ (by omega),bind_pair,bind_ok]
  | succ n ih =>
    obtain ⟨l,hl,el⟩ := Wire.range_next_lt i cnt (by omega)
    let idx := first.wrapping_add (UScalar.cast .U32 i)
    have ec : (UScalar.cast .U32 i).val = i.val := by
      change (i.bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
    have ei : idx.val = first.val + i.val := by
      rw [U32.wrapping_add_val_eq,ec,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac)]
    obtain ⟨x,hx,ex⟩ := subtree_job s sk pk hs a j hj t idx (by omega)
    rw [ei] at ex
    obtain ⟨u,hu,eu,ju⟩ := append_job (run_job s sk a) v (by omega) _ _ hx
    obtain ⟨w,xs,hw,ew,jw,cw⟩ := ih l (by omega) u (by omega)
    refine ⟨w, .XmssSubtree x :: xs,?_,by omega,ju.join jw,?_⟩
    · unfold build_jobs_loop1_loop0_loop0 at hw ⊢
      rw [loop.eq_1];dsimp only
      rw [build_jobs_loop1_loop0_loop0.body,hl,bind_pair];dsimp only
      erw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac),bind_ok,
        Mono.result_expect,bind_ok,lift,bind_ok,hu,bind_ok,bind_ok]
      exact hw
    · intro it tail init hit len hr
      obtain ⟨it1,h1,e1⟩ := pop it (.XmssSubtree x) (xs ++ tail) hit
      obtain ⟨b,hb,eb⟩ := success (Aeneas.Std.alloc.vec.Vec.push_spec init x (by scalar_tac))
      have len' : b.val.length = l.val := by simp [eb,len,el]
      have hr' : level (base j t) sk pk first.val 5 b := by
        unfold level
        rw [eb]
        intro q hq
        by_cases he : q < init.val.length
        · rw [List.getElem_append_left he];exact hr q he
        · simp only [List.length_append,List.length_singleton] at hq
          have eq : q = i.val := by omega
          rw [List.getElem_append_right (by omega)]
          simpa only [show q-init.val.length = 0 by omega,List.getElem_cons_zero,eq,len,Nat.sub_self] using ex
      obtain ⟨z,it',hz,ez,lz,rz⟩ := cw it1 tail b e1 len' hr'
      refine ⟨z,it',?_,ez,lz,rz⟩
      unfold collect_subtrees_loop at hz ⊢
      rw [loop.eq_1];dsimp only
      rw [collect_subtrees_loop.body,hl,bind_pair];dsimp only
      erw [h1,bind_pair];dsimp only
      unfold alloc.vec.VecArrayU816Global.push
      erw [Batch.ha_clone_u8,bind_ok,hb,bind_ok,bind_ok]
      exact hz

end SlhParallel
