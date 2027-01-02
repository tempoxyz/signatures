import Release.LayerJobs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge
open SlhSignRelease.Path.Xmss (tree_addr)
namespace SlhParallel
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def enumerated (cs : Slice Coord) (i : Usize) : Enumeration := ⟨⟨cs,i.val⟩,i⟩

theorem coordinate_next (cs : Slice Coord) (i : Usize) (hi : i.val < cs.val.length) :
    ∃ k : Usize, Mono.enumerate_next (enumerated cs i) =
      ok (some (i, cs.val[i.val]), enumerated cs k) ∧ k.val = i.val + 1 := by
  obtain ⟨j,hj,ej⟩ := Wire.usize_add_ok i 1#usize (by scalar_tac)
  refine ⟨j, ?_, ej⟩
  unfold Mono.enumerate_next
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,enumerated]
  rw [iter_next _ _ hi,bind_pair]
  simp only [hj,bind_ok,ej,show (1#usize).val = 1 by rfl]

theorem coordinate_end (cs : Slice Coord) (i : Usize) (hi : i.val = cs.val.length) :
    Mono.enumerate_next (enumerated cs i) = ok (none, enumerated cs i) := by
  unfold Mono.enumerate_next
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,enumerated,hi]
  rw [iter_end,bind_ok];rfl

theorem consume_layer (s : Suite) (sk : Node) (pk : Bytes) (cs : Slice Coord)
    (j k : Usize) (hj : j.val < 7) (ej : j.val < cs.val.length)
    (t : U64) (i : U32) (atJ : cs.val[j.val] = (t,i))
    (hk : Mono.range_next_usize ⟨j,7#usize⟩ = ok (some j,⟨k,7#usize⟩))
    (ek : k.val = j.val + 1)
    (xs : Outputs) (good : LayerOK s sk pk j t i xs)
    (it : Cursor) (tail : Outputs) (hit : rest it = xs ++ tail)
    (v : HtSig) (m : Node) :
    ∃ it' w r y,
      assemble_hypertree_loop.body s cs ⟨j,7#usize⟩ it m v =
        ok (.cont (⟨k,7#usize⟩,it',r,w)) ∧
      rest it' = tail ∧ (k.val < 7 → r = y) ∧
      htStep shake_128s (Split.bytes sk) pk (Ht.written v j.val,Split.bytes m,t.val,i.val) j.val =
        (Ht.written w k.val,Split.bytes y,t.val / 512,t.val % 512) := by
  obtain ⟨sig,key,it',addr,y,hc,ec,hy,es,ey⟩ := good it tail m hit
  obtain ⟨_,hr,rfl⟩ := success (Slice.index_usize_spec cs j ej)
  rw [atJ] at hr
  obtain ⟨l,hl,el⟩ := Wire.wrapping_add_ok j 1#usize (by scalar_tac)
  obtain rfl : l = k := UScalar.eq_of_val_eq (by simp [el,ek])
  have hk' : l < 7#usize ↔ l.val < 7 := Iff.rfl
  let w := v.set j sig
  refine ⟨it',w,if l < 7#usize then y else m,y,?_,ec,fun h => ite_eq_left (hk'.mpr h),?_⟩
  · rw [assemble_hypertree_loop.body,hk,bind_pair];dsimp only
    erw [hr,bind_ok]
    simp only [Aeneas.Std.uncurry]
    erw [init_addr,bind_ok,(convert_layer j hj).1,bind_ok,Mono.result_expect,bind_ok,
      zerocopy.byteorder.U32BigEndian.set,bind_ok,zerocopy.byteorder.U64BigEndian.set,bind_ok,
      tree_addr (base j t),bind_ok,hc,bind_ok]
    simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      lift,hl,typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE]
    split
    · erw [hy,bind_ok,bind_pair,Chains.edit v j hj,bind_pair]
      rfl
    · erw [bind_pair,Chains.edit v j hj,bind_pair]
      rfl
  · have e := Ht.step_spec sk m pk v (UScalar.cast .U32 j) t i sig es
    unfold Ht.progress at e
    rw [(convert_layer j hj).2] at e
    have w' : Ht.written w l.val = Ht.written v j.val ++ xmssBytes sig := by
      have h : j.val < w.val.length := by simp [hj]
      rw [Ht.written,ek,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_singleton]
      simp only [w,Array.set_val_eq,List.getElem_set_self,List.take_set_of_le le_rfl,Ht.written]
    rw [e,w',ey]
    rfl

def remainingBytes (sk : Node) (pk : Bytes) (j n : Nat) (st : Ht.State) :=
  (((List.range n).map (fun r => j+r)).foldl (htStep shake_128s (Split.bytes sk) pk) st).1

theorem remaining_succ (sk : Node) (pk : Bytes) (j n : Nat) (st : Ht.State) :
    remainingBytes sk pk j (n+1) st = remainingBytes sk pk (j+1) n
      (htStep shake_128s (Split.bytes sk) pk st j) := by
  have he : (fun k => j + k) ∘ (fun k => 1+k) = (fun k => (j+1)+k) := by
    funext k
    simp [Nat.add_assoc]
  rw [remainingBytes,show n+1 = 1+n by omega,List.range_add,List.map_append,List.foldl_append,
    List.map_map,he]
  rfl

theorem layers (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk) (a : Fors.Tree)
    (cs : Slice Coord) (hc : cs.val.length = 7) (n : Nat)
    (j : Usize) (hj : j.val + n = 7) (t : U64) (i : U32) (hi : i.val < 512)
    (hcs : cs.val.drop j.val = locations n t i) (v : Tasks) (hv : v.val.length + 34*n ≤ 256) :
    ∃ w xs, build_jobs_loop1 9#u32 v ⟨cs,j.val⟩ j = ok w ∧ Writes (run_job s sk a) v w xs ∧
      ∀ it init m ref, rest it = xs → (0 < n → m = ref) →
        ∃ out it', assemble_hypertree_loop ⟨j,7#usize⟩ s it cs m init = ok (.Ok out,it') ∧
          htBytes out = remainingBytes sk pk j.val n (Ht.written init j.val,Split.bytes ref,t.val,i.val) := by
  induction n generalizing j t i v with
  | zero =>
    have he : j.val = 7 := by omega
    refine ⟨v,[],?_,Writes.empty _ _,?_⟩
    · rw [build_jobs_loop1,loop.eq_1];dsimp only
      erw [build_jobs_loop1.body,coordinate_end cs j (by omega),bind_pair,bind_ok]
    · intro it init m ref _ _
      refine ⟨init,it,?_,?_⟩
      · rw [assemble_hypertree_loop,loop.eq_1];dsimp only
        rw [assemble_hypertree_loop.body,Wire.range_next_ge _ _ (by simp;omega),bind_pair,bind_ok]
      · change htBytes init = Ht.written init j.val
        rw [Ht.written,List.take_of_length_le (by simp;omega)];rfl
  | succ n ih =>
    have lt : j.val < 7 := by omega
    have lc : j.val < cs.val.length := by omega
    rw [locations,List.drop_eq_getElem_cons lc,List.cons.injEq] at hcs
    obtain ⟨k,hk,ek⟩ := coordinate_next cs j lc
    rw [hcs.1] at hk
    obtain ⟨l,hl,el⟩ := Wire.range_next_lt j 7#usize lt
    obtain rfl : l = k := UScalar.eq_of_val_eq (el.trans ek.symm)
    obtain ⟨u,b,w,xs,hu,hb,hw,ew,jw,good⟩ :=
      layer_jobs s sk pk hs a j lt t i hi (enumerated cs l) v (by omega)
    obtain ⟨_,em,et⟩ := Ht.indices t
    obtain ⟨z,ys,hz,jz,cz⟩ := ih l (by omega) (Ht.up t) (UScalar.cast .U32 (Ht.mask t))
      (by omega) (by rw [el];exact hcs.2) w (by omega)
    refine ⟨z,xs++ys,?_,jw.join jz,?_⟩
    · unfold build_jobs_loop1 at hz ⊢
      rw [loop.eq_1];dsimp only
      erw [build_jobs_loop1.body,hk,bind_pair];dsimp only
      simp only [Aeneas.Std.uncurry,hu,bind_ok,Mono.range_into_iter,XMSS_JOB_HEIGHT]
      erw [hb,bind_ok];simp only [Aeneas.Std.uncurry,hw,bind_ok]
      exact hz
    · intro it init m ref hit hr
      obtain rfl := hr (by omega)
      obtain ⟨it1,v1,r,y,hstep,hrest,hy,es⟩ := consume_layer s sk pk cs j l lt lc t i
        hcs.1 hl el xs good it ys hit init m
      obtain ⟨out,it',ho,eo⟩ := cz it1 v1 r y hrest (fun _ => hy (by omega))
      refine ⟨out,it',?_,?_⟩
      · unfold assemble_hypertree_loop at ho ⊢
        rw [loop.eq_1];dsimp only;rw [hstep,bind_ok];exact ho
      · rw [remaining_succ,es,← el,eo,et,em]

end SlhParallel
