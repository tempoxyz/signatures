import Release.Path.Site
import Release.Path.TStart

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
namespace SlhSignRelease.Path.Compress
open Direct SlhSignRelease.Batch Sponge Lanes
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem read_chunk (m : Slice ChainsRow) (base : Usize) (r : ChainsRow)
    (hr : m.index_usize base = ok r) (c : Usize) (x : Node) (hx : Array.index_usize r c = ok x)
    (s : State) (p : Usize) (hp : p.val < 17) :
    ∃ w t q, run6_loop0_loop3_loop0 one m base c scratch = ok w ∧
      run6_loop0_loop3_loop1 two 1#usize (grid s) p w = ok (grid t,q) ∧
      q.val < 17 ∧ (Split.bytes x).foldl (absorbByte 136) (s,8*p.val) = (t,8*q.val) := by
  obtain ⟨dst,f,hd,ld,paste⟩ := front blankWords 2#usize (by decide)
  obtain ⟨ws,hw,ew,ep,_⟩ := load_absorb_refines_fips205 x.to_slice dst s p.val
    (.inl (by simp)) hp (.inl (by simp [ld]))
  obtain ⟨_,hw',lw,_⟩ := load_refines_fips205 x.to_slice dst (.inl (by simp)) (.inl (by simp [ld]))
  rw [hw] at hw'
  have wl : ws.val.length = 2 := by rw [Result.ok_injective hw',lw,ld];rfl
  let w := scratch.set 0#usize (f ws)
  have ready : Loaded w ws 2 := loaded _ _ _ (by decide) (paste ws wl).1
  obtain ⟨q,hq,eq⟩ := msg_words w ws ready s p hp
  simp only [Wire.bytes,Array.val_to_slice,Array.property,show (16#usize).val = 16 by rfl,
    show 16 / 8 = 2 by decide] at ew ep
  refine ⟨w,_,q,?_,hq,by rw [eq];exact ep,?_⟩
  · have body : run6_loop0_loop3_loop0.body m base c one scratch =
        ok (.cont (⟨1#usize,1#usize⟩,w)) := by
      rw [run6_loop0_loop3_loop0.body,one,one_next,bind_pair];dsimp only
      erw [add_zero,lift,bind_ok,hr,bind_ok,Mono.ha_index_usize,hx,bind_ok,
        Mono.ha_as_slice,bind_ok,scratch_zero,bind_pair,hd,bind_pair,hw,bind_ok]
    unfold run6_loop0_loop3_loop0
    rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    rw [run6_loop0_loop3_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair]
    dsimp only;rw [bind_ok]
  · rw [eq];exact ew

theorem read_message (m : Slice ChainsRow) (base : Usize) (r : ChainsRow)
    (hr : m.index_usize base = ok r) (s : State) :
    ∃ t q, run6_loop0_loop3 two ⟨0#usize,35#usize⟩ m base 1#usize (grid s) 6#usize =
      ok (grid t,q) ∧ q.val < 17 ∧
        (r.val.flatMap Split.bytes).foldl (absorbByte 136) (s,48) = (t,8*q.val) := by
  have go (xs : List Node) (c : Usize) (a : State) (p : Usize) (hp : p.val < 17)
      (h : r.val.drop c.val = xs) (hc : c.val ≤ 35) :
      ∃ t q, run6_loop0_loop3 two ⟨c,35#usize⟩ m base 1#usize (grid a) p = ok (grid t,q) ∧
        q.val < 17 ∧ (xs.flatMap Split.bytes).foldl (absorbByte 136) (a,8*p.val) = (t,8*q.val) := by
    induction xs generalizing c a p with
    | nil =>
      have he := List.drop_eq_nil_iff.mp h
      simp at he
      refine ⟨a,p,?_,hp,rfl⟩
      unfold run6_loop0_loop3
      rw [loop.eq_1];dsimp only
      rw [run6_loop0_loop3.body,Wire.range_next_ge _ _ (by simp;omega),bind_pair]
      dsimp only;rw [bind_ok]
    | cons x xs ih =>
      have hlt : c.val < r.val.length := by
        have e := congrArg List.length h
        simp only [List.length_drop,List.length_cons] at e; omega
      rw [List.drop_eq_getElem_cons hlt,List.cons.injEq] at h
      obtain ⟨i,hi,ei⟩ := Wire.range_next_lt c 35#usize (by simpa using hlt)
      have hx : Array.index_usize r c = ok x := by rw [read_element _ _ (by simpa using hlt),h.1]
      obtain ⟨w,t,q,hw,ht,hq,eq⟩ := read_chunk m base r hr c x hx a p hp
      obtain ⟨y,z,hy,hz,ez⟩ := ih i t q hq (by rw [ei];exact h.2) (by simp at hlt;omega)
      refine ⟨y,z,?_,hz,?_⟩
      · have body : run6_loop0_loop3.body two m base 1#usize ⟨c,35#usize⟩ (grid a) p =
            ok (.cont (⟨i,35#usize⟩,grid t,q)) := by
          rw [run6_loop0_loop3.body,hi,bind_pair];dsimp only
          erw [Mono.range_into_iter,bind_ok,hw,bind_ok,ht,bind_pair]
        unfold run6_loop0_loop3 at hy ⊢
        rw [loop.eq_1];dsimp only;rw [body,bind_ok];exact hy
      · rw [List.flatMap_cons,List.foldl_append,eq,ez]
  exact go r.val 0#usize s 6#usize (by decide) (by simp) (by decide)

end SlhSignRelease.Path.Compress
