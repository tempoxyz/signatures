import Release.CacheKey

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.verifying.VerifyingKeyMlDsa44
open ml_dsa.algebra.NttMatrixUInt_20UInt_9UInt_10UTermB1B0B0UInt_20UInt_9UInt_10UTermB1B0B0
open core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIterator
namespace MlRelease.Cache
open Wire DecodeStrict Sponge VerifyRow
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

abbrev Chunks := core.slice.iter.ChunksExactMut U8
abbrev It := core.iter.adapters.enumerate.Enumerate Chunks
abbrev Back := It → Chunks
def iter (s : Slice U8) (i : Usize) : It := ⟨⟨s,192,192*i.val⟩,i⟩

private theorem len (ws : _root_.Array (_root_.Array Nat)) (i : Nat) :
    (encoded ws i).length = 192 := by
  rw [encoded,encodeW1Poly,ite_eq_left (by rfl),List.length_flatMap]
  simp only [List.length_cons,List.length_nil]
  rw [List.map_const',List.length_range,List.sum_replicate_nat]

private theorem next (s : Slice U8) (hl : s.val.length = 768) (i : Usize) (hi : i.val < 4) :
    ∃ k block put, next_3 (iter s i) = ok (some (i,block),iter s k,put) ∧
      k.val = i.val+1 ∧ block.val.length = 192 ∧
      ∀ t : It, t.iter.slice.val.length = 768 → ∀ r : Slice U8, r.val.length = 192 →
        (put t (some (i,r))).iter.slice.val = t.iter.slice.val.take (192*i.val) ++ r.val ++
          t.iter.slice.val.drop (192*i.val+192) := by
  obtain ⟨k,hk,ek⟩ := wrapping_add_ok i 1#usize (by scalar_tac)
  change k.val = i.val+1 at ek
  have h : 192*i.val+192 ≤ s.length := by rw [Slice.length,hl];omega
  simp only [next_3,iter,core.slice.iter.IteratorChunksExactMut.next,h,↓reduceIte,bind_ok,hk]
  refine ⟨k,?_⟩
  rw [show 192*k.val = 192*i.val+192 by omega]
  refine ⟨_,_,rfl,ek,?_,?_⟩
  · simp [hl];omega
  · intro t ht r hr
    simp [Slice.length,hr,ht,show 192*i.val+192 ≤ 768 by omega]

variable (vk : ml_dsa.verifying.VerifyingKey) (pk : PublicKey)
    (cm : ∀ row ∈ vk.precomputed_values.inner.A_hat.val, CanonicalVec row.inner)
    (hv : ∀ j hj, Ready pk j (entry vk.precomputed_values.inner.t1_2d_hat j hj))
    (z : NttVector) (cz : CanonicalVec z) (c : NttPolynomial) (cc : canonicalPoly c)
    (h : ml_dsa.hint.Hint)

def highs := w1 pk (view vk.precomputed_values.inner.A_hat) (vectorView z) (residues c)
  (rowsView h.inner.val)

include cm hv cz cc in
private theorem row (i : Usize) (hi : i.val < 4) (w : Polynomial) (dst : Slice U8)
    (hl : dst.val.length = 192) :
    ∃ w' r, mul_sub_row_ntt_inverse vk.precomputed_values.inner.A_hat i z c
        (entry vk.precomputed_values.inner.t1_2d_hat i.val hi) w = ok w' ∧
      ml_dsa.hint.HintMlDsa44.use_hint_and_encode_w1 h i w' dst = ok r ∧
      bytes r = encoded (highs vk pk z c h) i.val := by
  let a := vk.precomputed_values.inner.A_hat
  let d := entry vk.precomputed_values.inner.t1_2d_hat i.val hi
  let v := (entry a i.val hi).inner
  have cv : CanonicalVec v := cm _ (List.getElem_mem _)
  obtain ⟨cd,ed⟩ := hv i.val hi
  obtain ⟨w',hw,cw,ew⟩ := row_refines v.to_slice z.to_slice c d w
    (by rw [Array.val_to_slice,v.property];rfl) (by rw [Array.val_to_slice,z.property];rfl)
    (by rw [Array.val_to_slice];exact cv) (by rw [Array.val_to_slice];exact cz) cc cd
  let hints := entry h.inner i.val hi
  obtain ⟨r,hr,er⟩ := hint_encode_refines hints w' dst cw hl
  refine ⟨w',r,?_,?_,?_⟩
  · rw [mul_sub_row_ntt_inverse,ha_index_ok a i hi,bind_ok,
      module_lattice.maybe_box.MaybeBox_2.Insts.CoreOpsDerefDeref.deref,bind_ok]
    simp only [Mono.ha_as_slice,bind_ok]; exact hw
  · rw [ml_dsa.hint.HintMlDsa44.use_hint_and_encode_w1,
      module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref,bind_ok,
      ha_index_ok h.inner i hi,bind_ok];exact hr
  · have ev : (view a)[i.val]! = vectorView v := by
      rw [getElem!_pos _ _ (by simp [view,hi])];simp [view,v,entry]
    have eh : (rowsView h.inner.val)[i.val]! = hints.val.toArray := by
      rw [getElem!_pos _ _ (by simp [rowsView,hi])];simp [rowsView,hints,entry]
    have e (u : NttVector) : Wide.view u.to_slice = vectorView u := by
      rw [Wide.view,Array.val_to_slice];rfl
    have value : residues w' = approx (view a)[i.val]! (vectorView z) (residues c) (scaled pk i.val) := by
      rw [ew,ev,Wide.dot,e,e,show residues d = _ from ed];rfl
    rw [er,encoded,getElem!_pos (highs vk pk z c h) i.val
      (by unfold highs w1;rw [_root_.Array.size_ofFn];exact hi)]
    simp only [highs,w1,_root_.Array.getElem_ofFn,eh]
    unfold a at value
    rw [← value,high]
    apply congrArg (encodeW1Poly _)
    congr 1
    funext j
    rw [getElem!_pos hints.val.toArray j.val (by simp),getElem!_pos (residues w') j.val
      (by simp [residues])]
    simp only [residues,List.getElem_toArray,List.getElem_map]

include cm hv cz cc in
private theorem loop_rows (s : Slice U8) (hl : s.val.length = 768) (n : Nat)
    (i : Usize) (hi : i.val+n = 4) (w : Polynomial) (back : Back) :
    ∃ t : It, raw_verify_mu_loop back vk h z c w (iter s i) = ok (back t) ∧
      t.iter.slice.val.length = 768 ∧
      bytes t.iter.slice = (bytes s).take (192*i.val) ++
        (List.range' i.val n).flatMap (encoded (highs vk pk z c h)) := by
  induction n generalizing i w back with
  | zero =>
    have ei : i.val = 4 := by omega
    refine ⟨iter s i,?_,hl,?_⟩
    · unfold raw_verify_mu_loop
      rw [loop.eq_1]
      simp [raw_verify_mu_loop.body,next_3,iter,core.slice.iter.IteratorChunksExactMut.next,
        Slice.length,hl,ei]
    · simp [iter,ei,bytes,hl]
  | succ n ih =>
    obtain ⟨k,dst,put,hn,ek,ld,ep⟩ := next s hl i (by omega)
    obtain ⟨w',r,hw,hr,er⟩ := row vk pk cm hv z cz c cc h i (by omega) w dst ld
    let save := fun t : It => {iter s i with iter := (put t (some (i,r))).iter}
    obtain ⟨t,ht,lt,et⟩ := ih k (by omega) w' (back ∘ save)
    have lr : r.val.length = 192 := by simpa [bytes,len] using congrArg List.length er
    have e := ep t lt r lr
    refine ⟨save t,?_,?_,?_⟩
    · have step : raw_verify_mu_loop.body vk h z c back w (iter s i) =
          ok (.cont (back ∘ save,w',iter s k)) := by
        rw [raw_verify_mu_loop.body,hn,bind_ok]
        simp only [module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref,bind_ok]
        apply bind_step (ha_index_ok vk.precomputed_values.inner.t1_2d_hat i (by change i.val < 4;omega))
        apply bind_step hw
        apply bind_step hr; rfl
      unfold raw_verify_mu_loop at ht ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact ht
    · dsimp only [save];rw [e,List.length_append,List.length_append,List.length_drop,
        List.length_take,lr,lt];omega
    · have el : ((bytes s).take (192*k.val)).length = 192*i.val+192 := by
        simp [bytes,hl];omega
      dsimp only [save]
      rw [bytes,e,List.map_append,List.map_append,List.map_take,List.map_drop]
      change (bytes t.iter.slice).take _ ++ bytes r ++ (bytes t.iter.slice).drop _ = _
      rw [er,et,List.take_append_of_le_length (by omega),List.take_take,min_eq_left (by omega),
        List.drop_left' el,List.range'_succ,List.flatMap_cons,List.append_assoc,ek]

theorem zero_buf (n : Usize) :
    (Mono.ha_default : Result (Array U8 n)) = ok (Array.repeat n 0#u8) := by
  change Std.bind (ok 0#u8) (fun x => ok (Array.repeat n x)) = _
  rw [bind_ok]

include cm hv cz cc in
theorem check (mu : Array U8 64#usize) (ct : Array U8 32#usize) (w : Polynomial) (buf : Array U8 768#usize) :
    (do
      let (s1, restore) ← Mono.ha_as_mut_slice buf
      let (cem, chunksBack) ← core.slice.Slice.chunks_exact_mut s1 192#usize
      let (e, enumBack) ← Mono.iter_enumerate_mut cem
      let (e1, identityBack) ← Mono.identity_mut e
      let back ← raw_verify_mu_loop (fun e2 => e2.iter) vk h z c w e1
      let cp : Array U8 32#usize ← Mono.ha_default
      let a ← shake.Shake.Insts.CoreDefaultDefault.default
      let data ← Mono.ha_as_slice mu
      let b ← shake.Shake.Insts.DigestUpdate.update a data
      let ch := enumBack { e with iter := (identityBack { e1 with iter := back }).iter }
      let dst ← Mono.ha_as_slice (restore (chunksBack ch))
      let t ← shake.Shake.Insts.DigestUpdate.update b dst
      let reader ← shake.Shake.Insts.DigestExtendableOutput.finalize_xof t
      let (out, put) ← Mono.ha_as_mut_slice cp
      let (_, r) ← shake.ShakeReader.Insts.DigestXofReader.read reader out
      Mono.ha_eq ct (put r)) =
    ok (wire ct == Spec.Keccak.shake256 (wire mu ++ w1Encode mlDsa44 (highs vk pk z c h))
      mlDsa44.lambdaBytes) := by
  obtain ⟨it,hit,lit,eit⟩ := loop_rows vk pk cm hv z cz c cc h buf.to_slice (by simp) 4 0#usize rfl w (·.iter)
  let encodedRows := Array.from_slice buf it.iter.slice
  have eb : bytes encodedRows.to_slice = w1Encode mlDsa44 (highs vk pk z c h) := by
    unfold encodedRows
    rw [bytes,Array.val_to_slice,Array.from_slice_val _ _ lit]
    change bytes it.iter.slice = _
    rw [eit, w1Encode,List.range_eq_range',show 192*(0#usize).val = 0 by rfl,List.take_zero,List.nil_append];rfl
  obtain ⟨a,ha,ea⟩ := initial
  have h0 : a.cursor.pos.val = 0 := congrArg Prod.snd ea
  obtain ⟨b,hb,lb,eb'⟩ := update_refines a mu.to_slice (by omega)
  obtain ⟨t,ht,lt,et⟩ := update_refines b encodedRows.to_slice lb
  have out : cursorState t = Spec.Keccak.absorb 136 (wire mu ++ w1Encode mlDsa44 (highs vk pk z c h)) := by
    rw [et,eb,eb',ea,Spec.Keccak.absorb,List.foldl_append,bytes,Array.val_to_slice];rfl
  have done := finish_refines t ct _ out lt
  rw [finish,zero_buf,bind_ok] at done
  simp only [Mono.ha_as_mut_slice,Array.to_slice_mut,bind_ok] at done
  simp only [Mono.ha_as_mut_slice,Array.to_slice_mut,bind_ok,core.slice.Slice.chunks_exact_mut,
    show (192#usize).val > 0 by decide,↓reduceIte,Mono.iter_enumerate_mut,Mono.identity_mut]
  apply bind_step hit
  simp only [zero_buf,bind_ok,ha,Mono.ha_as_slice,hb]
  apply bind_step ht
  exact done

end MlRelease.Cache
