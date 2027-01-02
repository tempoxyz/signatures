import Release.VerifyRow

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.verifying.VerifyingKeyMlDsa87
namespace MlRelease.VerifyRow
open Wire DecodeStrict Sponge

set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

private theorem loop_rows (ys : Bytes) (pk : PublicKey) (rows : Matrix.Mat) (z : NttVector)
    (c : NttPolynomial) (inputs : Inputs ys pk rows z c) (h : ml_dsa.hint.Hint) (parts : Packets)
    (xs : List (Array U8 320#usize)) (i : Usize) (hi : i.val+xs.length = 8)
    (hs : parts.val.drop i.val = xs)
    (he : (xs.flatMap Array.val).map byte = ys.drop (32+320*i.val))
    (t d w : Polynomial) (s : shake.Shake) (hl : s.cursor.pos.val < 136) (buf : Scratch) :
    ∃ u, verify_encoded_with_context_loop h rows 128#usize z c t d w s buf (cursor parts i) = ok u ∧
      u.cursor.pos.val < 136 ∧ cursorState u =
        ((List.range' i.val xs.length).flatMap (encoded (rowsW pk rows z c h))).foldl
          (Spec.Keccak.absorbByte 136) (cursorState s) := by
  induction xs generalizing i t d w s buf with
  | nil =>
    refine ⟨s,?_,hl,rfl⟩
    have hn : Mono.enumerate_next (cursor parts i) = ok (none,cursor parts i) := by
      unfold cursor Mono.enumerate_next core.iter.adapters.enumerate.IteratorEnumerate.next
      dsimp only
      erw [iter_nil parts i.val hs,bind_ok];rfl
    have hd : verify_encoded_with_context_loop.body h rows 128#usize c z t d w s buf (cursor parts i) =
        ok (.done s) := by
      rw [verify_encoded_with_context_loop.body,hn,bind_ok];rfl
    unfold verify_encoded_with_context_loop
    rw [loop.eq_1];dsimp only;rw [hd,bind_ok]
  | cons x xs ih =>
    rw [List.length_cons] at hi
    obtain ⟨hn,et⟩ := iter_cons _ _ _ _ hs
    obtain ⟨k,hk,ek⟩ := usize_add_ok i 1#usize (by scalar_tac)
    change k.val = i.val+1 at ek
    have next : Mono.enumerate_next (cursor parts i) = ok (some (i,x),cursor parts k) := by
      unfold cursor Mono.enumerate_next core.iter.adapters.enumerate.IteratorEnumerate.next
      dsimp only
      erw [hn,bind_pair];simp [hk,ek]
    rw [List.flatMap_cons,List.map_append] at he
    have ex : wire x = (ys.drop (32+320*i.val)).take 320 := by
      rw [← he,wire,List.take_left' (by simp)]
    have ey : (xs.flatMap Array.val).map byte = ys.drop (32+320*k.val) := by
      rw [show 32+320*k.val = 32+320*i.val+320 by omega,← List.drop_drop,← he,List.drop_left' (by simp)]
    obtain ⟨t',d',w',s',buf',hb,ls,es⟩ := step ys pk rows z c inputs h t d w s hl buf parts i k
      (by omega) x ex next
    obtain ⟨u,hu,lu,eu⟩ := ih k (by omega) (by rw [ek];exact et) ey t' d' w' s' ls buf'
    refine ⟨u,?_,lu,?_⟩
    · unfold verify_encoded_with_context_loop at hu ⊢
      rw [loop.eq_1];dsimp only;rw [hb,bind_ok];exact hu
    · rw [eu,ek,es,List.length_cons,List.range'_succ,List.flatMap_cons,List.foldl_append]

/-- Stream the representative and all eight encoded rows, then compare
the 64-byte digest, using the actual extracted row loop. -/
theorem check (ys : Bytes) (pk : PublicKey) (rows : Matrix.Mat) (z : NttVector) (c : NttPolynomial)
    (inputs : Inputs ys pk rows z c) (h : ml_dsa.hint.Hint) (mu : Array U8 64#usize)
    (ct : Array U8 64#usize) (t1 : Array U8 2560#usize) (he : wire t1 = ys.drop 32)
    (t d : Polynomial) :
    (do
      let hasher ← shake.Shake.Insts.CoreDefaultDefault.default
      let data ← Mono.ha_as_slice mu
      let s ← shake.Shake.Insts.DigestUpdate.update hasher data
      let buf := Array.repeat 192#usize 0#u8
      let enc ← Mono.ha_as_slice t1
      let (parts,_) ← core.slice.Slice.as_chunks 320#usize enc
      let iter ← core.slice.Slice.iter parts
      let it ← Mono.iter_enumerate iter
      let e ← Mono.identity it
      let u ← verify_encoded_with_context_loop h rows 128#usize z c t d t s buf e
      finish u ct) = ok (wire ct == Spec.Keccak.shake256
        (wire mu ++ w1Encode mlDsa87 (rowsW pk rows z c h)) mlDsa87.lambdaBytes) := by
  obtain ⟨a,ha,ea⟩ := initial
  have hh : a.cursor.pos.val = 0 := congrArg Prod.snd ea
  obtain ⟨s,hs,ls,es⟩ := update_refines a mu.to_slice (by omega)
  obtain ⟨⟨parts,rest⟩,hp,el,lt,ep⟩ := success
    (core.slice.Slice.as_chunks.spec 320#usize t1.to_slice (by decide))
  simp only [Slice.length,Array.val_to_slice,t1.property,show (320#usize).val = 320 by rfl,
    show (2560#usize).val = 2560 by rfl] at el lt ep
  have hl : parts.val.length = 8 := by omega
  rw [List.eq_nil_of_length_eq_zero (show rest.val.length = 0 by omega),List.append_nil] at ep
  obtain ⟨u,hu,lu,eu⟩ := loop_rows ys pk rows z c inputs h parts parts.val 0#usize
    (by simp [hl]) rfl (by rw [ep];exact he) t d t s ls (Array.repeat 192#usize 0#u8)
  have out : cursorState u = Spec.Keccak.absorb 136 (wire mu ++ w1Encode mlDsa87 (rowsW pk rows z c h)) := by
    rw [eu,es,ea,hl,Spec.Keccak.absorb,List.foldl_append,w1Encode,List.range_eq_range']
    rw [bytes,Array.val_to_slice];rfl
  simp only [ha,bind_ok,Mono.ha_as_slice,hs,hp]
  apply bind_step (core.slice.Slice.iter.eq_1 parts)
  simp only [Mono.iter_enumerate,Mono.identity,bind_ok]
  apply bind_step hu
  exact finish_refines u ct _ out lu

end MlRelease.VerifyRow
