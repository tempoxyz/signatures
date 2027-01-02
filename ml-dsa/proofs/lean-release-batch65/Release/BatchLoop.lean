import Release.BatchPrefix
import Release.Portable
import Release.ByteView

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.verifying.batch
open ml_dsa.verifying.batch.verify_encoded_batch.BatchVerify.Insts.KeccakBackendsBackendClosure
namespace MlRelease.Batch
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

abbrev Item := Array U8 1952#usize × Slice U8 × Array U8 3309#usize

theorem singleton (part : Slice Item) (ctx : Slice U8) (dst : Slice Bool) (x : Item)
    (h : part.val = [x]) (hl : dst.val.length = 1) (b : Bool)
    (hv : verify_one_encoded x.1 x.2.1 x.2.2 ctx = ok b) :
    ∃ out, verify_chunk_2 part ctx dst = ok out ∧ out.val = [b] := by
  have hn : part.len = 1#usize := UScalar.eq_of_val_eq (by simp [Slice.len,h])
  have read : Slice.index_usize part 0#usize = ok x := by
    rw [slice_read part _ (by simp [h])]
    simp [h]
  have write := slice_read dst 0#usize (by simp [hl])
  refine ⟨dst.set 0#usize b,?_,?_⟩
  · rw [verify_chunk_2,hn,ite_eq_right (by decide),ite_eq_left rfl,read,bind_ok]
    obtain ⟨key,msg,sig⟩ := x
    dsimp only at hv ⊢
    change Std.bind (verify_one_encoded key msg sig ctx) _ = _
    rw [hv,bind_ok,Slice.index_mut_usize,write,bind_tc_ok,bind_ok];rfl
  · obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hl
    simp [Slice.set,Slice.setAtNat,hy]

theorem groups (xs : Slice Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (f : Item → Bool)
    (hf : ∀ x ∈ xs.val, verify_one_encoded x.1 x.2.1 x.2.2 ctx = ok (f x)) :
    ∃ out, call_once_loop_2 xs ctx init 1#usize 0#usize = ok out ∧ out.val = xs.val.map f := by
  unfold call_once_loop_2
  refine run_prefix xs.val f (fun (out,i) => call_once_loop.body_2 xs ctx 1#usize out i)
    (fun i out => (out,i)) ?_ ?_ init hlen
  · intro i out hi
    dsimp only
    rw [call_once_loop.body_2,ite_eq_right (show ¬ i < xs.len from Nat.not_lt_of_ge (by simpa using hi.ge))]
  · intro i out hi hl hp
    have hm : xs.len.val ≤ Usize.max := by scalar_tac
    change xs.val.length ≤ Usize.max at hm
    obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by simp;omega)
    change j.val = i.val + 1 at ej
    have last : j.val ≤ xs.val.length := by omega
    have hend : core.cmp.impls.OrdUsize.min j xs.len = j := by
      unfold core.cmp.impls.OrdUsize.min
      rw [ite_eq_right (show ¬ xs.len < j from Nat.not_lt_of_ge last)]
    obtain ⟨part,hr,er⟩ := take_group xs i j (by omega) last
    obtain ⟨dst,back,hw,lw,ew⟩ := take_output out i j (by omega) (by omega)
    have he : part.val = [xs.val[i.val]] := by
      rw [er,List.slice,List.drop_eq_getElem_cons hi,show j.val-i.val = 1 by omega];rfl
    obtain ⟨ys,hy,ey⟩ := singleton part ctx dst _ he (by omega) _ (hf _ (List.getElem_mem hi))
    have ef : ys.val = (xs.val.slice i.val j.val).map f := by rw [← er,he,ey];rfl
    refine ⟨j,back ys,?_,by omega,last,?_,?_⟩
    · dsimp only
      rw [call_once_loop.body_2,ite_eq_left (show i < xs.len from hi)]
      simp only [lift,bind_ok,hj,hend,hr,hw]
      change Std.bind (verify_chunk_2 part ctx dst) _ = _
      rw [hy,bind_ok]
    · rw [ew,List.length_setSlice!,hl]
    · rw [ew,ef]
      exact write_group xs.val f out.val i.val j.val (by omega) last hl hp

theorem portable_batch (xs : Slice Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) (f : Item → Bool)
    (hf : ctx.val.length ≤ 255 → ∀ x ∈ xs.val, verify_one_encoded x.1 x.2.1 x.2.2 ctx = ok (f x))
    (over : 255 < ctx.val.length → ∀ x, f x = false) :
    ∃ out, batch65 xs ctx init = ok out ∧ out.val = xs.val.map f := by
  have he : xs.len = init.len := UScalar.eq_of_val_eq hlen.symm
  unfold batch65 ml_dsa.verifying.VerifyingKeyMlDsa65.verify_encoded_batch verify_encoded_batch
  simp only [he,↓reduceIte,bind_ok]
  by_cases hc : 255 < ctx.val.length
  · rw [ite_eq_left (show ctx.len > 255#usize from hc)]
    obtain ⟨out,ho,_,eo⟩ := Sponge.success (core.slice.Slice.fill.spec
      { clone := Mono.MonoClone.clone } init false (by simp [Mono.MonoClone.clone]))
    refine ⟨out,ho,?_⟩
    rw [eo,Slice.length,hlen,show f = fun _ => false from funext (over hc)]
    simp
  · rw [ite_eq_right (show ¬ ctx.len > 255#usize from hc)]
    obtain ⟨out,ho,eo⟩ := groups xs ctx init hlen f (hf (by omega))
    refine ⟨out,?_,eo⟩
    simp only [new_portable,bind_ok,keccak.Keccak.with_backend,avx512_get,avx2_get,
      Bool.false_eq_true,↓reduceIte,call_once_2,
      typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]

theorem length_mismatch (xs : Slice Item) (ctx : Slice U8) (init : Slice Bool)
    (hlen : init.val.length ≠ xs.val.length) : batch65 xs ctx init = fail .panic := by
  have ne : xs.len ≠ init.len := fun h => hlen (congrArg UScalar.val h.symm)
  unfold batch65 ml_dsa.verifying.VerifyingKeyMlDsa65.verify_encoded_batch verify_encoded_batch
  simp only [ne,↓reduceIte,core.fmt.Arguments.from_str,Mono.assert_failed,bind_fail]
  erw [bind_ok,bind_fail]

end MlRelease.Batch
