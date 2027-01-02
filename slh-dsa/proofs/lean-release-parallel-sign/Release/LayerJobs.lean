import Release.High
import Release.TableJob
import Release.SelectTable
import Release.LayerClimb

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Path
open SlhSignRelease.Path.Xmss (treeAddr empty)
namespace SlhParallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

theorem copy_low (sk : Node) (pk : Bytes) (j : Usize) (t : U64) (i : U32) (v : Buf Node)
    (hv : v.val.map Split.bytes = Subtrees.low (Split.bytes sk) pk (base j t).top i.val) :
    ∃ (dst : Slice Node) (back : Slice Node → Auth), Mono.array_index_mut_range_to (empty 9#usize) ⟨v.len⟩ = ok (dst,back) ∧
      Mono.slice_copy_from_slice dst v.slice = ok v.slice ∧
      correct (place j t i) sk pk 5 (back v.slice) := by
  have len := congrArg List.length hv
  simp only [List.length_map,Subtrees.low,List.length_range] at len
  have le : v.len.val = 5 := len
  obtain ⟨dst,f,hd,ld,hf⟩ := front (empty 9#usize) v.len (by rw [le];decide)
  refine ⟨dst,f,hd,?_,?_⟩
  · rw [Mono.slice_copy_from_slice,core.slice.Slice.copy_from_slice,ite_eq_left]
    apply UScalar.eq_of_val_eq
    simp only [Slice.len,ld]
    rfl
  · have e := (hf v.slice rfl).1
    change (f v.slice).val.take v.len.val = v.val at e
    rw [le] at e
    rw [← e,Subtrees.low] at hv
    intro q hq hq'
    have he := congrArg (fun xs => xs[q]?) hv
    rw [List.getElem?_map,List.getElem?_take_of_lt hq,List.getElem?_eq_getElem (by simp;omega),
      List.getElem?_map,List.getElem?_eq_getElem (by simp [hq])] at he
    simp only [Option.map_some,Option.some.injEq,List.getElem_range] at he
    exact he

def LayerOK (s : Suite) (sk : Node) (pk : Bytes) (j : Usize) (t : U64) (i : U32)
    (xs : Outputs) :=
  ∀ it tail m, rest it = xs ++ tail →
    ∃ sig key it' addr next,
      collect_layer s it (treeAddr (base j t) 0#u32) i m = ok (.Ok (sig,key),it',addr) ∧
      rest it' = tail ∧ layer_root s addr i key sig = ok next ∧
      xmssBytes sig = xmssSign shake_128s (Split.bytes m) (Split.bytes sk) i.val pk (base j t).top ∧
      Split.bytes next = xmssPkFromSig shake_128s i.val (xmssBytes sig) (Split.bytes m) pk (base j t).top

theorem climb_addr (j : Usize) (t : U64) (l : U32) (x : Bytes) (i : Nat) (z pk : Bytes) :
    climb shake_128s x i i z 9 pk (Address.hashTree (treeAddr (base j t) l)) =
    climb shake_128s x i i z 9 pk ((base j t).top.setTypeAndClear TREE) := by
  simp [climb,Address.hashTree,treeAddr,base,Site.top,Ht.location,Adrs.setTypeAndClear,TREE]

theorem layer_jobs (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (i : U32) (hi : i.val < 512)
    (e : Enumeration) (v : Tasks) (hv : v.val.length + 34 ≤ 256) :
    ∃ u b w xs,
      alloc.vec.VecJobGlobal.push v (.XmssLowAuth j t i) = ok u ∧
      build_jobs_loop1_loop0 ⟨5#u32,9#u32⟩ u e j t i = ok (b,e.iter,e.count) ∧
      alloc.vec.VecJobGlobal.push b (.WotsTable j t i) = ok w ∧
      w.val.length ≤ v.val.length + 34 ∧ Writes (run_job s sk a) v w xs ∧ LayerOK s sk pk j t i xs := by
  obtain ⟨lo,hlo,elo⟩ := low_job s sk pk hs a j hj t i hi
  obtain ⟨u,hu,eu,ju⟩ := append_job (run_job s sk a) v (by omega) _ _ hlo
  obtain ⟨b,xs,hb,eb,jb,cb⟩ := high s sk pk hs a j hj t i hi e 4 5#u32 (by decide) rfl u (by omega)
  obtain ⟨g,key,hg,fg,eg⟩ := Chains.table_job s sk pk hs a j hj t i
  obtain ⟨w,hw,ew,jw⟩ := append_job (run_job s sk a) b (by omega) _ _ hg
  refine ⟨u,b,w,_,hu,hb,hw,by omega,ju.join (jb.join jw),?_⟩
  intro it tail m hit
  simp only [List.cons_append,List.nil_append,List.append_assoc] at hit
  obtain ⟨it1,h1,e1⟩ := pop it _ _ hit
  obtain ⟨dst,f,hd,hc,ef⟩ := copy_low sk pk j t i lo elo
  obtain ⟨it2,l,auth,h2,e2,ea⟩ := cb it1 (.WotsTable g key :: tail) 0#u32 _ e1 ef
  obtain ⟨it3,h3,e3⟩ := pop it2 _ _ e2
  obtain ⟨ws,hws,ews⟩ := Chains.select_job sk pk _ g fg m
  let sig : Ht.Layer := ⟨ws,auth⟩
  let addr := treeAddr (base j t) l
  obtain ⟨y,hy,ey⟩ := layer_climb s pk hs sig i addr key
  have auth_eq : auth.val.flatMap Split.bytes =
      xmssAuth shake_128s (Split.bytes sk) i.val pk (base j t).top :=
    Fors.flat auth Split.bytes (expected (place j t i) sk pk) (fun q hq => ea q hq hq)
  rw [Ht.wots_view] at ews eg
  have es : xmssBytes sig =
      xmssSign shake_128s (Split.bytes m) (Split.bytes sk) i.val pk (base j t).top :=
    congrArg₂ List.append ews auth_eq
  refine ⟨sig,key,it3,addr,y,?_,e3,hy,es,?_⟩
  · have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Auth) = ok (empty 9#usize) := by
      simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,empty]
    rw [collect_layer,h1,bind_pair];dsimp only
    erw [init,bind_ok,alloc.vec.VecArrayU816Global.len,bind_ok,hd,bind_pair,
      alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref_2,bind_ok,hc,bind_ok,complete_auth_path,
      Mono.range_into_iter,bind_ok,XMSS_JOB_HEIGHT,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,h2,bind_ok]
    simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    erw [h3,bind_pair];dsimp only
    erw [hws,bind_ok,SlhSignRelease.Batch.ha_clone_u8,bind_ok]
  · let site : Plan.Site := ⟨(UScalar.cast .U32 j).val,t.val,i.val⟩
    have e := congrArg Prod.snd (Plan.consume_eq (Split.bytes sk) pk site [] (Split.bytes m))
    simp only [Plan.consume, Plan.prepare, Subtrees.assemble_eq, Table.compress_eq] at e
    rw [es]

    change Split.bytes y = climb _ _ _ _ (auth.val.flatMap Split.bytes) _ _ _ at ey
    rw [auth_eq,eg] at ey
    apply ey.trans
    unfold addr
    rw [climb_addr j t l]
    exact e

end SlhParallel
