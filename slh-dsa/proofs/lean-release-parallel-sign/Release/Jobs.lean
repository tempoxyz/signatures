import Release.LayerStream
import Release.Entry
import Release.Hypertree

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge
namespace SlhParallel
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

/-- All jobs succeed, their indexed outputs are consumed in order, and
    both parts of the returned signature have the FIPS byte layout. -/
theorem finish_refines (k : Key) (s : Suite) (hs : Prepared s (secret k).pkSeed)
    (r : Node) (md : Digest) (t : U64) (i : U32) (hi : i.val < 512) :
    ∃ sig, finish k s r md t i = ok (.Ok sig) ∧
      signatureBytes sig = Split.bytes r ++ specSuffix k (Split.bytes md) t.val i.val := by
  let a := forsStart t i
  let sk := k.sk_seed
  let pk := (secret k).pkSeed
  obtain ⟨c,hc,ec⟩ := coordinates t i
  have lc : c.slice.val.length = 7 := by change c.val.length = 7;rw [ec,location_count]
  obtain ⟨ds,hds,eds⟩ := Digits.fors_digits md.to_slice (by simp)
  let digs := base2b (Split.bytes md) 12 14
  simp only [Wire.bytes,Array.val_to_slice] at eds
  change ds.val.map UScalar.val = digs at eds
  have eq (j : Nat) (hj : j < 14) : digs[j]! = (Fors.get ds j hj).val := by
    rw [← eds,List.getElem!_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem (by simp;omega : j < ds.val.length)]; rfl
  have hd (j : Nat) (hj : j < 14) : (Fors.get ds j hj).val < 4096 := by
    apply Fors.base2b_lt (Split.bytes md) 12 14
    change _ ∈ digs
    rw [← eds]
    exact List.mem_map_of_mem (List.getElem_mem _)
  let start := Aeneas.Std.alloc.vec.Vec.new Job
  obtain ⟨u,xs,hu,eu,ju,cu⟩ := forest_stream s sk pk hs a rfl ds hd 14 0#u32 0#usize
    rfl rfl start rfl
  obtain ⟨w,ys,hw,jw,cw⟩ := layers s sk pk hs a c.slice lc 7 0#usize rfl t i hi
    (by rw [show (0#usize).val = 0 by rfl,List.drop_zero];exact ec) u (by omega)
  have build : build_jobs md c.slice = ok w := by
    rw [build_jobs,Mono.ha_as_slice,bind_ok,hds,bind_ok,alloc.vec.VecJobGlobal.new,bind_ok,
      Mono.range_into_iter,bind_ok,typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.U32]
    erw [hu,bind_ok,core.slice.Slice.iter,bind_ok,Mono.iter_enumerate,bind_ok,Mono.identity,bind_ok,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32]
    exact hw
  obtain ⟨jobs,ejobs,eqs⟩ := ju.join jw
  have ev : w.slice.val = jobs := ejobs
  rw [← ev] at eqs
  obtain ⟨out,ho,eo⟩ := Indexed.collect_slots _ w.slice _ eqs
  let it : Cursor := ⟨out.slice,0⟩
  have er : rest it = xs ++ ys := by rw [rest,List.drop_zero];exact eo
  let blank : Fors.Row := ⟨Array.repeat 16#usize 0#u8,Array.repeat 12#usize (Array.repeat 16#usize 0#u8)⟩
  let init := Array.repeat 14#usize blank
  have init_eq : slh_dsa.fors.ForsSignature.Insts.CoreDefaultDefault.default = ok init := by
    simp [slh_dsa.fors.ForsSignature.Insts.CoreDefaultDefault.default,
      slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,init,blank]
  obtain ⟨fs,it',hf,ef,pf⟩ := cu it ys init er (fun _ _ h => by simp at h)
  have cf : collect_fors it = ok (.Ok fs,it') := by
    rw [collect_fors, init_eq,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_12.Insts.TypenumMarker_traitsUnsigned.USIZE]
    exact hf
  have f_eq : forsBytes fs = forsSign shake_128s (Split.bytes md) (Split.bytes sk) pk (Address.tree a) := by
    apply Fors.flat fs Fors.encoded (fun j => Fors.target sk pk a j digs[j]!)
    intro j hj
    rw [eq j hj];exact pf j hj hj
  have ea : Address.tree a = ⟨0,t.val,FORS_TREE,i.val,0,0⟩ := by
    simp [Address.tree,a,forsStart,FORS_TREE]
  rw [ea] at f_eq
  obtain ⟨root,hp,ep⟩ := fors_pk_from_sig_refines s pk hs fs md t i
  obtain ⟨ht,last,hh,eh⟩ := cw it' Ht.blank root root ef (fun _ => rfl)
  have assm : assemble_hypertree s it' c.slice root = ok (.Ok ht,last) := by
    rw [assemble_hypertree,Ht.blank_init,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE]
    exact hh
  refine ⟨⟨r,fs,ht⟩,?_,?_⟩
  · rw [finish,hc,bind_ok,build,bind_ok]
    erw [ho,bind_ok,core.slice.Slice.iter,bind_ok,cf,bind_pair,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok];dsimp only
    erw [hp,bind_ok,assm,bind_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  · have ht_eq : htBytes ht = htSign shake_128s (Split.bytes root) (Split.bytes sk) pk t.val i.val := by
      simp only [remainingBytes,show (0#usize).val = 0 by rfl,Nat.zero_add,Ht.written,
        List.take_zero,List.flatMap_nil] at eh
      exact eh
    change Split.bytes r ++ forsBytes fs ++ htBytes ht = _
    rw [List.append_assoc,ht_eq,ep,f_eq]
    rfl

end SlhParallel
