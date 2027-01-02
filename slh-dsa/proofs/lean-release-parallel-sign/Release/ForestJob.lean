import Release.ForsSign
import Release.Worker

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Fors
namespace SlhParallel
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem forest_path (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (i : U32) (hi : i.val < 14)
    (d : U16) (hd : d.val < 4096) (start : Array Node 12#usize) :
    ∃ out, run_job_loop0 ⟨0#u32,12#u32⟩ s sk a i d start = ok out ∧
      out.val.flatMap Split.bytes = forsAuth shake_128s (Split.bytes sk) i.val d.val pk
        (Address.tree a) := by
  let inv (n : Nat) (v : Array Node 12#usize) :=
    ∀ j, j < n → ∀ hj : j < 12, Split.bytes (get v j hj) = expected sk pk a i.val d.val j
  have go (n : Nat) (j : U32) (v : Array Node 12#usize) (hj : j.val+n = 12) (hv : inv j.val v) :
      ∃ out, run_job_loop0 ⟨j,12#u32⟩ s sk a i d v = ok out ∧ inv 12 out := by
    induction n generalizing j v with
    | zero =>
      refine ⟨v,?_,by rw [Nat.add_zero] at hj; rw [← hj]; exact hv⟩
      unfold run_job_loop0
      rw [loop.eq_1]; dsimp only
      rw [run_job_loop0.body, Mono.range_next_u32,
        ite_eq_right (show ¬j < 12#u32 by change ¬j.val < 12;omega), bind_pair, bind_ok]
    | succ n ih =>
      have lt : j.val < 12 := by omega
      obtain ⟨k,hk,ek,_⟩ := range32 j 12#u32 lt
      let q := U16.wrapping_shr d j ^^^ 1#u16
      let node := U32.wrapping_add (U32.wrapping_shl i (U32.wrapping_sub 12#u32 j))
        (core.convert.num.FromU32U16.from q)
      have en : node.val = i.val * 2^(12-j.val) + sibling (d.val / 2^j.val) :=
        (parent_index i hi d hd j lt).1
      obtain ⟨x,hx,ex⟩ := fors_node_refines_fips205 s sk pk hs a ha node j (by omega)
        (parent_index i hi d hd j lt).2
      rw [en] at ex
      let w := v.set (UScalar.cast .Usize j) x
      have hw : inv k.val w := by
        intro u hu hu'
        unfold w
        rw [Fors.get_set]
        split
        · subst u;exact ex
        · exact hv u (by omega) hu'
      obtain ⟨out,ho,eo⟩ := ih k w (by omega) hw
      refine ⟨out,?_,eo⟩
      unfold run_job_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only
      rw [run_job_loop0.body,hk,bind_pair]
      unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
      simp only [lift,bind_ok]
      erw [hx,bind_ok,edit v j lt,bind_pair,bind_ok]
      exact ho
  obtain ⟨out,ho,eo⟩ := go 12 0#u32 start rfl (fun _ h => by simp at h)
  exact ⟨out,ho,flat _ _ (expected sk pk a i.val d.val) (fun k hk => eo k hk hk)⟩

theorem forest_job (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (a : Tree) (ha : a.layer_adrs.val = 0#u32) (i : U32) (hi : i.val < 14)
    (d : U16) (hd : d.val < 4096) :
    ∃ mt, run_job s sk a (.ForsTree i d) = ok (.ForsTree mt) ∧
      encoded mt = target sk pk a i.val d.val := by
  let v := U32.wrapping_shl i 12#u32
  let u := core.convert.num.FromU32U16.from d
  have ev : v.val = i.val * 4096 := by
    change (i.bv <<< 12).toNat = _
    rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by change i.val * 4096 < 2^32;omega)]
  have eu : u.val = d.val := core.convert.num.FromU32U16.from_val_eq _
  have en : (U32.wrapping_add v u).val = i.val*4096 + d.val := by
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac),ev,eu]
  obtain ⟨x,hx,ex⟩ := fors_sk_gen_refines s sk pk hs a ha (U32.wrapping_add v u)
  rw [en] at ex
  let blank : Row := ⟨Array.repeat 16#usize 0#u8,Array.repeat 12#usize (Array.repeat 16#usize 0#u8)⟩
  have init : slh_dsa.fors.ForsMTSig.Insts.CoreDefaultDefault.default = ok blank := by
    simp [slh_dsa.fors.ForsMTSig.Insts.CoreDefaultDefault.default,
      slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,blank]
  obtain ⟨p,hp,ep⟩ := forest_path s sk pk hs a ha i hi d hd blank.auth
  refine ⟨⟨x,p⟩,?_,congrArg₂ List.append ex ep⟩
  simp only [run_job,typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32,lift,bind_ok]
  erw [hx,bind_ok,init,bind_ok,Mono.range_into_iter,bind_ok,hp,bind_ok]

end SlhParallel
