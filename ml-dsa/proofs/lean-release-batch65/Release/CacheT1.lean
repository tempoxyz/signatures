import Release.Cache
import Release.VerifyRow

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra ml_dsa.verifying
open ml_dsa.verifying.PrecomputedValuesMlDsa65
open ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams
namespace MlRelease.Cache
open Wire DecodeStrict
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def Scaled (pk : PublicKey) (i : Nat) (v : Polynomial) : Prop :=
  ((v.val.map sh).map (·.val)).toArray = VerifyRow.scaled pk i

theorem decode (key : Array U8 1952#usize) (pk : PublicKey)
    (hp : decodePk mlDsa65 (wire key) = some pk)
    (enc : Array U8 1920#usize) (he : wire enc = (wire key).drop 32) :
    ∃ v, decode_t1 enc = ok v ∧ ∀ j hj, Scaled pk j (entry v j hj) := by
  have hl : (wire key).length = 1952 := by simp [wire]
  rw [decodePk, ite_eq_right (not_not.mpr (show (wire key).length = mlDsa65.pkBytes from hl))] at hp
  have hpk := (Option.some.inj hp).symm
  obtain ⟨d,hd⟩ : ∃ d, module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default = ok d := by
    simp [module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default, Mono.ha_default,
      Mono.MonoDefault.default,Polynomial,Elem]
  rw [decode_t1,hd,bind_ok,Mono.range_into_iter,bind_ok,
    typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE]
  apply rows d (fun i a => decode_t1_loop ⟨i,6#usize⟩ enc a) (fun j _ p => Scaled pk j p)
  · intro i ei a
    unfold decode_t1_loop
    rw [loop.eq_1];simp [decode_t1_loop.body,range_next_ge i 6#usize (by simp [ei])]
  · intro i k hi a hn _
    obtain ⟨lo,hlo,elo⟩ := wrapping_mul_ok 320#usize i (by scalar_tac)
    obtain ⟨endp,hend,eend⟩ := wrapping_add_ok lo 320#usize (by scalar_tac)
    change lo.val = 320 * i.val at elo
    change endp.val = lo.val + 320 at eend
    obtain ⟨s,hs,es⟩ := array_index_range_ok enc lo endp (by omega) (by change endp.val ≤ 1920;omega)
    have ev : bytes s = ((wire key).drop (32+320*i.val)).take 320 := by
      unfold wire at he
      rw [bytes,es,List.map_take,List.map_drop,he,List.drop_drop,show endp.val-lo.val = 320 by omega,elo];rfl
    obtain ⟨r,hr,er⟩ := unshifted_refines s (wire key) _ ev (by omega) (entry a i.val hi)
    refine ⟨r,?_,?_⟩
    · have step : decode_t1_loop.body enc ⟨i,6#usize⟩ a = ok (.cont (⟨k,6#usize⟩,a.set i r)) := by
        rw [decode_t1_loop.body,hn,Sponge.bind_pair]
        simp only [lift,bind_ok,hlo,hend,hs]
        apply bind_step (ha_index_mut_ok a i hi)
        simp only [Mono.identity_mut,bind_ok]
        apply bind_step hr;rfl
      unfold decode_t1_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
    · rw [hpk]
      simp only [Scaled,List.map_map,VerifyRow.scaled]
      rw [getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hi), _root_.Array.getElem_ofFn]
      exact er

def Ready (pk : PublicKey) (i : Nat) (p : NttPolynomial) : Prop :=
  canonicalPoly p ∧ residues p = Spec.Ntt.ntt (VerifyRow.scaled pk i)

theorem precompute_refines (pk : PublicKey) (v : module_lattice.algebra.Vector)
    (hv : ∀ j hj, Scaled pk j (entry v j hj)) (m : NttMatrix) (tr : Array U8 64#usize) :
    ∃ b, precompute v tr m = ok b ∧ b.A_hat = m ∧ b.tr = tr ∧
      ∀ j hj, Ready pk j (entry b.t1_2d_hat j hj) := by
  obtain ⟨d,hd⟩ : ∃ d, NttVector_1.Insts.CoreDefaultDefault.default = ok d := by
    simp [NttVector_1.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,
      NttPolynomial,Elem]
  have aux : ∃ out, precompute_loop ⟨0#usize,6#usize⟩ v d = ok out ∧
      ∀ j hj, Ready pk j (entry out j hj) := by
    apply rows d (fun i a => precompute_loop ⟨i,6#usize⟩ v a) (fun i _ p => Ready pk i p)
    · intro i ei a
      unfold precompute_loop
      rw [loop.eq_1];simp [precompute_loop.body,range_next_ge i 6#usize (by simp [ei])]
    · intro i k hi a hn _
      let p := entry v i.val hi
      obtain ⟨q,hq,eq⟩ := shift p
      have eqv : residues q = VerifyRow.scaled pk i.val := by rw [residues,eq];exact hv i.val hi
      have cq : canonicalPoly q := by
        intro x hx
        have hm : x.val ∈ residues q := by
          simp only [residues,List.mem_toArray];exact List.mem_map.mpr ⟨x,hx,rfl⟩
        rw [eqv,VerifyRow.scaled] at hm
        obtain ⟨y,_,hy⟩ := _root_.Array.mem_map.mp hm
        rw [← hy];exact Nat.mod_lt _ (by decide : 0 < Spec.Ntt.q)
      obtain ⟨r,hr,cr,er⟩ := forward_into_refines q (entry a i.val hi) cq
      refine ⟨r,?_,cr,by rw [er,eqv]⟩
      have step : precompute_loop.body ⟨i,6#usize⟩ v a = ok (.cont (⟨k,6#usize⟩,v,a.set i r)) := by
        rw [precompute_loop.body,hn,Sponge.bind_pair]; dsimp only
        apply bind_step (ha_index_ok v i hi)
        apply bind_step (clone_poly p)
        apply bind_step hq
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step hr; rfl
      unfold precompute_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  rw [precompute,hd,bind_ok,Mono.range_into_iter,bind_ok,
    typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE,ho,bind_ok]
  exact ⟨_,rfl,rfl,rfl,eo⟩

end MlRelease.Cache
