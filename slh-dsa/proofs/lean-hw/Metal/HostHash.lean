import Metal.HostHashProgram
import Slhdsa.Proofs.ShakeHash

open Aeneas Aeneas.Std Result slhdsa
namespace MetalHostHash

theorem tree_fips (p : params.Params) (digest : Slice U8) (hv : (paramsS p).Valid)
    (h : digest.length=p.m.val) :
    digest_tree p digest ⦃ r => r.val=Spec.digestTree (paramsS p) (bytes digest.val) ∧ r.val<2^(p.h.val-p.hp.val) ⦄ :=
  by
  have hm := hv.m_eq
  simp only [paramsS_m] at hm
  unfold digest_tree
  step*
  · simp only [s_post1, i1_post]; omega
  have hm5 : i5.val = 2 ^ i3.val - 1 := by
    rw [i5_post, i4_post]
    exact max_shr_val _ i3_post2 i3_post3
  rw [and_mask_val _ _ _ hm5, i2_post, s_post]
  refine ⟨?_, ?_⟩
  · simp [Spec.digestTree, List.slice, i1_post, ← lo_post1, ← i_post1, i3_post1]
  · rw [← i3_post]; exact Nat.mod_lt _ (by positivity)

theorem leaf_fips (p : params.Params) (digest : Slice U8) (hv : (paramsS p).Valid)
    (h : digest.length=p.m.val) :
    digest_leaf p digest ⦃ r => r.val=Spec.digestLeaf (paramsS p) (bytes digest.val) ∧ r.val<2^p.hp.val ⦄ :=
  by
  have hm := hv.m_eq
  simp only [paramsS_m] at hm
  have hhp := hv.hp_le
  simp only [paramsS_hp] at hhp
  have hpow : 2 ^ p.hp.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp
  have hpos : 0 < 2 ^ p.hp.val := by positivity
  unfold digest_leaf
  step*
  · simp only [s_post1, i3_post]; omega
  have h5 : i5.val = 2 ^ p.hp.val := by
    rw [i5_post, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    simp [U64.size, U64.numBits]; omega
  have hm6 : i6.val = 2 ^ p.hp.val - 1 := by rw [i6_post, h5]
  have h7 : i7.val = i4.val % 2 ^ p.hp.val := by rw [i7_post]; exact and_mask_val _ _ _ hm6
  have h8 : i7.val < 2 ^ p.hp.val := by rw [h7]; exact Nat.mod_lt _ hpos
  have hc : (UScalar.cast .U32 i7).val = i7.val :=
    cast_val_of_le .U32 _ (by simp [U32.max, U32.numBits]; omega)
  refine ⟨?_, by rw [hc]; exact h8⟩
  rw [hc, h7, i4_post, s_post]
  simp [Spec.digestLeaf, List.slice, lo_post, i3_post, ← i_post1, ← i1_post1, ← i2_post1, h_div_d p hv]

theorem frame_fips (m ctx : Slice U8) (hc : ctx.length≤255) (room : m.length+257≤Usize.max) :
    with_context m ctx ⦃ out => bytes out.val=Spec.withContext (bytes m.val) (bytes ctx.val) ∧
      out.length=2+ctx.length+m.length ⦄ := by
  unfold with_context
  step as ⟨i,hi⟩
  step as ⟨j,hj⟩
  have hcv : (UScalar.cast .U8 ctx.len).val = ctx.length :=
    cast_val_of_le .U8 _ (by simp [U8.max, U8.numBits]; scalar_tac)
  step*
  · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]; scalar_tac
  · simp [mp1_post, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]; scalar_tac
  have l2 : mp2.length = 2 := by
    simp [alloc.vec.Vec.length, mp2_post, mp1_post, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  step with fors_extend_from_slice_spec as ⟨mp3,h3,l3⟩
  step with fors_extend_from_slice_spec as ⟨out,h4,l4⟩
  refine ⟨?_, by scalar_tac⟩
  simp [h4, h3, mp2_post, mp1_post, i5_post, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
    Spec.withContext, Spec.toByte, List.range, List.range.loop]
  apply BitVec.eq_of_toNat_eq
  have : (UScalar.cast .U8 ctx.len).bv.toNat = (UScalar.cast .U8 ctx.len).val := rfl
  simp [this, hcv]

theorem shake_randomizer {N : Usize} (k rnd : Array U8 N) (m : Slice U8)
    (room : m.length+2*N.val≤Usize.max) :
    shake_prf_msg k rnd m ⦃ out => bytes out.val=Spec.shake256 (bytes k.val++bytes rnd.val++bytes m.val) N.val ⦄ := by
  unfold shake_prf_msg
  step as ⟨i,hi⟩
  step as ⟨j,hj⟩
  simp only [lift,bind_ok,Array.to_slice_mut]
  step with fors_extend_from_slice_spec as ⟨x,hx,lx⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length] at * <;> omega
  step with fors_extend_from_slice_spec as ⟨y,hy,ly⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,lx] at * <;> omega
  step with fors_extend_from_slice_spec as ⟨z,hz,lz⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,ly,lx] at * <;> omega
  step with PlatformShake.Apple.shake256_fips as ⟨out,value⟩
  have size : out.val.length=N.val := by simpa using congrArg List.length value
  simp [Array.from_slice_val _ _ size,value,vec_deref_val,hz,hy,hx,bytes_append,alloc.vec.Vec.with_capacity]

theorem shake_digest {N : Usize} (p : params.Params) (r pk root : Array U8 N) (m : Slice U8)
    (room : m.length+3*N.val≤Usize.max) :
    shake_h_msg p r pk root m ⦃ out => bytes out.val=Spec.shake256 (bytes r.val++bytes pk.val++bytes root.val++bytes m.val) p.m.val ⦄ := by
  unfold shake_h_msg
  step as ⟨i,hi⟩
  step as ⟨j,hj⟩
  simp only [lift,bind_ok]
  step with fors_extend_from_slice_spec as ⟨a,ha,la⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length] at * <;> omega
  step with fors_extend_from_slice_spec as ⟨b,hb,lb⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,la] at * <;> omega
  step with fors_extend_from_slice_spec as ⟨c,hc,lc⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,lb,la] at * <;> omega
  step with fors_extend_from_slice_spec as ⟨d,hd,ld⟩
  · simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,lc,lb,la] at * <;> omega
  step as ⟨v,contents,len⟩
  simp only [alloc.vec.Vec.deref_mut,bind_ok,lift]
  step with PlatformShake.Apple.shake256_fips as ⟨o,value⟩
  change v.slice.length=p.m.val at len
  change bytes o.val=_
  simpa [vec_deref_val,hd,hc,hb,ha,bytes_append,alloc.vec.Vec.with_capacity,len] using value

end MetalHostHash
