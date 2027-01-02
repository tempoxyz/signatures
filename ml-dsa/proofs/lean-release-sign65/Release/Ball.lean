import Release.BallLoop

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.sampling module_lattice.algebra
namespace MlRelease65.Ball
open Sponge Wire DecodeStrict
set_option maxHeartbeats 370000
set_option maxRecDepth 4000

private theorem take_prefix (a : State) (n p len : Nat) (hl : n ≤ len) (hp : p+len ≤ 136) :
    XofState.takeBytes ⟨136,a,p⟩ n = ((squeeze 136 a p len).take n, ⟨136,a,p+n⟩) := by
  induction n generalizing p len with
  | zero => simp [XofState.takeBytes]
  | succ n ih =>
    cases len with
    | zero => omega
    | succ l =>
      simp only [XofState.takeBytes,XofState.nextByte,squeeze,ite_eq_right (by omega : p ≠ 136),
        ih (p+1) l (by omega) (by omega),List.take_succ_cons, show p+1+n = p+(n+1) by omega]

private def signs (bs : Bytes) : Nat :=
  (List.range 8).foldl (fun acc k => acc + bs[k]!.toNat * 2^(8*k)) 0

private abbrev atPos (b : Block) (j : Nat) (h : j < 136) : U8 :=
  b.val[j]'(by simp; omega)

private def loadSigns (b : Block) := core.num.U64.from_le_bytes (Array.make 8#usize
  [atPos b 0 (by decide),atPos b 1 (by decide),atPos b 2 (by decide),atPos b 3 (by decide),
   atPos b 4 (by decide),atPos b 5 (by decide),atPos b 6 (by decide),atPos b 7 (by decide)])

private theorem sum8 (f : Nat → Nat) :
    (List.range 8).foldl (fun a k => a + f k) 0 =
      0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons,List.foldl_nil]

private theorem signs_val (b : Block) :
    (loadSigns b).val = signs ((wire b).take 8) := by
  have e (j : Nat) (hj : j < 8) :
      ((wire b).take 8)[j]!.toNat = (atPos b j (by omega)).val := by
    rw [getElem!_pos _ _ (by simp [wire,hj]),List.getElem_take]
    simp only [wire,List.getElem_map]; rfl
  rw [loadSigns,u64_from_le_bytes_val,Array.make_val,signs]
  conv_lhs => simp only [leBytesNat]
  rw [sum8 (fun j => ((wire b).take 8)[j]!.toNat * 2^(8*j))]
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),
    e 4 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide)]
  omega

private def empty : Polynomial := Array.repeat 256#usize 0#u32

private theorem init_zero : Polynomial.Insts.CoreDefaultDefault.default = ok empty ∧
    canonicalPoly empty ∧ residues empty = Spec.Ntt.zeroPoly := by
  refine ⟨?_,?_,?_⟩
  · simp [Polynomial.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,Elem,empty]
  · intro x hx
    have e : x = 0#u32 := by simpa [empty] using hx
    rw [e]; decide
  · simp [residues,empty,Spec.Ntt.zeroPoly,Spec.Ntt.n]; rfl

private theorem start (rho : Slice U8) :
    ∃ (r : shake.ShakeReader) (b : Block),
      sample_in_ball rho 49#usize =
        sample_in_ball_into_zeroed_loop0 ⟨207#usize,256#usize⟩ empty r b (loadSigns b) 8#usize ∧
      let bs := (XofState.initShake256 (bytes rho)).takeBytes 8
      Matches r b 8#usize bs.2 ∧ (loadSigns b).val = signs bs.1 := by
  obtain ⟨s,hs,es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t,ht,lt,et⟩ := update_refines s rho (by omega)
  obtain ⟨mid,hp,he⟩ := pad_permute t lt
  rw [keccak_soft_refines] at he
  have eq := congrArg state (Result.ok_injective he)
  rw [state_words,state_words] at eq
  let a := keccakF1600 (state mid.state)
  have ea : a = finalize 136 31 (absorb 136 (bytes rho)) := by
    change a = finalize 136 31 (cursorState t) at eq
    rw [eq,et,es]; rfl
  let buf := Array.repeat 136#usize 0#u8
  obtain ⟨out,hr,ho⟩ := read_block mid.state mid.keccak buf
  let r : shake.ShakeReader := ⟨words a,⟨0#u8⟩,mid.keccak⟩
  let b := Array.from_slice buf out
  have hb : wire b = squeeze 136 a 0 136 := ho
  refine ⟨r,b,?_,?_⟩
  · rw [sample_in_ball,init_zero.1,bind_ok,sample_in_ball_into_zeroed,hs,bind_ok,ht,bind_ok,
      shake.Shake.Insts.DigestExtendableOutput.finalize_xof,hp,bind_ok,
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default,bind_ok,bind_ok]
    simp only [lift,Array.to_slice_mut,bind_ok]
    apply bind_step hr
    apply bind_step (array_index_ok b 0#usize (by decide))
    apply bind_step (array_index_ok b 1#usize (by decide))
    apply bind_step (array_index_ok b 2#usize (by decide))
    apply bind_step (array_index_ok b 3#usize (by decide))
    apply bind_step (array_index_ok b 4#usize (by decide))
    apply bind_step (array_index_ok b 5#usize (by decide))
    apply bind_step (array_index_ok b 6#usize (by decide))
    apply bind_step (array_index_ok b 7#usize (by decide))
    have sub : Usize.wrapping_sub 256#usize 49#usize = 207#usize := by
      apply UScalar.eq_of_val_eq
      exact wrapping_sub_val 256#usize 49#usize (by decide)
    rw [sub, Mono.range_into_iter,bind_ok]; rfl
  · have e : XofState.initShake256 (bytes rho) = ⟨136,a,0⟩ := by rw [ea]; rfl
    rw [e,take_prefix a 8 0 136 (by decide) (by decide)]
    refine ⟨⟨rfl,by decide,?_,?_⟩,?_⟩
    · dsimp only [r]; rw [state_words]; rfl
    · dsimp only [r]; rw [state_words,hb]
    · rw [signs_val,hb]

private theorem result_of_some (rho : Bytes) (c : Spec.Ntt.Poly)
    (h : sampleInBall rho mlDsa65.tau = some c) :
    let bs := (XofState.initShake256 rho).takeBytes 8
    ∃ z, (List.range' 0 49).foldl (Ball.step defaultSampleFuel)
      (some (Spec.Ntt.zeroPoly, signs bs.1,bs.2)) = some z ∧ z.1 = c := by
  let bs := (XofState.initShake256 rho).takeBytes 8
  let v := (List.range 49).foldl (Ball.step defaultSampleFuel)
    (some (Spec.Ntt.zeroPoly, signs bs.1,bs.2))
  change (match v with | none => none | some (p,_,_) => some p) = some c at h
  rw [← List.range_eq_range']
  cases he : v with
  | none => rw [he] at h; cases h
  | some z =>
    rw [he] at h
    exact ⟨z,he,Option.some.inj h⟩

/-- For every seed on which Algorithm 29 yields a polynomial, the actual
scalar sampler terminates with precisely those coefficients. -/
theorem sample_in_ball_refines (rho : Slice U8) (c : Spec.Ntt.Poly)
    (h : sampleInBall (bytes rho) mlDsa65.tau = some c) :
    ∃ out, sample_in_ball rho ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU = ok out ∧
      canonicalPoly out ∧ residues out = c := by
  obtain ⟨r,b,he,hm,es⟩ := start rho
  obtain ⟨z,hz,ez⟩ := result_of_some _ _ h
  obtain ⟨out,ho,hc,eo⟩ := loop_refines defaultSampleFuel 49 0 rfl 207#usize rfl
    empty init_zero.2.1 r b (loadSigns b) 8#usize _ hm z (by rw [es,init_zero.2.2]; exact hz)
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU
  exact ⟨out,he.trans ho,hc,eo.trans ez⟩

end MlRelease65.Ball
