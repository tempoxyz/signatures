import Release.BoundedLoop
import Release.Seeds

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.sampling ml_dsa.crypto module_lattice.algebra
namespace MlRelease.Bounded
open Wire DecodeStrict Sponge Rejection
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

def nonceBytes (r : U16) := bytes (core.num.U16.to_le_bytes r).to_slice

private theorem seed (rho : Slice U8) (r : U16) :
    ∃ v w t, ShakeState.Insts.CoreDefaultDefault.default = ok v ∧
      ShakeStateShake136.absorb v rho = ok w ∧
      ShakeStateShake136.absorb w (core.num.U16.to_le_bytes r).to_slice = ok (.Absorbing t) ∧
      t.cursor.pos.val < 136 ∧ cursorState t = absorb 136 (bytes rho ++ nonceBytes r) := by
  obtain ⟨v,hv,ev⟩ := initial
  have h : v.cursor.pos.val = 0 := congrArg Prod.snd ev
  obtain ⟨w,hw,lw,ew⟩ := update_refines v rho (by omega)
  obtain ⟨t,ht,lt,et⟩ := update_refines w (core.num.U16.to_le_bytes r).to_slice lw
  refine ⟨.Absorbing v,.Absorbing w,t,?_,?_,?_,lt,?_⟩
  · rw [ShakeState.Insts.CoreDefaultDefault.default,hv,bind_ok]
  · rw [ShakeStateShake136.absorb,hw,bind_ok]
  · rw [ShakeStateShake136.absorb,ht,bind_ok]
  · rw [et,ew,ev,absorb,List.foldl_append]; rfl

private theorem initial_read (t : shake.Shake) (hl : t.cursor.pos.val < 136)
    (msg : Bytes) (ht : cursorState t = absorb 136 msg) {sz : Usize} (buf : Array U8 sz) (n : Nat) (hn : sz.val = 136*(n+1)) :
    ∃ r out, ShakeStateShake136.squeeze (.Absorbing t) buf.to_slice =
        ok (.Squeezing r,id,out) ∧ r.cursor.pos.val = 0 ∧
      (XofState.initShake256 msg).takeBytes (136*(n+1)) = (bytes out,stream r.state r.cursor) := by
  obtain ⟨mid,hp,he⟩ := pad_permute t hl
  rw [keccak_soft_refines] at he
  have es := congrArg state (Result.ok_injective he)
  rw [state_words,state_words] at es
  change keccakF1600 (state mid.state) = finalize 136 31 (cursorState t) at es
  obtain ⟨r,out,hr,lr,er⟩ := aligned_read mid.state mid.keccak buf.to_slice
  rw [Array.val_to_slice,Array.property,hn,take_fresh _ _ (by omega),es,ht] at er
  have e : (XofState.initShake256 msg).takeBytes (136*(n+1)) = (bytes out,stream r.state r.cursor) := er
  have bound : ((XofState.initShake256 msg).takeBytes (136*(n+1))).2.pos = 136 :=
    take_blocks (finalize 136 31 (absorb 136 msg)) n
  rw [e] at bound
  change (if r.cursor.pos.val = 0 then 136 else r.cursor.pos.val) = 136 at bound
  refine ⟨r,out,?_,by split at bound <;> omega,e⟩
  rw [ShakeStateShake136.squeeze,Matrix.clone_state,bind_ok,
    shake.Shake.Insts.DigestExtendableOutput.finalize_xof,hp,bind_ok,
    sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default,bind_ok,bind_ok,
    hr,bind_ok];rfl

private theorem consume {size : Usize} (buf : Array U8 size) (out : Slice U8)
    (x y : XofState) (k : Nat) (hk : size.val = k)
    (he : x.takeBytes k = (bytes out,y))
    (a : Polynomial) (n : Usize) (hn : n.val ≤ 256) :
    ∃ j b, rej_bounded_coeffs a n (Array.from_slice buf out).to_slice .Four = ok (j,b) ∧
      j.val ≤ 256 ∧ ∀ fuel, rejBoundedPolyLoop 4 (fuel+k) x (accepted a n) =
        rejBoundedPolyLoop 4 fuel y (accepted b j) := by
  have ol : out.val.length = size.val := by
    have e := take_length x k
    rw [he] at e
    simpa [bytes,hk] using e
  obtain ⟨j,b,hb,hj,eb⟩ := coeffs_refines a n hn (Array.from_slice buf out).to_slice x k
    (by rw [Array.val_to_slice,Array.property,hk])
    (by rw [he,bytes,Array.val_to_slice,Array.from_slice_val _ _ ol];rfl)
  rw [he] at eb
  exact ⟨j,b,hb,hj,eb⟩

private theorem remainder (fuel : Nat) (r : shake.ShakeReader)
    (hr : r.cursor.pos.val < 136)
    (a : Polynomial) (n : Usize) (hn : n.val ≤ 256) (tmp : Array U8 1#usize)
    (p : Spec.Ntt.Poly) (he : rejBoundedPolyLoop 4 fuel (stream r.state r.cursor) (accepted a n) = some p) :
    ∃ out, rej_bounded_poly_loop .Four (.Squeezing r) a n tmp = ok out ∧ residues out = p := by
  induction fuel generalizing r a n tmp
  all_goals
    by_cases h : n.val = 256
    · rw [rejBoundedPolyLoop,ite_eq_left ((accepted_size _ _ hn).trans h),Option.some.injEq] at he
      refine ⟨a,?_,?_⟩
      · unfold rej_bounded_poly_loop
        rw [loop.eq_1]; simp [rej_bounded_poly_loop.body,show ¬ n < 256#usize by scalar_tac]
      · rw [← he,accepted,h,List.take_of_length_le (by simp)]; rfl
  · rw [rejBoundedPolyLoop,accepted_size a n hn,ite_eq_right h] at he
    cases he
  · rename_i fuel ih
    obtain ⟨r',out,hread,lr,er⟩ := read_one r tmp.to_slice (by simp) hr
    obtain ⟨j,b,hb,hj,eb⟩ := consume tmp out _ _ 1 rfl er a n hn
    rw [eb] at he
    obtain ⟨res,hres,eres⟩ := ih r' lr b j hj (Array.from_slice tmp out) he
    have hs : rej_bounded_poly_loop.body .Four (.Squeezing r) a n tmp =
        ok (.cont (.Squeezing r',b,j,Array.from_slice tmp out)) := by
      rw [rej_bounded_poly_loop.body,ite_eq_left (show n < 256#usize by scalar_tac)]
      simp [lift,Array.to_slice_mut,ShakeStateShake136.squeeze,Mono.identity_mut,hread,hb]
    refine ⟨res,?_,eres⟩
    unfold rej_bounded_poly_loop at hres ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hres

private theorem poly (rho : Slice U8) (r : U16) (fuel : Nat) (p : Spec.Ntt.Poly)
    (h : rejBoundedPolyLoop 4 (fuel+272)
      (XofState.initShake256 (bytes rho ++ nonceBytes r)) #[] = some p) :
    ∃ out, rej_bounded_poly rho .Four r = ok out ∧ residues out = p := by
  obtain ⟨u,v,t,hu,hv,ht,lt,et⟩ := seed rho r
  let buf := Array.repeat 272#usize 0#u8
  let a : Polynomial := Array.repeat 256#usize 0#u32
  have ha : Polynomial.Insts.CoreDefaultDefault.default = ok a := by
    simp [Polynomial.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,Elem,a]
  obtain ⟨reader,out,hs,ep,es⟩ := initial_read t lt _ et buf 1 rfl
  obtain ⟨j,b,hb,hj,eb⟩ := consume buf out (XofState.initShake256 (bytes rho ++ nonceBytes r))
    (stream reader.state reader.cursor) 272 rfl es a 0#usize (by decide)
  have hz : accepted a 0#usize = #[] := by simp [accepted]
  rw [hz] at eb
  rw [eb] at h
  obtain ⟨result,hr,er⟩ := remainder fuel reader (by omega) b j hj
    (Array.repeat 1#usize 0#u8) p h
  refine ⟨result,?_,er⟩
  unfold rej_bounded_poly
  simp only [lift,bind_ok]
  apply bind_step hu
  apply bind_step hv
  apply bind_step ht
  apply bind_step ha
  apply bind_step hs
  simp [Mono.identity_mut]
  apply bind_step hb
  exact hr

def Small (v : Nat) : Prop := v < 8380417 ∧ -4 ≤ centeredModQ v ∧ centeredModQ v ≤ 4

private theorem push_small (a : Spec.Ntt.Poly) (n : Nat) (ha : ∀ v ∈ a, Small v) :
    ∀ v ∈ push a n, Small v := by
  unfold push
  by_cases h : n < 9
  · rw [show coeffFromHalfByte n 4 = some (4 - (n : Int)) by simp [coeffFromHalfByte,h]]
    intro v hv
    rcases _root_.Array.mem_push.mp hv with hv|rfl
    · exact ha _ hv
    · simp only [Small,centeredModQ,intToModQ,Spec.Ntt.q];omega
  · simpa [coeffFromHalfByte,h] using ha

private theorem small (fuel : Nat) (x : XofState) (a p : Spec.Ntt.Poly)
    (ha : ∀ v ∈ a, Small v) (he : rejBoundedPolyLoop 4 fuel x a = some p) :
    ∀ v ∈ p, Small v := by
  induction fuel generalizing x a with
  | zero =>
    rw [rejBoundedPolyLoop] at he
    split at he
    · exact Option.some.inj he ▸ ha
    · cases he
  | succ n ih =>
    by_cases h : a.size = 256
    · rw [rejBoundedPolyLoop,ite_eq_left h] at he
      exact Option.some.inj he ▸ ha
    rw [rejBoundedPolyLoop,ite_eq_right h] at he
    change rejBoundedPolyLoop 4 n x.nextByte.2 (draw a x.nextByte.1) = some p at he
    apply ih _ _ _ he
    unfold draw
    dsimp only
    split
    · exact push_small _ _ (push_small _ _ ha)
    · exact push_small _ _ ha

/-- Algorithm 31: a two-block read followed, if necessary, by byte-at-a-time refills. -/
theorem rej_bounded_poly_refines (rho : Slice U8) (r : U16) (p : Spec.Ntt.Poly)
    (h : rejBoundedPoly (bytes rho ++ nonceBytes r) 4 = some p) :
    ∃ out, rej_bounded_poly rho .Four r = ok out ∧ canonicalPoly out ∧ residues out = p ∧
      ∀ v ∈ p, Small v := by
  obtain ⟨out,ho,eo⟩ := poly rho r 65264 p h
  unfold rejBoundedPoly at h
  have hc := small _ _ _ _ (by simp) h
  refine ⟨out,ho,?_,eo,hc⟩
  intro v hv
  apply (hc v.val _).1
  rw [← eo,residues,List.mem_toArray]
  exact List.mem_map.mpr ⟨v,hv,rfl⟩

end MlRelease.Bounded
