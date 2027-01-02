import Release.Stream128
import Release.Pointwise

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.sampling ml_dsa.crypto module_lattice.algebra
namespace MlRelease.Rejection
open Wire DecodeStrict Rate168
set_option maxHeartbeats 320000
set_option maxRecDepth 4000

private theorem clone_state (s : shake.Shake_1) :
    shake.Shake_1.Insts.CoreCloneClone.clone s = ok s := by
  have cl (l : List U64) : Mono.cloneListLen (fun x : U64 => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  have he : Mono.ha_clone s.state = ok s.state := by
    simp only [Mono.ha_clone,Mono.MonoClone.clone]
    rw [cl,bind_ok]
    congr 1
    apply (Array.eq_iff _ _).mpr; exact Array.from_val _ _
  rw [shake.Shake_1.Insts.CoreCloneClone.clone,he,bind_ok,
    sponge_cursor.SpongeCursor_1.Insts.CoreCloneClone.clone,lift,bind_ok,bind_ok,
    keccak.Keccak.Insts.CoreCloneClone.clone,bind_ok]

private theorem seed (rho : Slice U8) (r s : U8) :
    ∃ t, (do
        let v ← ShakeState_1.Insts.CoreDefaultDefault.default
        let w ← ShakeState_1Shake_1168.absorb v rho
        let y ← ShakeState_1Shake_1168.absorb w (Array.make 1#usize [s]).to_slice
        ShakeState_1Shake_1168.absorb y (Array.make 1#usize [r]).to_slice) = ok (.Absorbing t) ∧
      t.cursor.pos.val < 168 ∧ cursorState t = absorb 168 (bytes rho ++ [byte s,byte r]) := by
  obtain ⟨v,hv,ev⟩ := initial
  have h : v.cursor.pos.val = 0 := congrArg Prod.snd ev
  obtain ⟨w,hw,lw,ew⟩ := update_refines v rho (by omega)
  obtain ⟨y,hy,ly,ey⟩ := update_refines w (Array.make 1#usize [s]).to_slice lw
  obtain ⟨t,ht,lt,et⟩ := update_refines y (Array.make 1#usize [r]).to_slice ly
  refine ⟨t,?_,lt,?_⟩
  · simp only [ShakeState_1.Insts.CoreDefaultDefault.default,hv,bind_ok,
      ShakeState_1Shake_1168.absorb,hw,hy,ht]
  · rw [et,ey,ew,ev,absorb,List.foldl_append]
    simp only [bytes,Array.val_to_slice,Array.make_val,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil]

private theorem initial_read (t : shake.Shake_1) (hl : t.cursor.pos.val < 168)
    (msg : Bytes) (ht : cursorState t = absorb 168 msg) {sz : Usize} (buf : Array U8 sz) (n : Nat) (hn : sz.val = 168*(n+1)) :
    ∃ r out, ShakeState_1Shake_1168.squeeze (.Absorbing t) buf.to_slice =
        ok (.Squeezing r,id,out) ∧ r.cursor.pos.val = 0 ∧
      (XofState.initShake128 msg).takeBytes (168*(n+1)) = (bytes out,stream r.state r.cursor) := by
  obtain ⟨mid,hp,he⟩ := pad_permute128 t hl
  rw [keccak_soft_refines] at he
  have es := congrArg state (Result.ok_injective he)
  rw [state_words,state_words] at es
  change keccakF1600 (state mid.state) = finalize 168 31 (cursorState t) at es
  obtain ⟨r,out,hr,lr,er⟩ := aligned_read mid.state mid.keccak buf.to_slice
  rw [Array.val_to_slice,Array.property,hn,take_fresh _ _ (by omega),es,ht] at er
  have e : (XofState.initShake128 msg).takeBytes (168*(n+1)) = (bytes out,stream r.state r.cursor) := er
  have bound : ((XofState.initShake128 msg).takeBytes (168*(n+1))).2.pos = 168 :=
    take_blocks (finalize 168 31 (absorb 168 msg)) n
  rw [e] at bound
  change (if r.cursor.pos.val = 0 then 168 else r.cursor.pos.val) = 168 at bound
  refine ⟨r,out,?_,by split at bound <;> omega,e⟩
  rw [ShakeState_1Shake_1168.squeeze,clone_state,bind_ok,
    shake.Shake_1.Insts.DigestExtendableOutput.finalize_xof,hp,bind_ok,
    sponge_cursor.SpongeCursor_1.Insts.CoreDefaultDefault.default,bind_ok,bind_ok,
    hr,bind_ok];rfl

private theorem consume {size : Usize} (buf : Array U8 size) (out : Slice U8)
    (x y : XofState) (k : Nat) (hk : size.val = 3*k)
    (he : x.takeBytes (3*k) = (bytes out,y))
    (a : NttPolynomial) (n : Usize) (hn : n.val ≤ 256) :
    ∃ j b, rejection.rej_ntt_coeffs a n (Array.from_slice buf out).to_slice = ok (j,b) ∧
      j.val ≤ 256 ∧ ∀ fuel, rejNTTPolyLoop (fuel+k) x (accepted a n) =
        rejNTTPolyLoop fuel y (accepted b j) := by
  have ol : out.val.length = size.val := by
    have e := take_length x (3*k)
    rw [he] at e
    simpa [bytes,hk] using e
  obtain ⟨j,b,hb,hj,eb⟩ := coeffs_refines a n hn (Array.from_slice buf out).to_slice x k
    (by rw [Array.val_to_slice,Array.property,hk])
    (by rw [he,bytes,Array.val_to_slice,Array.from_slice_val _ _ ol];rfl)
  rw [he] at eb
  exact ⟨j,b,hb,hj,eb⟩

private theorem remainder (fuel : Nat) (r : shake.ShakeReader_1)
    (hr : r.cursor.pos.val < 168) (hm : r.cursor.pos.val % 3 = 0)
    (a : NttPolynomial) (n : Usize) (hn : n.val ≤ 256) (tmp : Array U8 3#usize)
    (p : Spec.Ntt.Poly) (he : rejNTTPolyLoop fuel (stream r.state r.cursor) (accepted a n) = some p) :
    ∃ out, rej_ntt_poly_loop (.Squeezing r) a n tmp = ok out ∧ residues out = p := by
  induction fuel generalizing r a n tmp
  all_goals
    by_cases h : n.val = 256
    · rw [rejNTTPolyLoop,ite_eq_left ((accepted_size _ _ hn).trans h),Option.some.injEq] at he
      refine ⟨a,?_,?_⟩
      · unfold rej_ntt_poly_loop
        rw [loop.eq_1]; simp [rej_ntt_poly_loop.body,show ¬ n < 256#usize by scalar_tac]
      · rw [← he,accepted,h,List.take_of_length_le (by simp)]; rfl
  · rw [rejNTTPolyLoop,accepted_size a n hn,ite_eq_right h] at he
    cases he
  · rename_i fuel ih
    obtain ⟨r',out,hread,lr,mr,er⟩ := read_three r tmp.to_slice (by simp) hr hm
    obtain ⟨j,b,hb,hj,eb⟩ := consume tmp out _ _ 1 rfl er a n hn
    rw [eb] at he
    obtain ⟨res,hres,eres⟩ := ih r' lr mr b j hj (Array.from_slice tmp out) he
    have hs : rej_ntt_poly_loop.body (.Squeezing r) a n tmp =
        ok (.cont (.Squeezing r',b,j,Array.from_slice tmp out)) := by
      rw [rej_ntt_poly_loop.body,ite_eq_left (show n < 256#usize by scalar_tac)]
      simp [lift,Array.to_slice_mut,ShakeState_1Shake_1168.squeeze,Mono.identity_mut,hread,hb]
    refine ⟨res,?_,eres⟩
    unfold rej_ntt_poly_loop at hres ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hres

private theorem poly (rho : Slice U8) (r s : U8) (fuel : Nat) (p : Spec.Ntt.Poly)
    (h : rejNTTPolyLoop (fuel+280)
      (XofState.initShake128 (bytes rho ++ [byte s,byte r])) #[] = some p) :
    ∃ out, rej_ntt_poly rho r s = ok out ∧ residues out = p := by
  obtain ⟨t,ht,lt,et⟩ := seed rho r s
  obtain ⟨u,hu,hu'⟩ := bind_eq_ok ht
  obtain ⟨v,hv,hv'⟩ := bind_eq_ok hu'
  obtain ⟨w,hw,hw'⟩ := bind_eq_ok hv'
  let buf := Array.repeat 840#usize 0#u8
  let a : NttPolynomial := Array.repeat 256#usize 0#u32
  have ha : NttPolynomial.Insts.CoreDefaultDefault.default = ok a := by
    simp [NttPolynomial.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,Elem,a]
  obtain ⟨reader,out,hs,ep,es⟩ := initial_read t lt _ et buf 4 rfl
  obtain ⟨j,b,hb,hj,eb⟩ := consume buf out (XofState.initShake128 (bytes rho ++ [byte s,byte r]))
    (stream reader.state reader.cursor) 280 rfl es a 0#usize (by decide)
  have hz : accepted a 0#usize = #[] := by simp [accepted]
  rw [hz] at eb
  rw [eb] at h
  obtain ⟨result,hr,er⟩ := remainder fuel reader (by omega) (by rw [ep]) b j hj
    (Array.repeat 3#usize 0#u8) p h
  refine ⟨result,?_,er⟩
  unfold rej_ntt_poly
  simp only [lift,bind_ok]
  apply bind_step hu
  apply bind_step hv
  apply bind_step hw
  apply bind_step hw'
  apply bind_step ha
  apply bind_step hs
  simp [Mono.identity_mut]
  apply bind_step hb
  exact hr

private theorem canonical (fuel : Nat) (x : XofState) (a p : Spec.Ntt.Poly)
    (ha : ∀ v ∈ a, v < Spec.Ntt.q) (he : rejNTTPolyLoop fuel x a = some p) :
    ∀ v ∈ p, v < Spec.Ntt.q := by
  induction fuel generalizing x a with
  | zero =>
    rw [rejNTTPolyLoop] at he
    split at he
    · exact Option.some.inj he ▸ ha
    · cases he
  | succ n ih =>
    rw [rejNTTPolyLoop] at he
    split at he
    · exact Option.some.inj he ▸ ha
    · dsimp only [coeffFromThreeBytes] at he
      split at he
      · rename_i h
        apply ih _ _ _ he
        intro v hv
        rcases _root_.Array.mem_push.mp hv with hv|rfl
        · exact ha v hv
        · split at h
          · rwa [← Option.some.inj h]
          · cases h
      · exact ih _ _ ha he

/-- Algorithm 30 with column byte before row byte. The first 280 draws
are processed in bulk; the continuation reads three bytes at a time. -/
theorem rej_ntt_poly_refines (rho : Slice U8) (r s : U8) (p : Spec.Ntt.Poly)
    (h : rejNTTPoly (bytes rho) r.val s.val = some p) :
    ∃ out, rej_ntt_poly rho r s = ok out ∧ canonicalPoly out ∧ residues out = p := by
  have byte_eq (b : U8) : UInt8.ofNat b.val = byte b := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (show b.val < 256 from b.hBounds)]; rfl
  rw [rejNTTPoly,byte_eq,byte_eq] at h
  obtain ⟨out,ho,eo⟩ := poly rho r s 65256 p h
  have hc := canonical _ _ _ _ (by simp) h
  refine ⟨out,ho,?_,eo⟩
  intro v hv
  apply hc v.val
  rw [← eo,residues,List.mem_toArray]
  exact List.mem_map.mpr ⟨v,hv,rfl⟩

end MlRelease.Rejection
