import Release.Shake
import Release.Arithmetic

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.crypto ml_dsa.MuBuilder
namespace MlRelease65.Signing
open Sponge Wire DecodeStrict
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

abbrev Seed := Array U8 32#usize
abbrev Long := Array U8 64#usize

private theorem mu_parts (xs : List (Slice U8)) (parts : Slice (Slice U8)) (i : Nat)
    (hi : parts.val.drop i = xs) (s : shake.Shake) (hs : s.cursor.pos.val < 136) :
    ∃ t : shake.Shake, internal_loop ⟨parts, i⟩ s = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = (xs.flatMap bytes).foldl (absorbByte 136) (cursorState s) := by
  induction xs generalizing i s with
  | nil =>
    refine ⟨s, ?_, hs, rfl⟩
    have done : internal_loop.body ⟨parts, i⟩ s = ok (.done s) := by
      rw [internal_loop.body, DecodeStrict.iter_nil _ _ hi, bind_ok]; rfl
    unfold internal_loop
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := DecodeStrict.iter_cons _ _ _ _ hi
    obtain ⟨u,hu,lu,eu⟩ := update_refines s x hs
    have step : internal_loop.body ⟨parts, i⟩ s = ok (.cont (⟨parts,i+1⟩,u)) := by
      rw [internal_loop.body, hn, bind_pair]
      simp only [hu, bind_ok]
    obtain ⟨t,he,lt,et⟩ := ih (i+1) ht u lu
    refine ⟨t, ?_, lt, ?_⟩
    · unfold internal_loop at he ⊢
      rw [loop.eq_1]; dsimp only; rw [step, bind_ok]; exact he
    · rw [et, eu, List.flatMap_cons, List.foldl_append]

/-- Algorithm 7 hashes the concatenation of all message parts, without
adding any context prefix inside the internal API. -/
theorem mu_refines (tr : Slice U8) (parts : Slice (Slice U8)) :
    ∃ mu, ml_dsa.MuBuilder.internal tr parts = ok mu ∧
      wire mu = shake256 (bytes tr ++ parts.val.flatMap bytes) 64 := by
  obtain ⟨s,hs,es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t,ht,lt,et⟩ := update_refines s tr (by omega)
  obtain ⟨u,hu,lu,eu⟩ := mu_parts parts.val parts 0 rfl t lt
  let buf := Array.repeat 64#usize 0#u8
  have init : (Mono.ha_default : Result Long) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 64#usize x)) = _
    rw [bind_ok]
  obtain ⟨reader,last,out,hf,hr,er⟩ := finalize_refines u buf.to_slice lu
  have ol : out.val.length = (64#usize).val := by
    simpa [bytes, squeeze_length] using congrArg List.length er
  refine ⟨Array.from_slice buf out,?_,?_⟩
  · simp only [ml_dsa.MuBuilder.internal,hs,ht,core.slice.Slice.iter,bind_ok,hu,init,hf,
      Mono.ha_as_mut_slice, Array.to_slice_mut]
    change Std.bind (shake.ShakeReader.Insts.DigestXofReader.read reader buf.to_slice) _ = _
    rw [hr,bind_ok]; rfl
  · rw [wire,Array.from_slice_val _ _ ol]
    change bytes out = _
    rw [er,eu,et,es]
    simp only [shake256,sponge,absorb,shake256Rate,shakeDomainSep,List.foldl_append,
      Array.val_to_slice,Array.property]
    rfl

theorem clone_state (s : shake.Shake) :
    shake.Shake.Insts.CoreCloneClone.clone s = ok s := by
  have cl (l : List U64) : Mono.cloneListLen (fun x : U64 => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  have he : Mono.ha_clone s.state = ok s.state := by
    simp only [Mono.ha_clone,Mono.MonoClone.clone]
    rw [cl,bind_ok]
    congr 1
    apply (Array.eq_iff _ _).mpr; exact Array.from_val _ _
  rw [shake.Shake.Insts.CoreCloneClone.clone,he,bind_ok,
    sponge_cursor.SpongeCursor.Insts.CoreCloneClone.clone,lift,bind_ok,bind_ok,
    keccak.Keccak.Insts.CoreCloneClone.clone,bind_ok]

private theorem read_fixed (s : shake.Shake) (hs : s.cursor.pos.val < 136)
    (msg : Bytes) (he : cursorState s = absorb 136 msg) (n : Usize) :
    ∃ a r, (do
      let v ← (Mono.ha_default : Result (Array U8 n))
      let (t,put) ← Mono.ha_as_mut_slice v
      let (next,back,out) ← ShakeStateShake136.squeeze (.Absorbing s) t
      ok (put out,back next)) = ok (a,r) ∧ wire a = shake256 msg n.val := by
  let buf := Array.repeat n 0#u8
  have init : (Mono.ha_default : Result (Array U8 n)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat n x)) = _
    rw [bind_ok]
  obtain ⟨reader,last,out,hf,hr,er⟩ := finalize_refines s buf.to_slice hs
  rw [Array.val_to_slice,Array.property] at er
  have ol : out.val.length = n.val := by
    simpa [bytes,squeeze_length] using congrArg List.length er
  have sq : ShakeStateShake136.squeeze (.Absorbing s) buf.to_slice = ok (.Squeezing last,id,out) := by
    rw [ShakeStateShake136.squeeze,clone_state,bind_ok,hf,bind_ok,hr,bind_ok]; rfl
  refine ⟨Array.from_slice buf out,.Squeezing last,?_,?_⟩
  · simp only [init,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut]
    apply bind_step sq; rfl
  · rw [wire,Array.from_slice_val _ _ ol]
    rw [he] at er; exact er

private theorem absorb_pair (a b : Slice U8) :
    ∃ v w t, ShakeState.Insts.CoreDefaultDefault.default = ok v ∧
      ShakeStateShake136.absorb v a = ok w ∧
      ShakeStateShake136.absorb w b = ok (.Absorbing t) ∧
      t.cursor.pos.val < 136 ∧ cursorState t = absorb 136 (bytes a ++ bytes b) := by
  obtain ⟨v,hv,ev⟩ := initial
  have h : v.cursor.pos.val = 0 := congrArg Prod.snd ev
  obtain ⟨w,hw,lw,ew⟩ := update_refines v a (by omega)
  obtain ⟨t,ht,lt,et⟩ := update_refines w b lw
  refine ⟨.Absorbing v,.Absorbing w,t,?_,?_,?_,lt,?_⟩
  · rw [ShakeState.Insts.CoreDefaultDefault.default,hv,bind_ok]
  · rw [ShakeStateShake136.absorb,hw,bind_ok]
  · rw [ShakeStateShake136.absorb,ht,bind_ok]
  · rw [et,ew,ev,absorb,List.foldl_append]

theorem rho_refines (key rnd : Seed) (mu : Long) :
    ∃ s u v w seed last, ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      ShakeStateShake136.absorb s key.to_slice = ok u ∧
      ShakeStateShake136.absorb u rnd.to_slice = ok v ∧
      ShakeStateShake136.absorb v mu.to_slice = ok w ∧
      ShakeStateShake136.squeeze_new w = ok (seed,last) ∧
      wire seed = shake256 (wire key ++ wire rnd ++ wire mu) 64 := by
  obtain ⟨s,u,v,hs,hu,hv,lv,ev⟩ := absorb_pair key.to_slice rnd.to_slice
  obtain ⟨w,hw,lw,ew⟩ := update_refines v mu.to_slice lv
  have e : cursorState w = absorb 136 (wire key ++ wire rnd ++ wire mu) := by
    simp only [ew,ev,bytes,Array.val_to_slice,wire,absorb,List.foldl_append]
  obtain ⟨seed,last,hseed,eq⟩ := read_fixed w lw _ e 64#usize
  exact ⟨s,u,.Absorbing v,.Absorbing w,seed,last,hs,hu,hv,by
    rw [ShakeStateShake136.absorb,hw,bind_ok],hseed,eq⟩

theorem challenge_refines (mu : Long) (w1 : Array U8 768#usize) :
    ∃ s u v c last, ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      ShakeStateShake136.absorb s mu.to_slice = ok u ∧
      ShakeStateShake136.absorb u w1.to_slice = ok v ∧
      ShakeStateShake136.squeeze_new_1 v = ok (c,last) ∧
      wire c = shake256 (wire mu ++ wire w1) mlDsa65.lambdaBytes := by
  obtain ⟨s,u,v,hs,hu,hv,lv,ev⟩ := absorb_pair mu.to_slice w1.to_slice
  obtain ⟨c,last,hc,eq⟩ := read_fixed v lv _ ev 48#usize
  simp only [bytes,Array.val_to_slice] at eq
  exact ⟨s,u,.Absorbing v,c,last,hs,hu,hv,hc,eq⟩

theorem nonce_bytes (r : U16) : bytes (core.num.U16.to_le_bytes r).to_slice = twoBytesLE r.val := by
  have le : (core.num.U16.to_le_bytes r).val =
      [⟨r.bv.setWidth 8⟩,⟨((r.bv >>> 8).setWidth 8).setWidth 8⟩] := by
    rw [core.num.U16.to_le_bytes,Array.from_val,BitVec.toLEBytes,ite_eq_left (by decide),
      BitVec.toLEBytes,ite_eq_left (by decide),BitVec.toLEBytes,ite_eq_right (by decide)]
    rfl
  rw [bytes,Array.val_to_slice,le,twoBytesLE,List.map_cons,List.map_cons,List.map_nil]
  congr 1
  · apply UInt8.toNat_inj.mp
    change (r.bv.setWidth 8).toNat = (r.val % 256) % 256
    rw [BitVec.toNat_setWidth,Nat.mod_mod]; rfl
  · congr 1
    apply UInt8.toNat_inj.mp
    change (((r.bv >>> 8).setWidth 8).setWidth 8).toNat = (r.val / 256 % 256) % 256
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

/-- Algorithm 34 through the complete 640-byte input of BitUnpack. -/
theorem mask_xof_refines (rho : Slice U8) (r : U16) :
    ∃ a, ml_dsa.sampling.expand_mask_xof rho r = ok a ∧
      wire a = shake256 (bytes rho ++ twoBytesLE r.val) (32 * mlDsa65.zBits) := by
  obtain ⟨s,u,v,hs,hu,hv,lv,ev⟩ := absorb_pair rho (core.num.U16.to_le_bytes r).to_slice
  rw [nonce_bytes] at ev
  obtain ⟨a,last,ha,eq⟩ := read_fixed v lv _ ev 640#usize
  refine ⟨a,?_,eq⟩
  rw [ml_dsa.sampling.expand_mask_xof,hs,bind_ok,hu,bind_ok,lift,bind_ok,lift,bind_ok,hv,bind_ok]
  have h : ShakeStateShake136.squeeze_new_2 (.Absorbing v) = ok (a,last) := ha
  rw [h,bind_ok]; rfl

end MlRelease65.Signing
