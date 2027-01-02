import Release.Expand
import Release.Stream

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.crypto MlRelease.Sponge
namespace MlRelease.Seeds
open Wire DecodeStrict
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

abbrev Seed := Array U8 32#usize
abbrev Long := Array U8 64#usize
def rowsByte := (Array.make 1#usize [6#u8]).to_slice
def colsByte := (Array.make 1#usize [5#u8]).to_slice

theorem absorb_seed (xi : Seed) :
    ∃ s u v t, ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      ShakeStateShake136.absorb s xi.to_slice = ok u ∧
      ShakeStateShake136.absorb u rowsByte = ok v ∧
      ShakeStateShake136.absorb v colsByte = ok (.Absorbing t) ∧
      t.cursor.pos.val < 136 ∧ cursorState t = absorb 136 (wire xi ++ [6,5]) := by
  obtain ⟨s,hs,es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨u,hu,lu,eu⟩ := update_refines s xi.to_slice (by omega)
  obtain ⟨v,hv,lv,ev⟩ := update_refines u rowsByte lu
  obtain ⟨t,ht,lt,et⟩ := update_refines v colsByte lv
  refine ⟨.Absorbing s,.Absorbing u,.Absorbing v,t,?_,?_,?_,?_,lt,?_⟩
  · rw [ShakeState.Insts.CoreDefaultDefault.default,hs,bind_ok]
  · rw [ShakeStateShake136.absorb,hu,bind_ok]
  · rw [ShakeStateShake136.absorb,hv,bind_ok]
  · rw [ShakeStateShake136.absorb,ht,bind_ok]
  · rw [et,ev,eu,es,absorb,List.foldl_append]
    simp only [bytes,wire,rowsByte,colsByte,Array.val_to_slice,Array.make_val,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil]; rfl

private theorem read32 (s : ShakeState) (r : shake.ShakeReader) (out : Slice U8)
    (h : ShakeStateShake136.squeeze s (Array.repeat 32#usize 0#u8).to_slice =
      ok (.Squeezing r,id,out)) (hl : out.val.length = 32) :
    ∃ a, ShakeStateShake136.squeeze_new s = ok (a,.Squeezing r) ∧ wire a = bytes out := by
  let buf := Array.repeat 32#usize 0#u8
  have init : (Mono.ha_default : Result Seed) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 32#usize x)) = _
    rw [bind_ok]
  refine ⟨Array.from_slice buf out,?_,?_⟩
  · simp only [ShakeStateShake136.squeeze_new,init,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut]
    apply bind_step h; rfl
  · rw [wire,Array.from_slice_val _ _ hl]; rfl

private theorem read64 (s : ShakeState) (r : shake.ShakeReader) (out : Slice U8)
    (h : ShakeStateShake136.squeeze s (Array.repeat 64#usize 0#u8).to_slice =
      ok (.Squeezing r,id,out)) (hl : out.val.length = 64) :
    ∃ a, ShakeStateShake136.squeeze_new_1 s = ok (a,.Squeezing r) ∧ wire a = bytes out := by
  let buf := Array.repeat 64#usize 0#u8
  have init : (Mono.ha_default : Result Long) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 64#usize x)) = _
    rw [bind_ok]
  refine ⟨Array.from_slice buf out,?_,?_⟩
  · simp only [ShakeStateShake136.squeeze_new_1,init,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut]
    apply bind_step h; rfl
  · rw [wire,Array.from_slice_val _ _ hl]; rfl

private theorem first (t : shake.Shake) (hl : t.cursor.pos.val < 136) :
    ∃ a r, ShakeStateShake136.squeeze_new (.Absorbing t) = ok (a,.Squeezing r) ∧
      r.cursor.pos.val = 32 ∧ state r.state = finalize 136 31 (cursorState t) ∧
      wire a = squeeze 136 (state r.state) 0 32 := by
  obtain ⟨mid,hp,he⟩ := pad_permute t hl
  rw [keccak_soft_refines] at he
  have es := congrArg state (Result.ok_injective he)
  rw [state_words,state_words] at es
  let buf := Array.repeat 32#usize 0#u8
  obtain ⟨r,out,hr,lr,er⟩ := aligned_read mid.state mid.keccak buf.to_slice
  rw [Array.val_to_slice,Array.property,take_fresh _ _ (by decide),take_inside _ _ _ (by decide)] at er
  have e := Prod.mk.inj er
  have ep := congrArg XofState.pos e.2
  have ea := congrArg XofState.state e.2
  change 32 = if r.cursor.pos.val = 0 then 136 else r.cursor.pos.val at ep
  change keccakF1600 (state mid.state) = state r.state at ea
  have ol : out.val.length = 32 := by simpa [bytes,squeeze_length] using congrArg List.length e.1.symm
  obtain ⟨a,ha,wa⟩ := read32 (.Absorbing t) r out (by
    rw [ShakeStateShake136.squeeze,Matrix.clone_state,bind_ok,
      shake.Shake.Insts.DigestExtendableOutput.finalize_xof,hp,bind_ok,
      sponge_cursor.SpongeCursor.Insts.CoreDefaultDefault.default,bind_ok,bind_ok,
      hr,bind_ok];rfl) ol
  exact ⟨a,r,ha,by split at ep <;> omega,ea.symm.trans es,by rw [wa,← ea];exact e.1.symm⟩

private theorem split (s : State) :
    squeeze 136 s 0 128 =
      squeeze 136 s 0 32 ++ (squeeze 136 s 32 64 ++ squeeze 136 s 96 32) := by
  have h := take_add ⟨136,s,0⟩ 32 (64+32)
  rw [take_inside _ _ _ (by decide),take_inside _ _ _ (by decide)] at h
  dsimp only at h
  rw [take_add _ 64 32,take_inside _ _ _ (by decide)] at h
  dsimp only at h
  rw [take_inside _ _ _ (by decide)] at h
  exact congrArg Prod.fst h

def seeds (xi : Seed) := shake256 (wire xi ++ [6,5]) 128

/-- Algorithm 6, lines 1–2. Three consecutive reads, not three independent hashes. -/
theorem derive (xi : Seed) :
    ∃ s u v t r r' last rho rhop key,
      ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      ShakeStateShake136.absorb s xi.to_slice = ok u ∧
      ShakeStateShake136.absorb u rowsByte = ok v ∧
      ShakeStateShake136.absorb v colsByte = ok t ∧
      ShakeStateShake136.squeeze_new t = ok (rho,r) ∧
      ShakeStateShake136.squeeze_new_1 r = ok (rhop,r') ∧
      ShakeStateShake136.squeeze_new r' = ok (key,last) ∧
      wire rho = slice (seeds xi) 0 32 ∧ wire rhop = slice (seeds xi) 32 64 ∧
      wire key = slice (seeds xi) 96 32 := by
  obtain ⟨s,u,v,t,hs,hu,hv,ht,lt,et⟩ := absorb_seed xi
  obtain ⟨a,r,ha,lp,ea,wa⟩ := first t lt
  let buf := Array.repeat 64#usize 0#u8
  obtain ⟨r',out,hr,lr,er,eo⟩ := read_inside r buf.to_slice (by omega) (by simp [lp,buf])
  rw [Array.val_to_slice,Array.property,lp] at lr eo
  change r'.cursor.pos.val = 96 at lr
  have ol : out.val.length = 64 := by simpa [bytes,squeeze_length] using congrArg List.length eo
  obtain ⟨b,hb,wb⟩ := read64 (.Squeezing r) r' out (by
    simp only [ShakeStateShake136.squeeze,Mono.identity_mut,bind_ok,buf] at *
    apply bind_step hr; rfl) ol
  let buf' := Array.repeat 32#usize 0#u8
  obtain ⟨last,y,hy,_,_,ey⟩ := read_inside r' buf'.to_slice (by omega) (by simp [lr,buf'])
  rw [Array.val_to_slice,Array.property,lr,er] at ey
  have yl : y.val.length = 32 := by simpa [bytes,squeeze_length] using congrArg List.length ey
  obtain ⟨c,hc,wc⟩ := read32 (.Squeezing r') last y (by
    simp only [ShakeStateShake136.squeeze,Mono.identity_mut,bind_ok,buf'] at *
    apply bind_step hy; rfl) yl
  refine ⟨s,u,v,_,_,_,_,a,b,c,hs,hu,hv,ht,ha,hb,hc,?_⟩
  have e : seeds xi = wire a ++ (wire b ++ wire c) := by
    change squeeze 136 (finalize 136 31 (absorb 136 (wire xi ++ [6,5]))) 0 128 = _
    rw [← et,← ea,split,wa,wb,wc,eo,ey]; rfl
  have la : (wire a).length = 32 := by simp [wire]
  have lb : (wire b).length = 64 := by simp [wire]
  have lc : (wire c).length = 32 := by simp [wire]
  rw [e]
  simp [slice,List.drop_append,la,lb,lc]

end MlRelease.Seeds
