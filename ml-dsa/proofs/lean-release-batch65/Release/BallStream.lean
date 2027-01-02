import Release.Shake
import Release.ZGroup
import Release.Verify

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor136
open ml_dsa_gate_a.sponge_cursor.u64_le_utils ml_dsa_gate_a.keccak.backends.soft
open ml_dsa.sampling
namespace MlRelease.Ball
open Sponge Wire DecodeStrict

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

private theorem full_block (a : Buffer) (buf : Slice U8) (h : buf.val.length = 136) :
    ∃ out, squeeze_read_u64_le ⟨0#u8⟩ a keccak_p buf =
      ok (⟨0#u8⟩,words (keccakF1600 (state a)),out) ∧
      bytes out = squeeze 136 (keccakF1600 (state a)) 0 136 := by
  obtain ⟨tail,join,hs,tl,hj⟩ := read_block_step a buf id (by omega)
  have el : tail.val.length = 0 := by omega
  have hl : tail.len.val = 0 := by simp [Slice.len,el]
  have done : squeeze_inner_u64_le_loop1 join (words (keccakF1600 (state a)))
      keccak_p squeeze_read_full tail = ok (words (keccakF1600 (state a)),tail,join) := by
    unfold squeeze_inner_u64_le_loop1
    rw [loop.eq_1]; dsimp only
    rw [squeeze_inner_u64_le_loop1.body]; dsimp only
    rw [ite_eq_left (show tail.len < 136#usize by change tail.len.val < 136; omega),bind_ok]
  have block : squeeze_inner_u64_le_loop1 id a keccak_p squeeze_read_full buf =
      ok (words (keccakF1600 (state a)),tail,join) := by
    unfold squeeze_inner_u64_le_loop1 at done ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact done
  obtain ⟨d,hd,ed⟩ := set_cursor ⟨0#u8⟩ tail.len (by omega)
  have ez : d = ⟨0#u8⟩ := by
    cases d
    congr 1
    exact UScalar.eq_of_val_eq (ed.trans hl)
  refine ⟨join tail,?_,?_⟩
  · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte]
    apply bind_step block
    simp [core.slice.Slice.is_empty, Slice.length, List.eq_nil_of_length_eq_zero el, hd, ez]
  · rw [hj tail rfl]
    simp [bytes,List.eq_nil_of_length_eq_zero el]

theorem read_block (a : Buffer) (k : keccak.Keccak) (buf : Block) :
    ∃ out, shake.ShakeReader.Insts.DigestXofReader.read ⟨a,⟨0#u8⟩,k⟩ buf.to_slice =
      ok (⟨words (keccakF1600 (state a)),⟨0#u8⟩,k⟩,out) ∧
      wire (Array.from_slice buf out) = squeeze 136 (keccakF1600 (state a)) 0 136 := by
  obtain ⟨out,he,ho⟩ := full_block a buf.to_slice (by simp)
  have hl : out.val.length = (136#usize).val := by
    simpa [bytes,squeeze_length] using congrArg List.length ho
  refine ⟨out,reader_step _ _ _ _ _ _ he,?_⟩
  rw [wire,Array.from_slice_val _ _ hl]; exact ho

structure Matches (r : shake.ShakeReader) (buf : Block) (p : Usize) (x : XofState) : Prop where
  aligned : r.cursor = ⟨0#u8⟩
  bounded : p.val ≤ 136
  stream : x = ⟨136,state r.state,p.val⟩
  output : wire buf = squeeze 136 (state r.state) 0 136

private theorem squeeze_at (s : State) (p n j : Nat) (h : p+n ≤ 136) (hj : j < n) :
    (squeeze 136 s p n)[j]? = some (extractByte s (p+j)) := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
    rw [squeeze,ite_eq_right (by omega : p ≠ 136)]
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [List.getElem?_cons_succ,show p+1+j = p+(j+1) by omega] using
        ih (p+1) j (by omega) (by omega)

theorem block_at (buf : Block) (s : State) (he : wire buf = squeeze 136 s 0 136)
    (j : Nat) (hj : j < 136) :
    byte (buf.val[j]'(by simp;omega)) = extractByte s j := by
  have e := congrArg (fun l => l[j]?) he
  simpa only [wire,List.getElem?_map,List.getElem?_eq_getElem (show j < buf.val.length by simp;omega),
    Option.map_some,squeeze_at s 0 136 j (by decide) hj,Nat.zero_add,Option.some.injEq] using e

private theorem advance (r : shake.ShakeReader) (buf : Block) (p : Usize)
    (x : XofState) (h : Matches r buf p x) (hp : p.val < 136) :
    ∃ b p', Array.index_usize buf p = ok b ∧ Usize.wrapping_add p 1#usize = p' ∧
      b.val = x.nextByte.1.toNat ∧ Matches r buf p' x.nextByte.2 := by
  obtain ⟨p',ep,ev⟩ := wrapping_add_ok p 1#usize (by scalar_tac)
  have e : x.nextByte = (extractByte (state r.state) p.val,⟨136,state r.state,p.val+1⟩) := by
    simp [h.stream,XofState.nextByte,show p.val ≠ 136 by omega]
  rw [e]
  refine ⟨_,p',array_index_ok buf p hp,ep,?_,h.aligned,?_,?_,h.output⟩
  · exact congrArg UInt8.toNat (block_at buf _ h.output p.val hp)
  · change p'.val = p.val+1 at ev; omega
  · rw [ev]; rfl

private theorem next (r : shake.ShakeReader) (buf : Block) (p i : Usize)
    (x : XofState) (h : Matches r buf p x) :
    ∃ r' buf' p', ∃ b : Usize, Matches r' buf' p' x.nextByte.2 ∧ b.val = x.nextByte.1.toNat ∧
      sample_in_ball_into_zeroed_loop0_loop0.body i r buf p =
      ok (if b ≤ i then .done (r',buf',p',b) else .cont (r',buf',p')) := by
  unfold sample_in_ball_into_zeroed_loop0_loop0.body sample_in_ball_into_zeroed.RATE
  by_cases he : p = 136#usize
  · rw [ite_eq_left he]
    obtain ⟨a,d,k⟩ := r
    have hd : d = ⟨0#u8⟩ := h.aligned
    subst d
    let a' := words (keccakF1600 (state a))
    obtain ⟨out,hr,ho⟩ := read_block a k buf
    let r' : shake.ShakeReader := ⟨a',⟨0#u8⟩,k⟩
    let buf' := Array.from_slice buf out
    let y : XofState := ⟨136,keccakF1600 (state a),0⟩
    have hm : Matches r' buf' 0#usize y := by
      refine ⟨rfl,by decide,?_,?_⟩ <;> simp only [r',a',state_words] <;> first | rfl | exact ho
    have e : x.nextByte = y.nextByte := by rw [h.stream,he]; rfl
    rw [e]
    obtain ⟨b,p',hb,ep,eb,hm'⟩ := advance r' buf' 0#usize y hm (by decide)
    refine ⟨r',buf',p',core.convert.num.FromUsizeU8.from b,hm',?_,?_⟩
    · rw [core.convert.num.FromUsizeU8.from_val_eq,eb]
    · simp only [lift,Array.to_slice_mut,bind_ok]
      apply bind_step hr
      apply bind_step hb
      rw [ep]; split <;> rfl
  · rw [ite_eq_right he]
    have hp : p.val < 136 := by
      have := h.bounded
      have hn : p.val ≠ 136 := fun e => he (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨b,p',hb,ep,eb,hm'⟩ := advance r buf p x h hp
    refine ⟨r,buf,p',core.convert.num.FromUsizeU8.from b,hm',?_,?_⟩
    · rw [core.convert.num.FromUsizeU8.from_val_eq,eb]
    · simp only [hb,lift,bind_ok,ep]; split <;> rfl

/-- Every successful bounded draw is reproduced by the extracted loop,
including arbitrary numbers of complete SHAKE256 block refills. -/
theorem draw_refines (i : Usize) (fuel : Nat) (r : shake.ShakeReader) (buf : Block)
    (p : Usize) (x : XofState) (h : Matches r buf p x) (j : Nat) (y : XofState)
    (hd : sampleInBallDraw fuel x i.val = some (j,y)) :
    ∃ r' buf' p' b, sample_in_ball_into_zeroed_loop0_loop0 r buf p i = ok (r',buf',p',b) ∧
      Matches r' buf' p' y ∧ b.val = j ∧ j ≤ i.val := by
  induction fuel generalizing r buf p x with
  | zero => cases hd
  | succ n ih =>
    obtain ⟨r',buf',p',b,hm,eb,hs⟩ := next r buf p i x h
    rw [sampleInBallDraw] at hd
    dsimp only at hd
    unfold sample_in_ball_into_zeroed_loop0_loop0
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]
    by_cases e : x.nextByte.1.toNat ≤ i.val
    · rw [ite_eq_left e,Option.some.injEq,Prod.mk.injEq] at hd
      rw [ite_eq_left (show b ≤ i by change b.val ≤ i.val; omega)]
      exact ⟨r',buf',p',b,rfl,hd.2 ▸ hm,eb.trans hd.1,hd.1 ▸ e⟩
    · rw [ite_eq_right e] at hd
      rw [ite_eq_right (show ¬ b ≤ i by change ¬ b.val ≤ i.val; omega)]
      exact ih r' buf' p' _ hm hd

end MlRelease.Ball
