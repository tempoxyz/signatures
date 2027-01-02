import Release.Shake128
import Release.Rejection

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor_1168
open ml_dsa_gate_a.sponge_cursor.u64_le_utils ml_dsa_gate_a.keccak.backends.soft
open MlRelease.Sponge (Buffer success bind_pair)
namespace MlRelease.Rate168
open Wire DecodeStrict
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- The extracted zero cursor requests a permutation before the next byte.
The incremental specification uses the end of the current block instead. -/
def stream (a : Buffer) (c : SpongeCursor_1) : XofState :=
  ⟨168,state a,if c.pos.val = 0 then 168 else c.pos.val⟩

private theorem take_add (x : XofState) (n m : Nat) :
    x.takeBytes (n+m) = ((x.takeBytes n).1 ++ ((x.takeBytes n).2.takeBytes m).1,
      ((x.takeBytes n).2.takeBytes m).2) := by
  induction n generalizing x with
  | zero => simp [XofState.takeBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [XofState.takeBytes,ih,List.cons_append]

private theorem take_inside (s : State) (p n : Nat) (h : p+n ≤ 168) :
    XofState.takeBytes ⟨168,s,p⟩ n = (squeeze 168 s p n,⟨168,s,p+n⟩) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [XofState.takeBytes,XofState.nextByte,squeeze,ite_eq_right (by omega : p ≠ 168),
      ih (p+1) (by omega),show p+1+n = p+(n+1) by omega]

theorem take_fresh (a : Buffer) (n : Nat) (hn : 0 < n) :
    (stream a ⟨0#u8⟩).takeBytes n = XofState.takeBytes ⟨168,keccakF1600 (state a),0⟩ n := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem take_length (x : XofState) (n : Nat) : (x.takeBytes n).1.length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [XofState.takeBytes,ih]

private theorem aligned_reads (a : Buffer) (buf : Slice U8) (back : Back) :
    ∃ (d : SpongeCursor_1) (last : Buffer) (out : Slice U8),
      readFrom ⟨0#u8⟩ a buf back = ok (d,last,back out) ∧ d.pos.val < 168 ∧
      (stream a ⟨0#u8⟩).takeBytes buf.val.length = (bytes out,stream last d) := by
  induction buf using (measure (fun x : Slice U8 => x.val.length)).wf.induction generalizing a back with
  | h buf ih =>
    by_cases h : buf.val.length < 168
    · have hb : buf.len < 168#usize := by change buf.len.val < 168; simpa [Slice.len] using h
      have done : squeeze_inner_u64_le_loop1 back a keccak_p squeeze_read_full_1 buf = ok (a,buf,back) := by
        unfold squeeze_inner_u64_le_loop1
        rw [loop.eq_1]; dsimp only
        rw [squeeze_inner_u64_le_loop1.body]; dsimp only; rw [ite_eq_left hb,bind_ok]
      by_cases e : buf.val.length = 0
      · obtain ⟨d,hd,ed⟩ := set_cursor ⟨0#u8⟩ buf.len hb
        refine ⟨d,a,buf,?_,ed ▸ hb,?_⟩
        · unfold readFrom
          rw [done,bind_ok]
          change Std.bind (core.slice.Slice.is_empty buf) _ = _
          simp only [core.slice.Slice.is_empty,Slice.length,bind_ok,decide_eq_true_eq,e,↓reduceIte]
          change Std.bind (set_pos _ buf.len) _ = _
          rw [hd,bind_ok]
        · simp [stream,XofState.takeBytes,bytes,List.eq_nil_of_length_eq_zero e,ed,Slice.len]
      · obtain ⟨out,ho,ol,eo⟩ := read_partial (words (keccakF1600 (state a))) 0#usize buf (by simp;omega)
        obtain ⟨d,hd,ed⟩ := set_cursor ⟨0#u8⟩ out.len (by simp [Slice.len,ol,h])
        have ep : d.pos.val = buf.val.length := by simpa [Slice.len,ol] using ed
        refine ⟨d,words (keccakF1600 (state a)),out,?_,by omega,?_⟩
        · unfold readFrom
          rw [done,bind_ok]
          change Std.bind (core.slice.Slice.is_empty buf) _ = _
          simp only [core.slice.Slice.is_empty,Slice.length,bind_ok,decide_eq_true_eq,e,↓reduceIte]
          rw [keccak_soft_refines,bind_ok,ho,bind_ok,bind_pair,hd,bind_ok]
        · rw [take_fresh _ _ (by omega),take_inside _ _ _ (by omega),eo]
          simp [stream,state_words,ep,e]
    · obtain ⟨tail,join,hs,tl,hj⟩ := read_block_step a buf back (by omega)
      obtain ⟨d,last,out,he,hd,eo⟩ := ih tail (by change tail.val.length < buf.val.length; omega)
        (words (keccakF1600 (state a))) (back ∘ join)
      have ol : out.val.length = tail.val.length := by
        have e := take_length (stream (words (keccakF1600 (state a))) ⟨0#u8⟩) tail.val.length
        rw [eo] at e; simpa [bytes] using e
      refine ⟨d,last,join out,?_,hd,?_⟩
      · unfold readFrom squeeze_inner_u64_le_loop1 at he ⊢
        rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact he
      · have eq : (stream a ⟨0#u8⟩).takeBytes 168 =
            (squeeze 168 (keccakF1600 (state a)) 0 168,
              stream (words (keccakF1600 (state a))) ⟨0#u8⟩) := by
          rw [take_fresh _ _ (by decide),take_inside _ _ _ (by decide)]
          simp [stream,state_words]
        rw [show buf.val.length = 168 + tail.val.length by omega,take_add,eq,hj out ol]
        dsimp only
        rw [eo]

theorem aligned_read (a : Buffer) (k : keccak.Keccak) (buf : Slice U8) :
    ∃ r out, shake.ShakeReader_1.Insts.DigestXofReader.read ⟨a,⟨0#u8⟩,k⟩ buf = ok (r,out) ∧
      r.cursor.pos.val < 168 ∧ (stream a ⟨0#u8⟩).takeBytes buf.val.length = (bytes out,stream r.state r.cursor) := by
  obtain ⟨d,last,out,he,hd,eo⟩ := aligned_reads a buf id
  refine ⟨⟨last,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,hd,eo⟩
  simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact he

private theorem at_end (a : Buffer) (c : SpongeCursor_1) (buf : Slice U8) (p rem : Usize)
    (hp : p.val = c.pos.val) (hr : rem.val = 168-p.val) (h : buf.val.length = rem.val)
    (le : p.val < 168) :
    ∃ d out,
      (do
        let ((head, tail), restore) ← core.slice.Slice.split_at_mut buf rem
        let x ← squeeze_read_partial_1 a p head
        let (a',tail',back) ← squeeze_inner_u64_le_loop0 (fun s => s) a keccak_p squeeze_read_full_1 tail
        let empty ← core.slice.Slice.is_empty tail'
        let (last,rest) ← if empty then ok (a',tail') else do
          let next ← keccak_p a'
          let t ← squeeze_read_partial_1 next 0#usize tail'
          ok (next,t)
        let d ← set_pos c rest.len
        ok (d,last,restore (x,back rest))) = ok (d,a,out) ∧
      d.pos.val = 0 ∧ bytes out = squeeze 168 (state a) p.val buf.val.length := by
  obtain ⟨⟨⟨head,tail⟩,put⟩,hs,hl,tl,_,_,hb⟩ :=
    success (core.slice.Slice.split_at_mut.spec buf rem (by simp [Slice.length,h]))
  simp only [Slice.length] at hl tl
  have el : tail.val.length = 0 := by omega
  have len : head.val.length = buf.val.length := by omega
  obtain ⟨x,hx,lx,ex⟩ := read_partial a p head (by omega)
  have done : squeeze_inner_u64_le_loop0 id a keccak_p squeeze_read_full_1 tail = ok (a,tail,id) := by
    unfold squeeze_inner_u64_le_loop0
    rw [loop.eq_1]; dsimp only
    rw [squeeze_inner_u64_le_loop0.body]; dsimp only
    rw [ite_eq_left (show tail.len < 168#usize by simp [Slice.len,el]),bind_ok]
  obtain ⟨d,hd,ed⟩ := set_cursor c tail.len (by simp [Slice.len,el])
  refine ⟨d,put (x,tail),?_,by simpa [Slice.len,el] using ed,?_⟩
  · apply bind_step hs
    apply bind_step hx
    apply bind_step done
    simp [core.slice.Slice.is_empty,Slice.length,List.eq_nil_of_length_eq_zero el,hd]
  · have eb := hb x tail (by simp [Slice.length,lx,hl]) tl
    rw [bytes,eb.1,List.eq_nil_of_length_eq_zero el,List.append_nil]
    rw [len] at ex; exact ex

/-- Refill a single three-byte draw. At byte 165 the read finishes
the block exactly and the following read starts with a permutation. -/
theorem read_three (r : shake.ShakeReader_1) (buf : Slice U8) (h : buf.val.length = 3)
    (hc : r.cursor.pos.val < 168) (hm : r.cursor.pos.val % 3 = 0) :
    ∃ r' out, shake.ShakeReader_1.Insts.DigestXofReader.read r buf = ok (r',out) ∧
      r'.cursor.pos.val < 168 ∧ r'.cursor.pos.val % 3 = 0 ∧
      (stream r.state r.cursor).takeBytes 3 = (bytes out,stream r'.state r'.cursor) := by
  obtain ⟨a,c,k⟩ := r
  change c.pos.val < 168 at hc
  change c.pos.val % 3 = 0 at hm
  by_cases hz : c.pos = 0#u8
  · have ec : c = ⟨0#u8⟩ := by cases c; congr 1
    subst c
    obtain ⟨r',out,he,hr,eo⟩ := aligned_read a k buf
    rw [h,take_fresh _ _ (by decide),take_inside _ _ _ (by decide)] at eo
    have ep := congrArg (fun v => v.2.pos) eo
    change 0+3 = if r'.cursor.pos.val = 0 then 168 else r'.cursor.pos.val at ep
    refine ⟨r',out,he,hr,by split at ep <;> omega,?_⟩
    change (stream a ⟨0#u8⟩).takeBytes 3 = _
    rw [take_fresh _ _ (by decide),take_inside _ _ _ (by decide),eo]
  have nz : c.pos.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
  let p := core.convert.num.FromUsizeU8.from c.pos
  have ep : p.val = c.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hp : pos c = ok p := by
    unfold pos
    rw [lift,bind_ok,ite_eq_left (show p < 168#usize by change p.val < 168; omega)]
  let rem := Usize.wrapping_sub 168#usize p
  have er : rem.val = 168-p.val := wrapping_sub_val 168#usize p (by scalar_tac)
  have eb : buf.len.val = 3 := by simp [Slice.len,h]
  have et : (stream a c).takeBytes 3 = (squeeze 168 (state a) p.val 3,⟨168,state a,p.val+3⟩) := by
    rw [stream,ite_eq_right nz,← ep,take_inside _ _ _ (by omega)]
  by_cases lt : buf.len < rem
  · have el : buf.len.val < rem.val := lt
    obtain ⟨out,ho,ol,eo⟩ := read_partial a p buf (by omega)
    obtain ⟨u,hu,eu⟩ := wrapping_add_ok p out.len (by simp [Slice.len,ol,h]; scalar_tac)
    obtain ⟨d,hd,ed⟩ := set_cursor c u (by simp [Slice.len,ol,h] at eu;omega)
    have e : d.pos.val = p.val+3 := by simp [ed,eu,Slice.len,ol,h]
    refine ⟨⟨a,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,?_,?_,?_⟩
    · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_iff_ne,ite_eq_left hz,hp,bind_ok,lift]
      rw [ite_eq_left lt,ho,bind_ok,hu,hd,bind_ok]
    · change d.pos.val < 168; omega
    · change d.pos.val % 3 = 0; omega
    · dsimp only
      rw [et,eo,h,stream,ite_eq_right (by omega : d.pos.val ≠ 0),e]
  · have el : ¬ buf.len.val < rem.val := lt
    obtain ⟨d,out,ho,ed,eo⟩ := at_end a c buf p rem ep er (by omega) (by omega)
    refine ⟨⟨a,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,?_,?_,?_⟩
    · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_iff_ne,ite_eq_left hz,hp,bind_ok,lift]
      rw [ite_eq_right lt]; exact ho
    · change d.pos.val < 168; omega
    · change d.pos.val % 3 = 0; omega
    · dsimp only
      rw [et,eo,h,stream,ite_eq_left ed,show p.val+3 = 168 by omega]

theorem take_blocks (a : State) (n : Nat) :
    (XofState.takeBytes ⟨168,a,0⟩ (168*(n+1))).2.pos = 168 := by
  induction n generalizing a with
  | zero =>
    rw [take_inside _ _ _ (by decide)]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,take_add,take_inside _ _ _ (by decide)]
    have e : XofState.takeBytes ⟨168,a,168⟩ (168*(k+1)) =
        XofState.takeBytes ⟨168,keccakF1600 a,0⟩ (168*(k+1)) := by
      generalize hn : 168*(k+1) = m
      cases m with
      | zero => omega
      | succ m => rfl
    dsimp only
    rw [e,ih]

end MlRelease.Rate168
