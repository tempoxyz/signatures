import Release.Shake
import Release.Arithmetic

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor136
open ml_dsa_gate_a.sponge_cursor.u64_le_utils ml_dsa_gate_a.keccak.backends.soft
namespace MlRelease.Sponge
open Wire DecodeStrict
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- The extracted zero cursor requests a permutation before the next byte.
The incremental specification uses the end of the current block instead. -/
def stream (a : Buffer) (c : SpongeCursor) : XofState :=
  ⟨136,state a,if c.pos.val = 0 then 136 else c.pos.val⟩

theorem take_add (x : XofState) (n m : Nat) :
    x.takeBytes (n+m) = ((x.takeBytes n).1 ++ ((x.takeBytes n).2.takeBytes m).1,
      ((x.takeBytes n).2.takeBytes m).2) := by
  induction n generalizing x with
  | zero => simp [XofState.takeBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [XofState.takeBytes,ih,List.cons_append]

theorem take_inside (s : State) (p n : Nat) (h : p+n ≤ 136) :
    XofState.takeBytes ⟨136,s,p⟩ n = (squeeze 136 s p n,⟨136,s,p+n⟩) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [XofState.takeBytes,XofState.nextByte,squeeze,ite_eq_right (by omega : p ≠ 136),
      ih (p+1) (by omega),show p+1+n = p+(n+1) by omega]

theorem take_fresh (a : Buffer) (n : Nat) (hn : 0 < n) :
    (stream a ⟨0#u8⟩).takeBytes n = XofState.takeBytes ⟨136,keccakF1600 (state a),0⟩ n := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem take_length (x : XofState) (n : Nat) : (x.takeBytes n).1.length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [XofState.takeBytes,ih]

private theorem aligned_reads (a : Buffer) (buf : Slice U8) (back : Back) :
    ∃ (d : SpongeCursor) (last : Buffer) (out : Slice U8),
      readFrom ⟨0#u8⟩ a buf back = ok (d,last,back out) ∧ d.pos.val < 136 ∧
      (stream a ⟨0#u8⟩).takeBytes buf.val.length = (bytes out,stream last d) := by
  induction buf using (measure (fun x : Slice U8 => x.val.length)).wf.induction generalizing a back with
  | h buf ih =>
    by_cases h : buf.val.length < 136
    · have hb : buf.len < 136#usize := by change buf.len.val < 136; simpa [Slice.len] using h
      have done : squeeze_inner_u64_le_loop1 back a keccak_p squeeze_read_full buf = ok (a,buf,back) := by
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
      · have eq : (stream a ⟨0#u8⟩).takeBytes 136 =
            (squeeze 136 (keccakF1600 (state a)) 0 136,
              stream (words (keccakF1600 (state a))) ⟨0#u8⟩) := by
          rw [take_fresh _ _ (by decide),take_inside _ _ _ (by decide)]
          simp [stream,state_words]
        rw [show buf.val.length = 136 + tail.val.length by omega,take_add,eq,hj out ol]
        dsimp only
        rw [eo]

theorem aligned_read (a : Buffer) (k : keccak.Keccak) (buf : Slice U8) :
    ∃ r out, shake.ShakeReader.Insts.DigestXofReader.read ⟨a,⟨0#u8⟩,k⟩ buf = ok (r,out) ∧
      r.cursor.pos.val < 136 ∧ (stream a ⟨0#u8⟩).takeBytes buf.val.length = (bytes out,stream r.state r.cursor) := by
  obtain ⟨d,last,out,he,hd,eo⟩ := aligned_reads a buf id
  refine ⟨⟨last,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,hd,eo⟩
  simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact he

private theorem at_end (a : Buffer) (c : SpongeCursor) (buf : Slice U8) (p rem : Usize)
    (hp : p.val = c.pos.val) (hr : rem.val = 136-p.val) (h : buf.val.length = rem.val)
    (le : p.val < 136) :
    ∃ d out,
      (do
        let ((head, tail), restore) ← core.slice.Slice.split_at_mut buf rem
        let x ← squeeze_read_partial a p head
        let (a',tail',back) ← squeeze_inner_u64_le_loop0 (fun s => s) a keccak_p squeeze_read_full tail
        let empty ← core.slice.Slice.is_empty tail'
        let (last,rest) ← if empty then ok (a',tail') else do
          let next ← keccak_p a'
          let t ← squeeze_read_partial next 0#usize tail'
          ok (next,t)
        let d ← set_pos c rest.len
        ok (d,last,restore (x,back rest))) = ok (d,a,out) ∧
      d.pos.val = 0 ∧ bytes out = squeeze 136 (state a) p.val buf.val.length := by
  obtain ⟨⟨⟨head,tail⟩,put⟩,hs,hl,tl,_,_,hb⟩ :=
    success (core.slice.Slice.split_at_mut.spec buf rem (by simp [Slice.length,h]))
  simp only [Slice.length] at hl tl
  have el : tail.val.length = 0 := by omega
  have len : head.val.length = buf.val.length := by omega
  obtain ⟨x,hx,lx,ex⟩ := read_partial a p head (by omega)
  have done : squeeze_inner_u64_le_loop0 id a keccak_p squeeze_read_full tail = ok (a,tail,id) := by
    unfold squeeze_inner_u64_le_loop0
    rw [loop.eq_1]; dsimp only
    rw [squeeze_inner_u64_le_loop0.body]; dsimp only
    rw [ite_eq_left (show tail.len < 136#usize by simp [Slice.len,el]),bind_ok]
  obtain ⟨d,hd,ed⟩ := set_cursor c tail.len (by simp [Slice.len,el])
  refine ⟨d,put (x,tail),?_,by simpa [Slice.len,el] using ed,?_⟩
  · apply bind_step hs
    apply bind_step hx
    apply bind_step done
    simp [core.slice.Slice.is_empty,Slice.length,List.eq_nil_of_length_eq_zero el,hd]
  · have eb := hb x tail (by simp [Slice.length,lx,hl]) tl
    rw [bytes,eb.1,List.eq_nil_of_length_eq_zero el,List.append_nil]
    rw [len] at ex; exact ex

/-- Refill a single byte. At byte 135 the read finishes
the block exactly and the following read starts with a permutation. -/
theorem read_one (r : shake.ShakeReader) (buf : Slice U8) (h : buf.val.length = 1)
    (hc : r.cursor.pos.val < 136) :
    ∃ r' out, shake.ShakeReader.Insts.DigestXofReader.read r buf = ok (r',out) ∧
      r'.cursor.pos.val < 136 ∧
      (stream r.state r.cursor).takeBytes 1 = (bytes out,stream r'.state r'.cursor) := by
  obtain ⟨a,c,k⟩ := r
  change c.pos.val < 136 at hc
  by_cases hz : c.pos = 0#u8
  · have ec : c = ⟨0#u8⟩ := by cases c; congr 1
    subst c
    obtain ⟨r',out,he,hr,eo⟩ := aligned_read a k buf
    rw [h,take_fresh _ _ (by decide),take_inside _ _ _ (by decide)] at eo
    refine ⟨r',out,he,hr,?_⟩
    change (stream a ⟨0#u8⟩).takeBytes 1 = _
    rw [take_fresh _ _ (by decide),take_inside _ _ _ (by decide),eo]
  have nz : c.pos.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
  let p := core.convert.num.FromUsizeU8.from c.pos
  have ep : p.val = c.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hp : pos c = ok p := by
    unfold pos
    rw [lift,bind_ok,ite_eq_left (show p < 136#usize by change p.val < 136; omega)]
  let rem := Usize.wrapping_sub 136#usize p
  have er : rem.val = 136-p.val := wrapping_sub_val 136#usize p (by scalar_tac)
  have eb : buf.len.val = 1 := by simp [Slice.len,h]
  have et : (stream a c).takeBytes 1 = (squeeze 136 (state a) p.val 1,⟨136,state a,p.val+1⟩) := by
    rw [stream,ite_eq_right nz,← ep,take_inside _ _ _ (by omega)]
  by_cases lt : buf.len < rem
  · have el : buf.len.val < rem.val := lt
    obtain ⟨out,ho,ol,eo⟩ := read_partial a p buf (by omega)
    obtain ⟨u,hu,eu⟩ := wrapping_add_ok p out.len (by simp [Slice.len,ol,h]; scalar_tac)
    obtain ⟨d,hd,ed⟩ := set_cursor c u (by simp [Slice.len,ol,h] at eu;omega)
    have e : d.pos.val = p.val+1 := by simp [ed,eu,Slice.len,ol,h]
    refine ⟨⟨a,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,?_,?_⟩
    · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_iff_ne,ite_eq_left hz,hp,bind_ok,lift]
      rw [ite_eq_left lt,ho,bind_ok,hu,hd,bind_ok]
    · change d.pos.val < 136; omega
    · dsimp only
      rw [et,eo,h,stream,ite_eq_right (by omega : d.pos.val ≠ 0),e]
  · have el : ¬ buf.len.val < rem.val := lt
    obtain ⟨d,out,ho,ed,eo⟩ := at_end a c buf p rem ep er (by omega) (by omega)
    refine ⟨⟨a,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,?_,?_⟩
    · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_iff_ne,ite_eq_left hz,hp,bind_ok,lift]
      rw [ite_eq_right lt]; exact ho
    · change d.pos.val < 136; omega
    · dsimp only
      rw [et,eo,h,stream,ite_eq_left ed,show p.val+1 = 136 by omega]

theorem read_inside (r : shake.ShakeReader) (buf : Slice U8)
    (hp : 0 < r.cursor.pos.val) (hc : r.cursor.pos.val + buf.val.length < 136) :
    ∃ r' out, shake.ShakeReader.Insts.DigestXofReader.read r buf = ok (r',out) ∧
      r'.cursor.pos.val = r.cursor.pos.val + buf.val.length ∧ r'.state = r.state ∧
      bytes out = squeeze 136 (state r.state) r.cursor.pos.val buf.val.length := by
  obtain ⟨a,c,k⟩ := r
  change 0 < c.pos.val at hp
  change c.pos.val + buf.val.length < 136 at hc
  have hz : c.pos ≠ 0#u8 := fun h => by rw [h] at hp; exact Nat.lt_irrefl 0 hp
  let p := core.convert.num.FromUsizeU8.from c.pos
  have ep : p.val = c.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hpos : pos c = ok p := by
    unfold pos
    rw [lift,bind_ok,ite_eq_left (show p < 136#usize by change p.val < 136; omega)]
  let rem := Usize.wrapping_sub 136#usize p
  have er : rem.val = 136-p.val := wrapping_sub_val 136#usize p (by scalar_tac)
  have lt : buf.len < rem := by change buf.len.val < rem.val; simp [Slice.len]; omega
  obtain ⟨out,ho,ol,eo⟩ := read_partial a p buf (by omega)
  obtain ⟨u,hu,eu⟩ := wrapping_add_ok p out.len (by simp [Slice.len,ol]; scalar_tac)
  obtain ⟨d,hd,ed⟩ := set_cursor c u (by simp [Slice.len,ol] at eu;omega)
  refine ⟨⟨a,d,k⟩,out,reader_step _ _ _ _ _ _ _ ?_,?_,rfl,?_⟩
  · simp only [squeeze_read_u64_le,squeeze_inner_u64_le,bne_iff_ne,ite_eq_left hz,hpos,bind_ok,lift]
    rw [ite_eq_left lt,ho,bind_ok,hu,hd,bind_ok]
  · simp [ed,eu,Slice.len,ol,ep]
  · rw [ep] at eo; exact eo

theorem take_blocks (a : State) (n : Nat) :
    (XofState.takeBytes ⟨136,a,0⟩ (136*(n+1))).2.pos = 136 := by
  induction n generalizing a with
  | zero =>
    rw [take_inside _ _ _ (by decide)]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,take_add,take_inside _ _ _ (by decide)]
    have e : XofState.takeBytes ⟨136,a,136⟩ (136*(k+1)) =
        XofState.takeBytes ⟨136,keccakF1600 a,0⟩ (136*(k+1)) := by
      generalize hn : 136*(k+1) = m
      cases m with
      | zero => omega
      | succ m => rfl
    dsimp only
    rw [e,ih]

end MlRelease.Sponge
