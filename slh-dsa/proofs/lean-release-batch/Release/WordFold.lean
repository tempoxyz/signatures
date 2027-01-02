import Release.Absorb

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Keccak SlhRelease.Sponge
open slh_dsa_gate_a.keccak.backends.soft slh_dsa_gate_a.slh_dsa.hashes.shake
open slh_dsa_gate_a.slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open direct.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhRelease.Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Chunk := Array U8 8#usize
abbrev Node := Array U8 16#usize
abbrev WordIter := core.slice.iter.Iter Chunk
abbrev NodeIter := core.slice.iter.Iter Node
abbrev Parts := core.iter.adapters.map.Map NodeIter (Node → Result (Slice U8))

theorem chunks (s : Slice U8) (h : s.val.length % 8 = 0) :
    ∃ (cs : Slice Chunk) (r : Slice U8), core.slice.Slice.as_chunks 8#usize s = ok (cs,r) ∧
      (cs.val.flatMap Array.val) = s.val := by
  obtain ⟨⟨cs,r⟩, he, hl, hr, hv⟩ := success (core.slice.Slice.as_chunks.spec 8#usize s (by decide))
  simp only [Slice.length, show (8#usize).val = 8 by rfl] at hl hr
  have e : r.val = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨cs, r, he, by simpa only [e, List.append_nil] using hv⟩

theorem xor_word (a : Buffer) (p : Usize) (x : Chunk) (hp : p.val < 17) :
    ∃ (v : U64) (back : U64 → Buffer),
      Array.index_usize a p = ok v ∧ Array.index_mut_usize a p = ok (v, back) ∧
      state (back (v ^^^ core.num.U64.from_le_bytes x)) = mix (state a) (8*p.val) x.val := by
  obtain ⟨v, hv, ev⟩ := success (Array.index_usize_spec a p (by simp; omega))
  refine ⟨v, a.set p, hv, ?_, ?_⟩
  · rw [Array.index_mut_usize, hv, bind_tc_ok]
  apply atByte_ext
  intro j hj
  have hl : x.val.length = 8 := by simp
  rw [mix_get _ _ _ (by omega) _ hj]
  unfold atByte
  rw [lane _ _ (by omega), lane _ _ (by omega)]
  simp only [Array.set_val_eq]
  by_cases eq : j / 8 = p.val
  · rw [dite_eq_left (by omega)]
    simp only [eq, List.getElem_set_self, ← ev, show j - 8*p.val = j%8 by omega]
    change octet (v.bv ^^^ (core.num.U64.from_le_bytes x).bv) _ = _
    rw [← fromByte _ _ (by omega)]
    simp [octet, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]
  · rw [dite_eq_right (by omega), List.getElem_set_ne (by omega)]

/-- The two extracted inner loops differ only in the values returned at exhaustion. -/
def wordBody {β : Type} (finish : Buffer → Usize → β)
    (it : WordIter) (a : Buffer) (p : Usize) :
    Result (ControlFlow (WordIter × Buffer × Usize) β) := do
  let (o, it') ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => ok (.done (finish a p))
  | some x =>
    let w ← lift (core.num.U64.from_le_bytes x)
    let v ← Array.index_usize a p
    let u ← lift (v ^^^ w)
    let (_, back) ← Array.index_mut_usize a p
    let q ← lift (p.wrapping_add 1#usize)
    if q = RATE then
      let a' ← keccak_p (back u)
      ok (.cont (it', a', 0#usize))
    else ok (.cont (it', back u, q))

theorem iter_next {α : Type} (s : Slice α) (i : Nat) (hi : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i], ⟨s,i+1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, hi]
  exact Slice.getElem_Nat_eq s i hi

theorem iter_end {α : Type} (s : Slice α) :
    core.slice.iter.IteratorSliceIter.next ⟨s,s.val.length⟩ = ok (none, ⟨s,s.val.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len]

theorem word_step {β : Type} (finish : Buffer → Usize → β) (s : Slice Chunk)
    (i : Nat) (hi : i < s.val.length) (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize), wordBody finish ⟨s,i⟩ a p = ok (.cont (⟨s,i+1⟩, b, q)) ∧
      q.val < 17 ∧ (s.val[i].val.map Wire.byte).foldl (absorbByte 136) (state a, 8*p.val) =
        (state b, 8*q.val) := by
  obtain ⟨v, back, hv, hb, he⟩ := xor_word a p s.val[i] hp
  obtain ⟨q, hq, eq⟩ := Wire.wrapping_add_ok p 1#usize (by scalar_tac)
  have hl : s.val[i].val.length = 8 := by simp
  rw [wordBody,  iter_next s i hi,
    bind_pair, fold_mix _ _ _ (by omega) (by omega), ← he]
  simp only [lift, hv, hb, bind_ok, hq, RATE]
  simp only [show (1#usize).val = 1 by rfl] at eq
  by_cases h : q = 17#usize
  · have h' : q.val = 17 := by rw [h]; rfl
    refine ⟨words (keccakF1600 (state (back (v ^^^ core.num.U64.from_le_bytes s.val[i])))),
      0#usize, ?_, by decide, ?_⟩
    · change (if q = 17#usize then Std.bind (keccak_p _) _ else _) = _
      rw [ite_eq_left h, keccak_soft_refines, bind_ok]
    · rw [ite_eq_left (by omega), state_words]; rfl
  · have h' : q.val ≠ 17 := fun e => h (UScalar.eq_of_val_eq e)
    refine ⟨back (v ^^^ core.num.U64.from_le_bytes s.val[i]), q, ?_, by omega, ?_⟩
    · change (if q = 17#usize then _ else ok _) = _
      rw [ite_eq_right h]
    · rw [ite_eq_right (by omega), show 8*p.val+s.val[i].val.length = 8*q.val by omega]

theorem word_fold {β : Type} (finish : Buffer → Usize → β) (s : Slice Chunk)
    (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize),
      loop (fun (it,u,k) => wordBody finish it u k) (⟨s,0⟩,a,p) = ok (finish b q) ∧
      q.val < 17 ∧ ((s.val.flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
        (state a, 8*p.val) = (state b, 8*q.val) := by
  have go (i n : Nat) (hi : i+n = s.val.length) (a : Buffer) (p : Usize) (hp : p.val < 17) :
      ∃ (b : Buffer) (q : Usize),
        loop (fun (it,u,k) => wordBody finish it u k) (⟨s,i⟩,a,p) = ok (finish b q) ∧
        q.val < 17 ∧ (((s.val.drop i).flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
          (state a, 8*p.val) = (state b, 8*q.val) := by
    induction n generalizing i a p with
    | zero =>
      obtain rfl : i = s.val.length := by omega
      have done : wordBody finish ⟨s,s.val.length⟩ a p = ok (.done (finish a p)) := by
        rw [wordBody,
          iter_end, bind_ok]; rfl
      refine ⟨a,p,?_,hp,by simp⟩
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ n ih =>
      have h : i < s.val.length := by omega
      obtain ⟨mid,k,he,hk,em⟩ := word_step finish s i h a p hp
      obtain ⟨b,q,hb,hq,eb⟩ := ih (i+1) (by omega) mid k hk
      refine ⟨b,q,?_,hq,?_⟩
      · rw [loop.eq_1]; dsimp only; rw [he,bind_ok]; exact hb
      · rw [List.drop_eq_getElem_cons h, List.flatMap_cons, List.map_append, List.foldl_append, em, eb]
  exact go 0 s.val.length (by simp) a p hp

theorem address_fold (s : Slice Chunk) (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize), call_once_loop0 ⟨s,0⟩ keccak_p a p = ok (b,q) ∧
      q.val < 17 ∧ ((s.val.flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
        (state a, 8*p.val) = (state b, 8*q.val) :=
  word_fold Prod.mk s a p hp

theorem part_fold (m : Parts) (s : Slice Chunk) (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize),
      call_once_loop1_loop0 ⟨s,0⟩ keccak_p a p m = ok (b,q,m.iter,m.f) ∧
      q.val < 17 ∧ ((s.val.flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
        (state a, 8*p.val) = (state b, 8*q.val) :=
  word_fold (fun b q => (b,q,m.iter,m.f)) s a p hp

end SlhRelease.Direct
