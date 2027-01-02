import Release.WordFold

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak SlhSignRelease.Sponge
open slh_dsa_gate_b.keccak.backends.soft slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open direct.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhSignRelease.Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def parts (s : Slice Node) (i : Nat) : Parts := ⟨⟨s,i⟩, Mono.ha_as_slice⟩

theorem node_step (s : Slice Node) (i : Nat) (hi : i < s.val.length)
    (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize),
      call_once_loop1.body keccak_p a p ⟨s,i⟩ Mono.ha_as_slice =
        ok (.cont (b, q, ⟨s,i+1⟩, Mono.ha_as_slice)) ∧
      q.val < 17 ∧ (s.val[i].val.map Wire.byte).foldl (absorbByte 136) (state a, 8*p.val) =
        (state b, 8*q.val) := by
  have hn : Mono.map_next (parts s i) =
      ok (some s.val[i].to_slice, parts s (i+1)) := by
    unfold Mono.map_next core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next parts
    dsimp only
    rw [iter_next s i hi, bind_pair]
    simp only [BuiltinFnMut,Mono.ha_as_slice,bind_ok]; rfl
  obtain ⟨cs,r,hc,ec⟩ := chunks s.val[i].to_slice (by simp)
  rw [Array.val_to_slice] at ec
  obtain ⟨b,q,hb,hq,eb⟩ := part_fold (parts s (i+1)) cs a p hp
  rw [ec] at eb
  refine ⟨b,q,?_,hq,eb⟩
  erw [call_once_loop1.body, hn, bind_pair]
  dsimp only
  erw [hc, bind_pair,
     core.slice.Slice.iter,
    bind_ok, hb, bind_ok]
  rfl

theorem nodes_fold (s : Slice Node) (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (b : Buffer) (q : Usize),
      call_once_loop1 keccak_p a p ⟨s,0⟩ Mono.ha_as_slice = ok (b,q) ∧ q.val < 17 ∧
      ((s.val.flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
        (state a, 8*p.val) = (state b, 8*q.val) := by
  have go (i n : Nat) (hi : i+n = s.val.length) (a : Buffer) (p : Usize) (hp : p.val < 17) :
      ∃ (b : Buffer) (q : Usize),
        call_once_loop1 keccak_p a p ⟨s,i⟩ Mono.ha_as_slice = ok (b,q) ∧ q.val < 17 ∧
        (((s.val.drop i).flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
          (state a, 8*p.val) = (state b, 8*q.val) := by
    induction n generalizing i a p with
    | zero =>
      obtain rfl : i = s.val.length := by omega
      have hn : Mono.map_next
          (parts s s.val.length) = ok (none, parts s s.val.length) := by
        unfold Mono.map_next core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next parts
        dsimp only
        rw [iter_end, bind_ok]; rfl
      have done : call_once_loop1.body keccak_p a p ⟨s,s.val.length⟩ Mono.ha_as_slice =
          ok (.done (a,p)) := by
        erw [call_once_loop1.body, hn, bind_ok]; rfl
      refine ⟨a,p,?_,hp,by simp⟩
      unfold call_once_loop1
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ n ih =>
      have h : i < s.val.length := by omega
      obtain ⟨mid,k,he,hk,em⟩ := node_step s i h a p hp
      obtain ⟨b,q,hb,hq,eb⟩ := ih (i+1) (by omega) mid k hk
      refine ⟨b,q,?_,hq,?_⟩
      · unfold call_once_loop1 at hb ⊢
        rw [loop.eq_1]; dsimp only; rw [he,bind_ok]; exact hb
      · rw [List.drop_eq_getElem_cons h, List.flatMap_cons, List.map_append, List.foldl_append, em, eb]
  exact go 0 s.val.length (by simp) a p hp

/-- Both scalar T monomorphizations execute the same word loops, including
the scalar permutation at every intervening rate boundary. -/
theorem t_words_refines (addr : Slice U8) (s : Slice Node) (a : Buffer) (p : Usize)
    (hp : p.val < 17) (ha : addr.val.length = 32) :
    ∃ (cs : Slice Chunk) (r : Slice U8) (mid : Buffer) (k : Usize) (b : Buffer) (q : Usize),
      core.slice.Slice.as_chunks 8#usize addr = ok (cs,r) ∧
      call_once_loop0 ⟨cs,0⟩ keccak_p a p = ok (mid,k) ∧
      call_once_loop1 keccak_p mid k ⟨s,0⟩ Mono.ha_as_slice = ok (b,q) ∧
      direct.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once_loop0
        ⟨cs,0⟩ keccak_p a p = ok (mid,k) ∧
      direct.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once_loop1
        keccak_p mid k ⟨s,0⟩ Mono.ha_as_slice = ok (b,q) ∧ q.val < 17 ∧
      (Wire.bytes addr ++ (s.val.flatMap Array.val).map Wire.byte).foldl (absorbByte 136)
        (state a, 8*p.val) = (state b, 8*q.val) := by
  obtain ⟨cs,r,hc,ec⟩ := chunks addr (by simp [ha])
  obtain ⟨mid,k,hm,hk,em⟩ := address_fold cs a p hp
  obtain ⟨b,q,hb,hq,eb⟩ := nodes_fold s mid k hk
  refine ⟨cs,r,mid,k,b,q,hc,hm,hb,hm,hb,hq,?_⟩
  rw [ec] at em
  rw [List.foldl_append, Wire.bytes, em, eb]

end SlhSignRelease.Direct
