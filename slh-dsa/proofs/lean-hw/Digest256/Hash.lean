import Digest256.Block
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Digest
open DigestRust.sha256.x86.avx512
open _root_.core.core_arch.x86

def hashed (seed : List (BitVec 32)) (data : Spec.Bytes) (n : Nat) :=
  (List.range n).foldl (fun st k => Spec.SHA256.compress st (Spec.SHA256.blockAt data k)) seed

private theorem next_hash (seed : List (BitVec 32)) (data : Spec.Bytes) (n : Nat) :
    hashed seed data (n+1) = Spec.SHA256.compress (hashed seed data n) (Spec.SHA256.blockAt data n) := by
  simp [hashed,List.range_succ,List.foldl_append]

theorem hash_spec (N L : Usize) (rows : Slice (Array U8 L)) (mask : U16) (stride : __m512i)
    (init : Array Reg 8#usize) (seed : List (BitVec 32)) (hinit : ∀ j, stateWords (laneState init j) = seed)
    (hm : Mask mask rows.length) (hs : Stride stride L.val) (hn : 0 < rows.length) (hl : L.val % 64 = 0) :
    key_digests_loop N ⟨⟨0#usize,L⟩,64#usize⟩ rows init mask stride Store.control ⦃ r =>
      ∀ j : Fin 16, j.val < rows.length → stateWords (laneState r j) = hashed seed (bytes rows.val[j.val]!.val) (L.val/64) ⦄ := by
  unfold key_digests_loop
  apply loop.spec_decr_nat (measure := fun p : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize) × Array Reg 8#usize =>
      L.val-p.1.iter.start.val)
    (inv := fun p => p.1.iter.end = L ∧ p.1.step_by = 64#usize ∧ p.1.iter.start.val ≤ L.val ∧
      p.1.iter.start.val % 64 = 0 ∧ ∀ j : Fin 16, j.val < rows.length → stateWords (laneState p.2 j) =
        hashed seed (bytes rows.val[j.val]!.val) (p.1.iter.start.val/64))
  · rintro ⟨it,state⟩ ⟨he,hstep,hbound,hdiv,hstate⟩
    simp only at he hstep hbound hdiv hstate
    unfold key_digests_loop.body
    by_cases hlt : it.iter.start.val < it.iter.end.val
    · have hoff : it.iter.start.val + 64 ≤ L.val := by rw [he] at hlt; omega
      step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_some_spec it hlt
        (by rw [hstep]; decide) (by rw [he,hstep]; exact hoff) as ⟨o,it',ho,hstart,hend,hstride⟩
      simp only [ho]
      step with words_spec N L rows mask stride it.iter.start hm hs hn hoff as ⟨w,hw⟩
      have ht0 : Trace state (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) (laneState state) 0 := by simp [Trace]
      step as ⟨mi0, hmi0⟩; step as ⟨c0, hc0⟩
      step with round_spec state mi0 c0 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) 0
        (by simpa only [hc0, ← getElem!_pos] using constants ⟨0, by omega⟩)
        (fun j => by rw [hmi0, ← getElem!_pos, hw 0 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a0, ha0⟩
      have ht1 : Trace a0 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) (laneState state) 1 := by
        intro j; rw [ha0, ht0, List.range_succ, List.foldl_append]; rfl
      step as ⟨mi1, hmi1⟩; step as ⟨c1, hc1⟩
      step with round_spec a0 mi1 c1 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) 1
        (by simpa only [hc1, ← getElem!_pos] using constants ⟨1, by omega⟩)
        (fun j => by rw [hmi1, ← getElem!_pos, hw 1 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a1, ha1⟩
      have ht2 : Trace a1 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) (laneState state) 2 := by
        intro j; rw [ha1, ht1, List.range_succ, List.foldl_append]; rfl
      step as ⟨mi2, hmi2⟩; step as ⟨c2, hc2⟩
      step with round_spec a1 mi2 c2 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) 2
        (by simpa only [hc2, ← getElem!_pos] using constants ⟨2, by omega⟩)
        (fun j => by rw [hmi2, ← getElem!_pos, hw 2 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a2, ha2⟩
      have ht3 : Trace a2 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) (laneState state) 3 := by
        intro j; rw [ha2, ht2, List.range_succ, List.foldl_append]; rfl
      step as ⟨mi3, hmi3⟩; step as ⟨c3, hc3⟩
      step with round_spec a2 mi3 c3 (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) 3
        (by simpa only [hc3, ← getElem!_pos] using constants ⟨3, by omega⟩)
        (fun j => by rw [hmi3, ← getElem!_pos, hw 3 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨pr, hpr_step⟩
      have hpr : Trace pr (fun j => Spec.SHA256.schedule (laneBlock rows j it.iter.start.val)) (laneState state) 4 := by
        intro j; rw [hpr_step, ht3, List.range_succ, List.foldl_append]; rfl
      step with compress_block_spec state pr w _ hpr hw as ⟨r,hr⟩
      have hinc : it'.iter.start.val = it.iter.start.val+64 := by rw [hstart,hstep]; rfl
      refine ⟨hend.trans he,hstride.trans hstep,by omega,by omega,?_,by omega⟩
      intro j hj
      rw [hr,hstate j hj, show it'.iter.start.val/64 = it.iter.start.val/64+1 by omega,next_hash]
      simp [laneBlock,hj,Spec.SHA256.blockAt,List.slice,show 64*(it.iter.start.val/64) = it.iter.start.val by omega]
    · step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_none_spec it (by omega) as ⟨o,it',ho,hit⟩
      simp only [ho,step_simps]
      have heq : it.iter.start.val = L.val := by rw [he] at hlt; omega
      simpa [heq] using hstate
  · simp [hashed,hinit]

#print axioms hash_spec
end slhdsa.X86.Digest
