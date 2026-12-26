import Chainwide.Input
import Leaf256.Input
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Chain
open ChainWideRust.sha256.x86.avx512

theorem broadcast_spec (N : Usize) (st : Array U32 8#usize) :
    core.array.Array.map (chains.closure.Insts.CoreOpsFunctionFnMutTupleU32__m512i N) st ()
      ⦃ a => ∀ i, i < 8 → ∀ j : Fin 16, a.val[i]! j = st.val[i]!.bv ⦄ :=
  Leaf.initial_spec N st

theorem constants : ∀ i : Fin 64, (ChainWideRust.sha256.K.val[i.val]!).bv = Spec.SHA256.K[i.val]! := by
  unfold ChainWideRust.sha256.K Spec.SHA256.K
  decide

def prefixFour (iv : Array Reg 8#usize) (w : Array Reg 16#usize) : Result (Array Reg 8#usize) := do
  let mi ← Array.index_usize w 0#usize
  let i ← Array.index_usize ChainWideRust.sha256.K 0#usize
  let a ← round iv mi i
  let mi1 ← Array.index_usize w 1#usize
  let i1 ← Array.index_usize ChainWideRust.sha256.K 1#usize
  let a1 ← round a mi1 i1
  let mi2 ← Array.index_usize w 2#usize
  let i2 ← Array.index_usize ChainWideRust.sha256.K 2#usize
  let a2 ← round a1 mi2 i2
  let mi3 ← Array.index_usize w 3#usize
  let i3 ← Array.index_usize ChainWideRust.sha256.K 3#usize
  round a2 mi3 i3

theorem prefix_spec (iv : Array Reg 8#usize) (w : Array Reg 16#usize) (blocks : Fin 16 → Spec.Bytes)
    (hw : ∀ k, k < 4 → ∀ j, w.val[k]! j = Spec.SHA256.word (blocks j) (4*k)) :
    prefixFour iv w ⦃ s =>
      Trace s (fun j => Spec.SHA256.schedule (blocks j)) (laneState iv) 4 ⦄ := by
  unfold prefixFour
  have ht0 : Trace iv (fun j => Spec.SHA256.schedule (blocks j)) (laneState iv) 0 := by simp [Trace]
  step as ⟨mi0, hmi0⟩; step as ⟨c0, hc0⟩
  step with round_spec iv mi0 c0 (fun j => Spec.SHA256.schedule (blocks j)) 0
    (by simpa only [hc0, ← getElem!_pos] using constants ⟨0, by omega⟩)
    (fun j => by rw [hmi0, ← getElem!_pos, hw 0 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a0, ha0⟩
  have ht1 : Trace a0 (fun j => Spec.SHA256.schedule (blocks j)) (laneState iv) 1 := by
    intro j; rw [ha0, ht0, List.range_succ, List.foldl_append]; rfl
  step as ⟨mi1, hmi1⟩; step as ⟨c1, hc1⟩
  step with round_spec a0 mi1 c1 (fun j => Spec.SHA256.schedule (blocks j)) 1
    (by simpa only [hc1, ← getElem!_pos] using constants ⟨1, by omega⟩)
    (fun j => by rw [hmi1, ← getElem!_pos, hw 1 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a1, ha1⟩
  have ht2 : Trace a1 (fun j => Spec.SHA256.schedule (blocks j)) (laneState iv) 2 := by
    intro j; rw [ha1, ht1, List.range_succ, List.foldl_append]; rfl
  step as ⟨mi2, hmi2⟩; step as ⟨c2, hc2⟩
  step with round_spec a1 mi2 c2 (fun j => Spec.SHA256.schedule (blocks j)) 2
    (by simpa only [hc2, ← getElem!_pos] using constants ⟨2, by omega⟩)
    (fun j => by rw [hmi2, ← getElem!_pos, hw 2 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a2, ha2⟩
  have ht3 : Trace a2 (fun j => Spec.SHA256.schedule (blocks j)) (laneState iv) 3 := by
    intro j; rw [ha2, ht2, List.range_succ, List.foldl_append]; rfl
  step as ⟨mi3, hmi3⟩; step as ⟨c3, hc3⟩
  step with round_spec a2 mi3 c3 (fun j => Spec.SHA256.schedule (blocks j)) 3
    (by simpa only [hc3, ← getElem!_pos] using constants ⟨3, by omega⟩)
    (fun j => by rw [hmi3, ← getElem!_pos, hw 3 (by omega), slhdsa.schedule_lt16 _ _ (by omega)]) as ⟨a3, ha3⟩
  intro j; rw [ha3, ht3, List.range_succ, List.foldl_append]; rfl

end slhdsa.X86.Chain
