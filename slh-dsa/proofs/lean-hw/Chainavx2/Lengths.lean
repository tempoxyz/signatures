import Chainavx2.Funs
import Chainvectors.Save
open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.Avx2.Chain
open ChainAvx2Rust.sha256.x86.avx2

/-- The extracted scheduler uses exactly the longest of the eight unsigned ranges. -/
theorem longest_spec (iter : core.array.iter.IntoIter U32 8#usize) (acc : U32) :
    chains_loop0_loop0 iter acc ⦃ out =>
      ∀ cap : Nat, out.val ≤ cap ↔ acc.val ≤ cap ∧ ∀ x ∈ iter, x.val ≤ cap ⦄ := by
  unfold chains_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : List U32 × U32 => p.1.length)
    (inv := fun p => ∀ cap : Nat, p.2.val ≤ cap ∧ (∀ x ∈ p.1, x.val ≤ cap) ↔
      acc.val ≤ cap ∧ ∀ x ∈ iter, x.val ≤ cap)
  · rintro ⟨xs, cur⟩ inv
    simp only at inv
    unfold chains_loop0_loop0.body
    cases xs with
    | nil =>
      simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok, step_simps]
      intro cap
      simpa using inv cap
    | cons x rest =>
      simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        lift, bind_ok, step_simps]
      refine ⟨fun cap => ?_, by simp⟩
      have mx : (core.cmp.impls.OrdU32.max cur x).val = max cur.val x.val := by
        unfold core.cmp.impls.OrdU32.max
        split <;> rename_i h
        · exact (Nat.max_eq_left (by scalar_tac)).symm
        · exact (Nat.max_eq_right (by scalar_tac)).symm
      rw [mx, Nat.max_le, ← inv cap]
      constructor
      · rintro ⟨⟨hc, hx⟩, hr⟩
        exact ⟨hc, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact hx; exact hr y hy⟩
      · rintro ⟨hc, hall⟩
        exact ⟨⟨hc, hall x List.mem_cons_self⟩, fun y hy => hall y (List.mem_cons_of_mem x hy)⟩
  · intro cap; rfl

theorem range_lengths_spec (N off : Usize) (starts ends : Slice U32)
    (hs : off.val + 8 ≤ starts.length) (he : off.val + 8 ≤ ends.length) :
    core.array.from_fn 8#usize (chains.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 N) (ends,off,starts)
      ⦃ a => ∀ j, j < 8 → a.val[j]!.val = ends.val[off.val+j]!.val - starts.val[off.val+j]!.val ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 8#usize (chains.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 N) (ends,off,starts)
    (fun j (x : U32) => x.val = ends.val[off.val+j]!.val - starts.val[off.val+j]!.val) ?_)
  · intro a h j hj; simpa only [Array.getElem!_Nat_eq] using h j hj
  intro i hi
  change i.val < 8 at hi
  dsimp only
  unfold chains.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  have bound := starts.property
  step as ⟨pos,hp⟩
  step as ⟨stop,hstop⟩
  step as ⟨start,hstart⟩
  simp only [lift,bind_ok,step_simps]
  constructor
  · have small : stop.val-start.val < 2^32 := by have := stop.bv.isLt; change stop.val < 2^32 at this; omega
    change (BitVec.ofNat 32 (max 0 (stop.val-start.val))).toNat = _
    rw [Nat.zero_max,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,hstop,hstart,← getElem!_pos,← getElem!_pos,hp]
  · rfl

end slhdsa.Avx2.Chain
