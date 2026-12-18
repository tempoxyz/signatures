import Chainavx2.Address
import Chainavx2.Registers
open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.Avx2.Chain
open ChainAvx2Rust.sha256.x86.avx2

def storeWord (b : Spec.Bytes) (word count : Nat) (v : U32) :=
  b.take (22+4*word) ++ (Spec.toByte v.val 4).take count ++ b.drop (22+4*word+count)

abbrev DigestEnum :=
  core.iter.adapters.enumerate.Enumerate (core.iter.adapters.take.Take
    (core.slice.iter.Iter (Array U32 8#usize)))

/-- Every byte outside the word's selected digest prefix is preserved. -/
theorem word_store_spec (N lane : Usize) (it : DigestEnum)
    (batch : Batch) (digest : DigestWords) (hn : N.val ≤ 32) (hl : lane.val < 8)
    (hslice : it.iter.iter.slice = digest.to_slice)
    (hpos : it.iter.iter.i = it.count.val)
    (hrem : 0 < it.iter.n.val) (hi8 : it.count.val < 8) (hw : 4*it.count.val < N.val) :
    chains_loop0_loop1_loop1_loop0.body N lane it batch ⦃ flow =>
      ∃ next r, flow = cont (next,r) ∧
        next.iter.iter.slice = digest.to_slice ∧
        next.iter.iter.i = it.count.val + 1 ∧
        next.count.val = it.count.val + 1 ∧
        next.iter.n.val = it.iter.n.val - 1 ∧
        (∀ j, j ≠ lane.val → r.val[j]! = batch.val[j]!) ∧
        bytes r.val[lane.val]!.val = storeWord (bytes batch.val[lane.val]!.val)
          it.count.val (min 4 (N.val-4*it.count.val)) (digest.val[it.count.val]!.val[lane.val]!) ⦄ := by
  rcases it with ⟨⟨⟨s, idx⟩, rem⟩, word⟩
  simp only at hslice hpos hrem hi8 hw
  subst s; subst idx
  unfold chains_loop0_loop1_loop1_loop0.body
    core.iter.adapters.enumerate.IteratorEnumerate.next
    core.iter.traits.iterator.IteratorTake
    core.iter.adapters.take.IteratorTake.next
    core.iter.traits.iterator.IteratorSliceIter
    core.slice.iter.IteratorSliceIter.next
  have hrem_ne : ¬ rem.val = 0 := by omega
  have hlt : word.val < digest.to_slice.len.val := by simp [Slice.len, Array.val_to_slice]; omega
  simp only [hrem_ne, ↓reduceIte, dif_pos hlt, lift, bind_ok]
  step as ⟨rem1, hrem1⟩
  step as ⟨word1, hword1⟩
  step as ⟨beginWord, hb⟩
  step as ⟨left, hleft⟩
  let count := core.cmp.impls.OrdUsize.min 4#usize left
  have hc : count.val = min 4 (N.val-4*word.val) := by
    change (if left < 4#usize then left else 4#usize).val = _
    split <;> rename_i h
    · rw [Nat.min_eq_right (by scalar_tac)]; scalar_tac
    · rw [Nat.min_eq_left (by scalar_tac)]; rfl
  step as ⟨pos, hp⟩
  step as ⟨a, back, ha, hback⟩
  step as ⟨stop, hstop⟩
  step as ⟨sub, backA, hsub, hslen, hba⟩
  step as ⟨v, hv⟩
  step as ⟨src, hsrc, hsrcLen⟩
  step as ⟨dst, hd⟩
  all_goals try (change (core.cmp.impls.OrdUsize.min 4#usize left).val = _ at hc; scalar_tac)
  simp only [step_simps, hback, Array.set_val_eq]
  refine ⟨⟨⟨⟨digest.to_slice, word.val + 1⟩, rem1⟩, word1⟩, _, rfl, rfl, rfl, hword1, by omega, ?_, ?_⟩
  · intro j hj; rw [Array.set_val_eq]; exact Avx2.setOther _ _ _ _ (Ne.symm hj)
  rw [Array.set_val_eq, Avx2.setSame _ _ _ (by scalar_tac), hd, hba, bytes_setSlice]
  · have hdig : digest.to_slice[word.val] = digest.val[word.val]! := by
      exact (getElem!_pos digest.to_slice.val word.val (by simp [Array.val_to_slice]; omega)).symm.trans (by simp [Array.val_to_slice])
    have val : v = digest.val[word.val]!.val[lane.val]! := by rw [hv, hdig, ← getElem!_pos]
    have be : bytes (core.num.U32.to_be_bytes v).val = Spec.toByte v.val 4 := by
      simpa [core.num.U32.to_be_bytes, bytes] using Intel.Chain.big_endian v.bv
    have bs : bytes src.val = (Spec.toByte v.val 4).take count.val := by
      rw [hsrc]
      simp only [List.slice, Nat.sub_zero, List.drop_zero, Array.val_to_slice, bytes, List.map_take]
      exact congrArg (List.take count.val) be
    change (core.cmp.impls.OrdUsize.min 4#usize left).val = _ at hc
    rw [bs, show src.val.length = count.val from hsrcLen, ha, ← getElem!_pos, hp, hb, val]
    simp only [storeWord, count, hc]
  · change (core.cmp.impls.OrdUsize.min 4#usize left).val = _ at hc
    scalar_tac

end slhdsa.Avx2.Chain
