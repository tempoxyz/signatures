import Chainavx2.Batch
open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.Avx2.Chain
open ChainAvx2Rust.sha256.x86.avx2

abbrev Groups := Slice Batch

theorem finished_spec (N off : Usize) (starts ends : Slice U32) (iv : EightRegs) (lengths : Array U32 8#usize)
    (stop : U32) (batch : Batch) (hn : N.val ≤ 32) (hs : off.val+8 ≤ starts.length)
    (ranges : ∀ j < 8, lengths.val[j]!.val = ends.val[off.val+j]!.val-starts.val[off.val+j]!.val)
    (longest : ∀ j : Fin 8, lengths.val[j.val]!.val ≤ stop.val) :
    chains_loop0_loop1 N ⟨0#u32,stop⟩ starts iv off batch lengths ⦃ r =>
      ∀ j : Fin 8, bytes r.val[j.val]!.val = runBlock N.val (X86.stateWords (laneState iv j))
        (bytes batch.val[j.val]!.val) starts.val[off.val+j.val]!.val ends.val[off.val+j.val]!.val ⦄ := by
  apply WP.spec_mono (batch_steps_spec N off starts iv lengths stop batch hn hs ?_)
  · intro r h j
    have eq := h j
    dsimp only at eq
    rw [eq,Nat.min_eq_right (longest j),ranges j.val j.isLt]
    unfold runBlock
    rw [show starts.val[off.val+j.val]!.val + (ends.val[off.val+j.val]!.val - starts.val[off.val+j.val]!.val) -
        starts.val[off.val+j.val]!.val = ends.val[off.val+j.val]!.val - starts.val[off.val+j.val]!.val by omega]
  · intro j hj
    rw [ranges j hj]
    have a := starts.val[off.val+j]!.hmax
    have b := ends.val[off.val+j]!.hmax
    change _ < 4294967296 at a b
    rw [U32.max_eq]
    omega

def GroupPrefix (N : Usize) (iv : EightRegs) (starts ends : Slice U32) (before after : Groups) (count : Nat) :=
  after.length = before.length ∧ ∀ g < before.length, ∀ j : Fin 8, bytes after.val[g]!.val[j.val]!.val =
    if g < count then runBlock N.val (X86.stateWords (laneState iv j)) (bytes before.val[g]!.val[j.val]!.val)
      starts.val[8*g+j.val]!.val ends.val[8*g+j.val]!.val else bytes before.val[g]!.val[j.val]!.val

theorem groups_spec (N : Usize) (iv : EightRegs) (starts ends : Slice U32) (groups : Groups)
    (hn : N.val ≤ 32) (hs : 8*groups.length ≤ starts.length) (he : 8*groups.length ≤ ends.length) :
    chains_loop0 N ⟨groups, 0⟩ (fun im => im) starts ends iv 0#usize ⦃ im =>
      GroupPrefix N iv starts ends groups im.slice groups.length ⦄ := by
  unfold chains_loop0
  apply loop.spec_decr_nat
    (measure := fun p : core.slice.iter.IterMut Batch × (core.slice.iter.IterMut Batch → core.slice.iter.IterMut Batch) × Usize =>
      groups.length - p.1.i)
    (inv := fun p => p.1.slice = groups ∧ p.1.i ≤ groups.length ∧ p.2.2.val = 8 * p.1.i ∧
      ∀ fin : core.slice.iter.IterMut Batch, fin.slice.length = groups.length →
        (p.2.1 fin).slice.length = groups.length ∧
        ∀ g < groups.length, ∀ j : Fin 8,
          bytes (p.2.1 fin).slice.val[g]!.val[j.val]!.val =
            if g < p.1.i then
              runBlock N.val (X86.stateWords (laneState iv j)) (bytes groups.val[g]!.val[j.val]!.val)
                starts.val[8*g+j.val]!.val ends.val[8*g+j.val]!.val
            else bytes fin.slice.val[g]!.val[j.val]!.val)
  · rintro ⟨it, back, off⟩ ⟨hslice, hi, hoff, hback⟩
    simp only at hslice hi hoff hback
    unfold chains_loop0.body
    step with core.slice.iter.IteratorIterMut.next.spec it as ⟨o, it1, nb, hs1, hnb_none, ho⟩
    cases o with
    | none =>
      obtain ⟨hge, hi1⟩ := ho
      simp only [step_simps, hnb_none]
      have hdone : it.i = groups.length := by rw [hslice] at hge; omega
      obtain ⟨hl, hg⟩ := hback it1 (by simp [Slice.length, hs1, hslice])
      refine ⟨hl, fun g hgl j => ?_⟩
      simpa only [hdone, hgl, ↓reduceIte] using hg g hgl j
    | some batch =>
      obtain ⟨hlt, hbatch, hi1, hnb_some⟩ := ho
      rw [hslice] at hlt hbatch
      have bound := starts.property
      step with range_lengths_spec N off starts ends (by omega) (by omega) as ⟨lens, ranges⟩
      simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok]
      step with longest_spec lens.val 0#u32 as ⟨stop, maximum⟩
      have hmax : ∀ j : Fin 8, lens.val[j.val]!.val ≤ stop.val := by
        intro j
        have hmem : lens.val[j.val]! ∈ lens.val := by
          rw [getElem!_pos]; exact List.getElem_mem (by simp)
        exact ((maximum stop.val).mp (le_refl _)).2 _ hmem
      step with finished_spec N off starts ends iv lens stop batch hn (by omega) ranges hmax as ⟨r, done⟩
      have hoff_fit : off.val + 8 ≤ Usize.max := by scalar_tac
      step as ⟨off1, hoff1⟩
      refine ⟨hs1.trans hslice, by omega, by omega, ?_, by omega⟩
      intro fin hfin
      have hfin' : (nb fin (some r)).slice.length = groups.length := by
        rw [hnb_some]; simpa [Slice.length, Slice.setAtNat] using hfin
      obtain ⟨hl, hg⟩ := hback _ hfin'
      refine ⟨hl, fun g hgl j => ?_⟩
      rw [hg g hgl j]
      by_cases hlt_i : g < it.i
      · have hlt1 : g < it1.i := by omega
        simp only [hlt_i, hlt1, ↓reduceIte]
      · rw [if_neg hlt_i, hnb_some]
        by_cases heq_i : g = it.i
        · subst g
          have hlt1 : it.i < it1.i := by omega
          rw [if_pos hlt1]
          have hfin_lt : it.i < fin.slice.val.length := by simp only [Slice.length] at hfin hlt; omega
          have hset : (fin.slice.val.set it.i r)[it.i]! = r := by
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hfin_lt, Option.getD_some]
          simp only [Slice.setAtNat, Slice.from_val, hset]
          rw [done j, hbatch, hoff]
        · have hlt1 : ¬ g < it1.i := by omega
          rw [if_neg hlt1]
          simp only [Slice.setAtNat, Slice.from_val, List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_set_ne (show it.i ≠ g by omega)]
  · refine ⟨rfl, Nat.zero_le _, by simp, fun fin hfin => ⟨hfin, fun g hgl j => by simp⟩⟩

end slhdsa.Avx2.Chain
