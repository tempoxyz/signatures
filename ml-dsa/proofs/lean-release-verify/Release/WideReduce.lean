import Release.WideLane
import Release.Pointwise

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.ntt.kernel.wide module_lattice.algebra
namespace MlRelease.Wide
open Wire DecodeStrict
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Block (α : Type) := Array α 256#usize
abbrev get {α : Type} (a : Block α) (j : Nat) (hj : j < 256) := a.val[j]'(by simp; omega)

/-- Sequential writes preserve each lane until its turn. -/
theorem walk {α : Type} (start : Block α) (run : Usize → Block α → Result (Block α))
    (post : (j : Nat) → j < 256 → α → Prop)
    (stop : ∀ i : Usize, i.val = 256 → ∀ a, run i a = ok a)
    (step : ∀ (i k : Usize) (hi : i.val < 256) (a : Block α),
      Mono.range_next_usize ⟨i,256#usize⟩ = ok (some i,⟨k,256#usize⟩) →
      get a i.val hi = get start i.val hi →
      ∃ v, run i a = run k (a.set i v) ∧ post i.val hi v) :
    ∃ out, run 0#usize start = ok out ∧ ∀ j hj, post j hj (get out j hj) := by
  let inv (n : Nat) (a : Block α) := ∀ j (hj : j < 256),
    if j < n then post j hj (get a j hj) else get a j hj = get start j hj
  have go (rem : Nat) (i : Usize) (a : Block α) (hr : i.val + rem = 256) (ha : inv i.val a) :
      ∃ out, run i a = ok out ∧ inv 256 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 256 := by omega
      exact ⟨a,stop i e a,e ▸ ha⟩
    | succ n ih =>
      have hi : i.val < 256 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 256#usize hi
      obtain ⟨v,hv,ev⟩ := step i k hi a hk (by simpa using ha i.val hi)
      rw [hv]
      apply ih k _ (by omega)
      intro j hj
      by_cases h : i.val = j
      · subst j
        rw [ite_eq_left (by omega)]
        simpa only [get, Array.set_val_eq, List.getElem_set_self] using ev
      · simpa only [get, Array.set_val_eq, List.getElem_set_ne h,
          show (j < k.val) ↔ (j < i.val) by omega] using ha j hj
  obtain ⟨out,ho,eo⟩ := go 256 0#usize start rfl (by simp [inv])
  exact ⟨out,ho,fun j hj => by simpa only [hj,↓reduceIte] using eo j hj⟩

private theorem first (x : Block U64) (hx : ∀ j hj, (get x j hj).val < 2^50) :
    ∃ out, reduce_loop0 ⟨0#usize,256#usize⟩ x (Array.repeat 256#usize 0#u32) = ok out ∧
      ∀ j hj, (correct (get out j hj)).val = (get x j hj).val % Spec.Ntt.q := by
  have hm : reduce.MASK = ok 8388607#u32 := by
    unfold reduce.MASK
    rw [show (1#u32 <<< 23#i32 : Result U32) = ok 8388608#u32 by rfl, bind_ok]; rfl
  have hr : reduce.R23 = ok 8191#u32 := by
    unfold reduce.R23
    rw [show (1#u32 <<< 13#i32 : Result U32) = ok 8192#u32 by rfl, bind_ok]; rfl
  apply walk _ (fun i a => reduce_loop0 ⟨i,256#usize⟩ x a)
    (fun j hj v => (correct v).val = (get x j hj).val % Spec.Ntt.q)
  · intro i ei a
    unfold reduce_loop0
    rw [loop.eq_1]; simp [reduce_loop0.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn _
    obtain ⟨l,m,h,v,hl,hmid,hh,ev,hv⟩ := lane _ (hx i.val hi)
    refine ⟨v,?_,hv⟩
    have step : reduce_loop0.body x ⟨i,256#usize⟩ a = ok (.cont (⟨k,256#usize⟩,a.set i v)) := by
      rw [reduce_loop0.body,hn,Sponge.bind_pair]
      simp only [array_index_ok x i hi,bind_ok,lift,hm,hr,array_index_mut_ok a i hi]
      apply bind_step hl
      apply bind_step hmid
      apply bind_step hh
      rw [← ev]
      unfold reduce.R46 ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
      rfl
    unfold reduce_loop0
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]

private def masks (x : Block U32) : Block U32 :=
  Array.from (x.val.map signMask) (by simp)

private theorem second (x : Block U32) :
    ∃ out, reduce_loop1 ⟨0#usize,256#usize⟩ x (masks x) = ok out ∧
      ∀ j hj, get out j hj = correct (get x j hj) := by
  apply walk x (fun i a => reduce_loop1 ⟨i,256#usize⟩ a (masks x))
    (fun j hj v => v = correct (get x j hj))
  · intro i ei a
    unfold reduce_loop1
    rw [loop.eq_1]; simp [reduce_loop1.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn e
    refine ⟨_,?_,rfl⟩
    have step : reduce_loop1.body (masks x) ⟨i,256#usize⟩ a =
        ok (.cont (⟨k,256#usize⟩,a.set i (correct (get x i.val hi)))) := by
      rw [reduce_loop1.body,hn,Sponge.bind_pair]
      unfold get at e
      simp only [array_index_ok a i hi,array_index_ok (masks x) i hi,lift,array_index_mut_ok a i hi,bind_ok,e]
      simp [ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q,correct,get,masks]
    unfold reduce_loop1
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]

/-- The two passes of wide reduction return the canonical remainder for
every array of 50-bit unsigned accumulators. -/
theorem reduce_refines (x : Block U64) (hx : ∀ j hj, (get x j hj).val < 2^50) :
    ∃ out, reduce x = ok out ∧ ∀ j hj, (get out j hj).val = (get x j hj).val % Spec.Ntt.q := by
  obtain ⟨a,ha,ea⟩ := first x hx
  have hm : Mono.array_from_fn_mut 256#usize
      reduce.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut a = ok (masks a) := by
    apply tabulate
    intro i hi
    simp only [reduce.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut, array_index_ok a i hi,
      bind_ok, core.num.U32.cast_signed, core.num.I32.cast_unsigned, lift, masks, Array.from_val,
      List.getElem_map]
    rfl
  obtain ⟨b,hb,eb⟩ := second a
  refine ⟨b,?_,fun j hj => by rw [eb,ea]⟩
  simp [reduce,Mono.range_into_iter,ha,hm,Mono.identity_mut,hb]

end MlRelease.Wide
