import MlReleaseAvx2.KeccakLoad

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open MlReleaseAvx2 MlReleaseAvx2.Keccak MlRelease.DecodeStrict
open keccak.backends.x86.times4

namespace Avx2Dispatch
set_option maxHeartbeats 1200000

def row (v : Reg) : Array U64 4#usize :=
  Array.make 4#usize [⟨wide v 0⟩, ⟨wide v 1⟩, ⟨wide v 2⟩, ⟨wide v 3⟩]

def rows (v : Array Reg 25#usize) : Input :=
  Array.from (v.val.map row) (by simp)

/-- The unaligned store writes four words in increasing address order. -/
theorem store_row (h : Features) (x : Array U64 4#usize) (v : Reg) :
    Mono.storeu256_u64 (Array.to_slice x) v = ok (Array.to_slice (row v)) := by
  have len : (Array.to_slice x).val.length = 4 := by simp
  have tail : (Array.to_slice x).val.drop 4 = [] := List.drop_eq_nil_iff.mpr (by omega)
  unfold Mono.storeu256_u64
  simp only [TargetFeature.require,TargetFeature.hasAllNames_cons,TargetFeature.hasAllNames_nil,
    h.avx,Bool.and_self,↓reduceIte,bind_ok,dite_eq_left (by omega : 4 ≤ (Array.to_slice x).val.length),
    tail,List.append_nil]
  apply congrArg Result.ok
  apply Slice.ext
  simp [row,wide]

private theorem write_rows (h : Features) (v : Array Reg 25#usize) (n : Nat) (i : Usize)
    (a : Input) (rem : i.val+n=25)
    (filled : ∀ j (hj : j < i.val), a.val[j]'(by simp;omega) = (rows v).val[j]'(by simp;omega)) :
    times4_lanes_loop ⟨i,25#usize⟩ a v = ok (rows v) := by
  induction n generalizing i a with
  | zero =>
    have e : i.val = 25 := by omega
    have eq : a = rows v := Std.Array.ext _ _ (List.ext_getElem (by simp) (fun j hj _ =>
      filled j (by simpa [e] using hj)))
    have stop : times4_lanes_loop.body v ⟨i,25#usize⟩ a = ok (.done a) := by
      unfold times4_lanes_loop.body
      apply bind_step (MlRelease.Wire.range_next_ge i 25#usize (by change ¬ i.val < 25; omega))
      rfl
    unfold times4_lanes_loop
    rw [loop.eq_1]; dsimp only; rw [stop,bind_ok]; exact congrArg Result.ok eq
  | succ n ih =>
    have hi : i.val < 25 := by omega
    obtain ⟨j,hnext,hj⟩ := MlRelease.Wire.range_next_lt i 25#usize hi
    let x := v.val[i.val]'(by simp;omega)
    let a' := a.set i (row x)
    have step : times4_lanes_loop.body v ⟨i,25#usize⟩ a = ok (.cont (⟨j,25#usize⟩,a')) := by
      have back (old new : Array U64 4#usize) :
          Array.from_slice old (Array.to_slice new) = new := by
        apply Std.Array.ext
        simp [Array.from_slice]
      unfold times4_lanes_loop.body
      apply bind_step hnext
      apply bind_step (array_index_mut_ok a i hi)
      let old := a.val[i.val]'(by simp; omega)
      apply bind_step (show lift (Array.to_slice_mut old) =
        ok (Array.to_slice old,Array.from_slice old) from rfl)
      apply bind_step (array_index_ok v i hi)
      apply bind_step (store_row h old x)
      exact congrArg (fun z => ok (ControlFlow.cont (β := Input)
        ((⟨j,25#usize⟩ : core.ops.range.Range Usize),a.set i z))) (back old (row x))
    have filled' : ∀ k (_ : k < j.val), a'.val[k]'(by simp;omega) = (rows v).val[k]'(by simp;omega) := by
      intro k hk
      simp only [a',Array.set_val_eq]
      by_cases he : i.val = k
      · subst k
        simp [rows,x]
      · rw [List.getElem_set_ne he]
        exact filled k (by omega)
    have rest := ih j a' (by omega) filled'
    unfold times4_lanes_loop at rest ⊢
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact rest

/-- Load, 24 Keccak rounds on four independent inputs, and all 25 mutable stores. -/
theorem p1600_avx2_lanes_refines (h : Features) (sse : target_feature_enabled "sse2" = true)
    (a : Input) :
    p1600_avx2_lanes a =
      ok (rows (registers fun k => Spec.Keccak.keccakF1600 (decode a k))) := by
  simp only [p1600_avx2_lanes,h.avx2,massert,↓reduceIte,bind_ok,times4_lanes,
    load_refines h,permute_refines h sse,Mono.range_into_iter,keccak.consts.PLEN]
  exact write_rows h _ 25 0#usize a rfl (by simp)

private theorem row_get (v : Reg) (k : Fin 4) :
    ((row v).val[k.val]'(by simp)).bv = wide v k.val := by
  fin_cases k <;> rfl

theorem output_word (s : States) (j : Fin 25) (k : Fin 4) :
    (((rows (registers s)).val[j.val]'(by simp)).val[k.val]'(by simp)).bv = (s k).get j.val := by
  simp only [rows,Array.from_val,List.getElem_map]
  apply (row_get _ k).trans
  rw [registers_get s j]
  exact project _ k

theorem output_column (s : States) (k : Fin 4) :
    column (rows (registers s)) k = MlRelease.words (s k) := by
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  intro i hi _
  have ht : i < 25 := by simpa using hi
  have word := output_word s ⟨i,ht⟩ k
  have scalar := MlRelease.Sponge.lane (MlRelease.words (s k)) i ht
  rw [MlRelease.state_words] at scalar
  apply UScalar.eq_of_val_eq
  simp only [column,Array.from_val,List.getElem_map]
  exact congrArg BitVec.toNat (word.trans scalar)

/-- Equality against four actual extracted scalar permutations, including
the wrapper's loads and stores, not just its register permutation. -/
theorem p1600_avx2_lanes_agrees (h : Features) (sse : target_feature_enabled "sse2" = true)
    (a : Input) : ∃ out, p1600_avx2_lanes a = ok out ∧ ∀ k : Fin 4,
      keccak.backends.soft.keccak_p (column a k) = ok (column out k) := by
  refine ⟨_,p1600_avx2_lanes_refines h sse a,fun k => ?_⟩
  rw [MlRelease.keccak_soft_refines,output_column]
  rfl

open keccak.backends.x86.BackendAvx2Backend.get_par_f1600_lanes.closure

theorem four_way_callback_refines (h : Features) (sse : target_feature_enabled "sse2" = true)
    (a : Input) :
    (do let permute ← keccak.backends.x86.Avx2Backend.Insts.KeccakBackendsBackend.get_par_f1600_lanes
        permute a) = ok (rows (registers fun k => Spec.Keccak.keccakF1600 (decode a k))) := by
  simp only [keccak.backends.x86.Avx2Backend.Insts.KeccakBackendsBackend.get_par_f1600_lanes,
    as_fn,Insts.CoreOpsFunctionFnOnceTupleMutArrayArrayU64425.call_once,
    Insts.CoreOpsFunctionFnMutTupleMutArrayArrayU64425.call_mut,
    Insts.CoreOpsFunctionFnTupleMutArrayArrayU64425.call,p1600_avx2_lanes_refines h sse,bind_ok]
  rfl

end Avx2Dispatch
