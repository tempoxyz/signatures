import MlReleaseAvx2.Permutation
import Release.Arithmetic
import Release.Parallel
import Release.ByteView

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open keccak.backends.x86.times4 MlRelease.DecodeStrict
namespace MlReleaseAvx2.Keccak
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev Input := Array (Array U64 4#usize) 25#usize

def column (a : Input) (k : Fin 4) : Array U64 25#usize :=
  Array.from (a.val.map fun x => x.val[k.val]'(by simp)) (by simp)

def decode (a : Input) : States := fun k => MlRelease.state (column a k)

theorem registers_get (s : States) (j : Fin 25) :
    (registers s).val[j.val]'(by simp) = pack (fun k => (s k).get j.val) := by
  fin_cases j <;> rfl

theorem load_words (h : Features) (x : Array U64 4#usize) :
    ∃ p, core.ptr.const_ptr.RawPtrConstU64.cast_2 (Array.to_slice x).val = ok p ∧
      core.core_arch.x86.avx._mm256_loadu_si256 p =
        ok (pack fun k => (x.val[k.val]'(by simp)).bv) := by
  have n : 4 ≤ (Array.to_slice x).val.length := by simp
  unfold core.ptr.const_ptr.RawPtrConstU64.cast_2
  rw [dite_eq_left n]
  refine ⟨_,rfl,?_⟩
  simp only [core.core_arch.x86.avx._mm256_loadu_si256,TargetFeature.require,
    TargetFeature.hasAllNames_cons,TargetFeature.hasAllNames_nil,h.avx,Bool.and_true,
    ↓reduceIte,bind_ok,ok.injEq]
  apply pack_ext
  intro k
  unfold wide
  rw [getLane_packLanes _ _ k.isLt (by omega),dite_eq_left k.isLt]
  simp

/-- The generated callback reads 25 rows of four little-endian words. -/
theorem load_refines (h : Features) (a : Input) :
    Mono.array_from_fn_mut 25#usize
      times4_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut a =
        ok (registers (decode a)) := by
  apply MlRelease.tabulate
  intro i hi
  let j : Fin 25 := ⟨i.val,hi⟩
  let x := a.val[i.val]'(by simp;exact hi)
  obtain ⟨p,hp,ep⟩ := load_words h x
  have he : Array.index_usize a i = ok x := array_index_ok _ _ hi
  simp only [times4_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
    he,bind_ok,lift,core.slice.SliceU64.as_ptr,hp,ep,ok.injEq,Prod.mk.injEq,and_true]
  refine Eq.trans ?_ (registers_get (decode a) j).symm
  apply congrArg pack
  funext k
  rw [decode,MlRelease.Sponge.lane _ _ j.isLt]
  simp only [column,Array.from_val,List.getElem_map,x,j]

end MlReleaseAvx2.Keccak
