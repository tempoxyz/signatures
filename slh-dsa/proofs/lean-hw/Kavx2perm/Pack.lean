import Kavx2perm.Funs
import Keccakasm.Registers
import Slhdsa.Proofs.Keccak
open Aeneas Aeneas.Std Result ControlFlow Spec.Keccak
namespace slhdsa.Kavx2perm
open KeccakRegisters Kavx2permRust
open Kavx2permRust.shake256.parallel
abbrev Row := avx2.V
abbrev Rows := Array Row 25#usize
instance : Inhabited Row := ⟨⟨fun _ => 0,fun _ => 0⟩⟩
def atLane (x : Row) (j : Fin 8) : Lane :=
  if h : j.val<4 then x.lo ⟨j.val,h⟩ else x.hi ⟨j.val-4,by omega⟩
def lane (s : Rows) (j : Fin 8) : State :=
  _root_.Array.ofFn (n := 25) (fun i => atLane s.val[i.val]! j)
def view (m : Matrix 8#usize) (j : Fin 8) : State :=
  _root_.Array.ofFn (n := 25) fun i => m.val[i.val]!.val[j.val]!.bv

theorem pack (s : Matrix 8#usize) :
    core.array.from_fn 25#usize avx2.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeV s
      ⦃ out => ∀ j, lane out j = view s j ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 25#usize _ _
    (fun i (v : Row) => ∀ j : Fin 8, atLane v j = s.val[i]!.val[j.val]!.bv) ?_)
  · intro out h j
    unfold lane view
    congr 1
    funext i
    simpa only [Array.getElem!_Nat_eq] using h i.val i.isLt j
  intro k hk
  unfold avx2.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeV
  simp only [avx2.permute.closure.Insts.CoreOpsFunctionFnMutTupleUsizeV.call_mut]
  step as ⟨row,hr⟩
  step*
  unfold core.core_arch.x86.avx._mm256_setr_epi64x
  simp only [bind_ok]
  step*
  have hs : (↑s : List (Array U64 8#usize))[k.val]! = row := by
    rw [hr, getElem!_pos _ _ (by simpa using hk)]
  rw [hs]
  intro j
  fin_cases j <;> simp [atLane, *, UScalar.hcast_bv_eq, getElem!_pos]
end slhdsa.Kavx2perm
