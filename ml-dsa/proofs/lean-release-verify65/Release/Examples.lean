import Release.Composition
import Release.TestVector

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
namespace MlRelease65
open MlRelease
namespace TestVector

private def fixed (bs : Bytes) (n : Usize) (h : bs.length = n.val) : Array U8 n :=
  Array.from (bs.map fun b => (⟨b.toBitVec⟩ : U8)) (by rw [List.length_map];exact h)

private theorem fixed_wire (bs : Bytes) (n : Usize) (h : bs.length = n.val) :
    wire (fixed bs n h) = bs := by
  rw [wire,fixed,Array.from_val,List.map_map]
  exact List.map_id bs

def key := fixed vector.1 1952#usize lengths.1
def signature := fixed vector.2 3309#usize lengths.2
def message := (Array.make 1#usize [5#u8]).to_slice
def context := (Array.make 0#usize ([] : List U8)).to_slice

theorem spec_accepts :
    verify mlDsa65 (wire key) (Wire.bytes message) (Wire.bytes context) (wire signature) = true := by
  rw [key,signature,fixed_wire,fixed_wire]
  exact accepts

end TestVector

open TestVector

/-- The concrete deterministic signing vector satisfies the reference
sampling premise, not just a short-circuit branch of the verifier. -/
theorem samples_witness : SamplesComplete (wire key) (wire signature) :=
  samples_of_acceptance _ _ _ _ spec_accepts

theorem accept_example : verify65 key message context signature = ok true :=
  verify65_accepts _ _ _ _ spec_accepts

end MlRelease65
