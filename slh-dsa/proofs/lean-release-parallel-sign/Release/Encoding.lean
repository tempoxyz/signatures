import Release.Signing

open Aeneas Aeneas.Std slh_dsa_gate_b Spec.Fips205
open SlhSignRelease SlhSignRelease.Direct
namespace SlhParallel
set_option maxHeartbeats 1500000

theorem node_injective (x y : Node) (h : Split.bytes x = Split.bytes y) : x = y := by
  apply Std.Array.ext
  apply (List.map_inj_right (f := Wire.byte) ?_).mp h
  intro a b hab
  exact UScalar.eq_of_val_eq (congrArg UInt8.toNat hab)

theorem sequence_injective {α : Type} {n : Usize} (f : α → Bytes) (size : Nat)
    (fixed : ∀ x, (f x).length = size) (inj : ∀ x y, f x = f y → x = y)
    (u v : Array α n) (h : u.val.flatMap f = v.val.flatMap f) : u = v := by
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  apply inj
  rw [← fixed_chunk u.val f size fixed i hi,← fixed_chunk v.val f size fixed i hj,h]

theorem row_injective (x y : Fors.Row) (h : Fors.encoded x = Fors.encoded y) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change Split.bytes a ++ b.val.flatMap Split.bytes = Split.bytes c ++ d.val.flatMap Split.bytes at h
  obtain ⟨h1,h2⟩ := List.append_inj h (by rw [node_length,node_length])
  rw [node_injective a c h1,sequence_injective Split.bytes 16 node_length node_injective b d h2]

theorem layer_injective (x y : Ht.Layer) (h : xmssBytes x = xmssBytes y) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a.val.flatMap Split.bytes ++ b.val.flatMap Split.bytes =
    c.val.flatMap Split.bytes ++ d.val.flatMap Split.bytes at h
  obtain ⟨h1,h2⟩ := List.append_inj h (by
    rw [flat_length _ _ 16 node_length,flat_length _ _ 16 node_length,Array.property,Array.property])
  rw [sequence_injective Split.bytes 16 node_length node_injective a c h1,
    sequence_injective Split.bytes 16 node_length node_injective b d h2]

/-- The byte observation is injective because every component has fixed width. -/
theorem signature_injective (x y : Sig) (h : signatureBytes x = signatureBytes y) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  change Split.bytes a ++ forsBytes b ++ htBytes c = Split.bytes d ++ forsBytes e ++ htBytes f at h
  obtain ⟨h1,h2⟩ := List.append_inj h (by simp only [List.length_append,node_length,fors_length])
  obtain ⟨hr,hf⟩ := List.append_inj h1 (by rw [node_length,node_length])
  have hl (u : Fors.Row) : (Fors.encoded u).length = 208 := by
    rw [Fors.encoded,List.length_append,node_length,flat_length _ _ 16 node_length,Array.property];rfl
  rw [node_injective a d hr,sequence_injective Fors.encoded 208 hl row_injective b e hf,
    sequence_injective xmssBytes 704 xmss_length layer_injective c f h2]

end SlhParallel
