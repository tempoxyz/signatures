import SlhDsaGateA.Lanes.Template

namespace SlhDsaGateA.Lanes
open Aeneas Aeneas.Std Result slh_dsa_lanes.hashes.shake
open Spec.Keccak Spec.Fips205

set_option maxRecDepth 800
set_option maxHeartbeats 800000
/-- A single extracted template can be reused at every step of Algorithm 5.
The fold, permutation and squeeze here belong to the specification, not
to the Rust lane scheduler. -/
theorem template_chain_refines_fips205 (seed x : Bytes) (a : Adrs) (start steps : Nat)
    (hseed : seed.length = 16) (hx : x.length = 16) :
    ∃ t, template (seedWords seed) 2#usize 2#usize = ok t ∧
      (List.range steps).foldl (fun v j => finish t { a with word3 := start + j } v) x =
        Spec.Fips205.chain shake_128s x start steps seed a := by
  obtain ⟨t, ht, _⟩ := template_refines_fips205 seed a x hseed (.inl hx)
  rw [ite_eq_left hx] at ht
  refine ⟨t, ht, ?_⟩
  have squeeze_len (s : State) (pos n : Nat) : (squeeze 136 s pos n).length = n := by
    induction n generalizing s pos with
    | zero => rfl
    | succ n ih => simp only [squeeze, List.length_cons, ih]
  have fx (v : Bytes) (h : v.length = 16) (addr : Adrs) :
      finish t addr v = F shake_128s seed addr v := by
    obtain ⟨u, hu, _, hf⟩ := template_refines_fips205 seed addr v hseed (.inl h)
    rw [ite_eq_left h, ht] at hu
    rw [ite_eq_left h] at hf
    rw [Result.ok_injective hu]
    exact hf
  have len (v : Bytes) (addr : Adrs) : (F shake_128s seed addr v).length = 16 :=
    squeeze_len (finalize 136 31 (absorb 136 (seed ++ addr.bytes ++ v))) 0 16
  have go (js : List Nat) (v : Bytes) (h : v.length = 16) :
      js.foldl (fun z j => finish t {a with word3 := start + j} z) v =
      js.foldl (fun z j => F shake_128s seed {a with word3 := start + j} z) v := by
    induction js generalizing v with
    | nil => simp only [List.foldl_nil]
    | cons j js ih =>
      simp only [List.foldl_cons, fx v h]
      exact ih (F shake_128s seed {a with word3 := start + j} v) (len v _)
  exact go (List.range steps) x hx

end SlhDsaGateA.Lanes
