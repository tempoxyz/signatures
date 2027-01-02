import Release.Keccak

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open Spec.Keccak
open ml_dsa_gate_a.keccak.backends.Backend
namespace MlRelease87

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem tabulate {α β : Type} {n : Usize} (call : α → Usize → Result (β × α))
    (a : α) (out : Array β n)
    (h : ∀ (i : Usize) (hi : i.val < n.val), call a i =
      ok (out.val[i.val]'(by rw [out.property]; exact hi), a)) :
    Mono.array_from_fn_mut n call a = ok out := by
  have hu := core.array.from_fn.spec n (Mono.fn_mut call) a
    (fun _ b => b = a) (fun i y => out.val[i]? = some y) rfl (by
      intro i b hi he
      subst b
      change WP.spec (call a i) _
      rw [h i hi, WP.spec_ok]
      exact ⟨List.getElem?_eq_getElem (by rw [out.property]; exact hi), rfl⟩)
  unfold Mono.array_from_fn_mut
  generalize core.array.from_fn n (Mono.fn_mut call) a = r at hu ⊢
  cases r with
  | ret b =>
    have hb := (WP.spec_ok b).mp hu
    apply congrArg Result.ok
    apply Std.Array.ext
    apply List.ext_getElem
    · rw [b.property, out.property]
    intro j hj ho
    exact Option.some.inj ((hb j hj).symm.trans (List.getElem?_eq_getElem ho))
  | vis e k => exact False.elim ((WP.spec_vis e k).mp hu)
  | div => exact False.elim (WP.spec_div.mp hu)

theorem read_element {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

end MlRelease87
