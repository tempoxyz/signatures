import MlDsaGateA.T1Group
import MlDsaGateA.Hints

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra
set_option linter.concreteInstances false


def coeffs (p : Polynomial) := (p.val.map (·.val)).toArray

theorem poly_loop (enc : Slice Std.U8) (ys : List UInt8) (off : Nat)
    (henc : enc.val.map byte = (ys.drop off).take 320) (hsize : off + 320 ≤ ys.length)
    (rem : Nat) (i : Usize) (hi : i.val + rem = 64) (out : Polynomial)
    (hp : coeffPrefix out (4*i.val) = pkPrefix ys.toArray off i.val) :
    ∃ res, decode_t1_poly_inline_loop {start := i, «end» := 64#usize} enc out = ok res ∧
      coeffs res = Spec.Fips204.simpleBitUnpack10 ys.toArray off := by
  induction rem generalizing i out with
  | zero =>
    have hv : i.val = 64 := by omega
    refine ⟨out, ?_, ?_⟩
    · unfold decode_t1_poly_inline_loop
      rw [loop]; simp [decode_t1_poly_inline_loop.body, range_next_ge i 64#usize
        (by change ¬ i.val < 64; omega)]
    · rw [hv, pkPrefix_full] at hp
      unfold coeffPrefix at hp
      rw [List.take_of_length_le (by rw [out.property]; decide)] at hp
      exact hp
  | succ rem ih =>
    obtain ⟨i', out', he, hi', hp'⟩ := t1_step enc ys off henc hsize i (by omega) out hp
    obtain ⟨res, hres, hv⟩ := ih i' (by omega) out' hp'
    refine ⟨res, ?_, hv⟩
    unfold decode_t1_poly_inline_loop at hres ⊢
    rw [loop]; dsimp only; rw [he, bind_ok]; exact hres

variable [calls : Calls]

theorem poly_eq (enc : Slice Std.U8) (ys : List UInt8) (off : Nat)
    (henc : enc.val.map byte = (ys.drop off).take 320) (hsize : off + 320 ≤ ys.length)
    (out : Polynomial) :
    ∃ res, decode_t1_poly enc out = ok res ∧
      coeffs res = Spec.Fips204.simpleBitUnpack10 ys.toArray off := by
  have hlen : enc.len = 320#usize := by
    apply UScalar.eq_of_val_eq
    have he := congrArg List.length henc
    simp only [List.length_map, List.length_take, List.length_drop] at he
    simp [Slice.len]; omega
  obtain ⟨res,hr,he⟩ := poly_loop enc ys off henc hsize 64 0#usize rfl out (by simp [coeffPrefix, pkPrefix])
  refine ⟨res, ?_, he⟩
  simp [decode_t1_poly, ml_dsa.ntt.kernel.has_avx512, ml_dsa.ntt.kernel.has_avx2,
    decode_t1_poly_inline, hlen, massert, Mono.range_into_iter, hr]

abbrev Vec (n : Usize) := Array Polynomial n
abbrev Range := core.ops.range.Range Std.Usize

/-- A loop invariant for the generated vector loops. The step premise is discharged
by unfolding each monomorphization, including the slice and array writes. -/
theorem vector_loop {n w : Usize} (enc : Array Std.U8 w) (ys : List UInt8)
    (hn : n.val ≤ 8) (hw : w.val = n.val * 320)
    (he : enc.val.map byte = ys.drop 32) (hlen : ys.length = 32 + w.val)
    (body : Range → Vec n → Result (ControlFlow (Range × Vec n) (Vec n)))
    (doneCase : ∀ (i : Usize) out, ¬ i.val < n.val →
      body {start := i, «end» := n} out = ok (done out))
    (step : ∀ (i i' : Usize) (out : Vec n) (hil : i.val < n.val) (a b : Usize) (s : Slice Std.U8) (poly : Polynomial),
      Mono.range_next_usize {start := i, «end» := n} = ok (some i, {start := i', «end» := n}) →
      Usize.wrapping_mul 320#usize i = a → Usize.wrapping_add a 320#usize = b →
      Mono.array_index_range enc {start := a, «end» := b} = ok s →
      decode_t1_poly s (out.val[i.val]'(by rw [out.property]; exact hil)) = ok poly →
      body {start := i, «end» := n} out = ok (cont ({start := i', «end» := n}, out.set i poly)))
    (rem : Nat) (i : Usize) (hrem : i.val + rem = n.val) (out : Vec n)
    (hp : ∀ j, (hj : j < i.val) →
      coeffs (out.val[j]'(by rw [out.property]; omega)) =
        Spec.Fips204.simpleBitUnpack10 ys.toArray (32+320*j)) :
    ∃ v, loop (fun (it, v) => body it v) ({start := i, «end» := n}, out) = ok v ∧
      ∀ j, (hj : j < n.val) →
        coeffs (v.val[j]'(by rw [v.property]; exact hj)) =
          Spec.Fips204.simpleBitUnpack10 ys.toArray (32 + 320*j) := by
  induction rem generalizing i out with
  | zero =>
    refine ⟨out, ?_, fun j hj => hp j (by omega)⟩
    rw [loop]; dsimp only; rw [doneCase i out (by omega), bind_ok]
  | succ rem ih =>
    have hil : i.val < n.val := by omega
    obtain ⟨i', hnext, hi'⟩ := range_next_lt i n hil
    obtain ⟨a,ha,hva⟩ := wrapping_mul_ok 320#usize i (by scalar_tac)
    obtain ⟨b,hb,hvb⟩ := wrapping_add_ok a 320#usize (by scalar_tac)
    change a.val = 320 * i.val at hva
    change b.val = a.val + 320 at hvb
    obtain ⟨s,hs,hsv⟩ := array_index_range_ok enc a b (by omega) (by omega)
    have hslice : s.val.map byte = (ys.drop (32 + 320*i.val)).take 320 := by
      rw [hsv, List.map_take, List.map_drop, he, List.drop_drop, show b.val-a.val = 320 by omega, hva]
    obtain ⟨poly,hpoly,hvals⟩ := poly_eq s ys _ hslice (by omega)
      (out.val[i.val]'(by rw [out.property]; exact hil))
    have hbody := step i i' out hil a b s poly hnext ha hb hs hpoly
    obtain ⟨res, hr, hv⟩ := ih i' (by omega) (out.set i poly) (by
      intro j hj
      by_cases h : i.val = j
      · subst j; simpa [List.getElem_set_self] using hvals
      · simpa [List.getElem_set_ne h] using hp j (by omega))
    refine ⟨res, ?_, hv⟩
    rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hr

end MlDsaGateA.DecodeStrict
