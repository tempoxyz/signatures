import MlDsaGateA.ZGroup
import MlDsaGateA.T1

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra
set_option linter.concreteInstances false
variable {p : Spec.Fips204.Params} {bits stride : Usize} {mask : Std.U64} {b : Std.U32}

theorem first_loop (h : ZLayout p bits stride mask b) (enc : Slice Std.U8)
    (ys : List UInt8) (off : Nat)
    (he : enc.val.map byte = (ys.drop off).take p.zPolyBytes) (hl : off+p.zPolyBytes ≤ ys.length)
    (rem : Nat) (i : Usize) (hi : i.val+rem = 64) (out neg : Polynomial)
    (hp : ZPrefixOk p ys off i.val out neg) :
    ∃ o n, unpack_z_coeffs_inline_loop0 {start := i, «end» := 64#usize} enc bits b out mask neg stride =
      ok (o,n) ∧ ZPrefixOk p ys off 64 o n := by
  induction rem generalizing i out neg with
  | zero =>
    have hv : i.val = 64 := by omega
    refine ⟨out,neg,?_,hv ▸ hp⟩
    unfold unpack_z_coeffs_inline_loop0
    rw [loop]; simp [unpack_z_coeffs_inline_loop0.body, range_next_ge i 64#usize
      (by change ¬ i.val < 64; omega)]
  | succ rem ih =>
    obtain ⟨i',o,n,hstep,hi',hp'⟩ := z_step h enc ys off he hl i (by omega) out neg hp
    obtain ⟨r,s,hr,hv⟩ := ih i' (by omega) o n hp'
    refine ⟨r,s,?_,hv⟩
    unfold unpack_z_coeffs_inline_loop0 at hr ⊢
    rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hr

theorem second_loop (neg : Polynomial) (rem : Nat) (i : Usize) (hi : i.val + rem = 256)
    (out : Polynomial) :
    ∃ res, unpack_z_coeffs_inline_loop1 {start := i, «end» := 256#usize} out neg = ok res ∧
      ∀ j (hj : j < 256), res.val[j]'(by rw [res.property]; exact hj) =
        if j < i.val then out.val[j]'(by rw [out.property]; exact hj)
        else adjust (out.val[j]'(by rw [out.property]; exact hj)) (neg.val[j]'(by rw [neg.property]; exact hj)) := by
  induction rem generalizing i out with
  | zero =>
    refine ⟨out, ?_, fun j hj => (ite_eq_left (by omega : j < i.val)).symm⟩
    unfold unpack_z_coeffs_inline_loop1
    rw [loop]; simp [unpack_z_coeffs_inline_loop1.body, range_next_ge i 256#usize
      (by change ¬ i.val < 256; omega)]
  | succ rem ih =>
    have hlt : i.val < 256 := by omega
    obtain ⟨i',hnext,hi'⟩ := range_next_lt i 256#usize hlt
    let o := out.set i (adjust (out.val[i.val]'(by rw [out.property]; exact hlt))
      (neg.val[i.val]'(by rw [neg.property]; exact hlt)))
    have hstep : unpack_z_coeffs_inline_loop1.body neg {start := i, «end» := 256#usize} out =
        ok (cont ({start := i', «end» := 256#usize},o)) := by
      simp [unpack_z_coeffs_inline_loop1.body, hnext, array_index_ok out i hlt, array_index_ok neg i hlt,
        lift, ElemBaseField.new, array_index_mut_ok out i hlt, adjust, o,
        ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q]
    obtain ⟨res,hr,hv⟩ := ih i' (by omega) o
    refine ⟨res,?_,?_⟩
    · unfold unpack_z_coeffs_inline_loop1 at hr ⊢
      rw [loop]; dsimp only; rw [hstep, bind_ok]; exact hr
    · intro j hj
      rw [hv j hj]
      by_cases h : i.val = j
      · subst j; simp [o,hi']
      · simp [o,List.getElem_set_ne h, show (j < i'.val) ↔ (j < i.val) by omega]

theorem corrected_eq (out neg : Polynomial) :
    ∃ res, unpack_z_coeffs_inline_loop1 {start := 0#usize, «end» := 256#usize} out neg = ok res ∧
      res.val = corrected out neg (4*64) := by
  obtain ⟨res,hr,hv⟩ := second_loop neg 256 0#usize rfl out
  refine ⟨res,hr,?_⟩
  unfold corrected
  rw [List.take_of_length_le (by rw [out.property]; decide),
    List.take_of_length_le (by rw [neg.property]; decide)]
  apply List.ext_getElem
  · simp [res.property, out.property, neg.property]
  · intro j hj _
    rw [res.property] at hj
    simpa [List.getElem_zipWith] using hv j hj

theorem prefix_full (ys : List UInt8) (off : Nat) (out neg res : Polynomial)
    (hp : ZPrefixOk p ys off 64 out neg) (hr : res.val = corrected out neg (4*64)) :
    canonicalPoly res ∧ Spec.Fips204.bitUnpackZPoly p ys.toArray off = some (res.val.map center).toArray := by
  obtain ⟨h1,h2⟩ := hp
  rw [← hr] at h1 h2
  refine ⟨fun x hx => (h1 x hx).1, ?_⟩
  let raw := zPrefix p ys.toArray off 64
  change (if raw.size = 256 && raw.all (fun c =>
      decide (-((p.gamma1-1 : Nat) : Int) ≤ c ∧ c ≤ (p.gamma1 : Int))) then some raw else none) = _
  unfold raw
  rw [← h2]
  simp [res.property]
  exact fun x hx => (h1 x hx).2

variable [calls : Calls]

theorem z_poly_eq (h : ZLayout p bits stride mask b) (enc : Slice Std.U8)
    (ys : List UInt8) (off : Nat)
    (he : enc.val.map byte = (ys.drop off).take p.zPolyBytes) (hl : off+p.zPolyBytes ≤ ys.length)
    (out : Polynomial) :
    ∃ res, unpack_z_coeffs enc bits b out = ok res ∧ canonicalPoly res ∧
      Spec.Fips204.bitUnpackZPoly p ys.toArray off = some (res.val.map center).toArray := by
  obtain ⟨hw,_,hle,_,_,hsz⟩ := h.facts
  have hlen : enc.val.length = p.zPolyBytes := by
    have h' := congrArg List.length he
    simp only [List.length_map, List.length_take, List.length_drop] at h'; omega
  obtain ⟨one,hshift,hov⟩ := u64_shl_usize_ok 1#u64 bits (by omega)
  have hone : one.val = 2^bits.val := by
    rw [hov, show (1#u64).val = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨m,hm,hmv⟩ := u64_sub_ok one 1#u64 (by rw [hone]; exact Nat.two_pow_pos _)
  have hm' : m = mask := UScalar.eq_of_val_eq (by rw [hmv,hone,h.width,h.field]; rfl)
  rw [hm'] at hm
  obtain ⟨s,hs,hsv⟩ := usize_shr_one bits
  change s.val = bits.val / 2 at hsv
  have hs' : s = stride := UScalar.eq_of_val_eq (by rcases hw with h|h <;> omega)
  rw [hs'] at hs
  obtain ⟨len,hmul,hlenv⟩ := wrapping_mul_ok 64#usize stride
    (by change 64 * stride.val ≤ _; have := enc.length_ineq; omega)
  have hl' : enc.len = len := by
    apply UScalar.eq_of_val_eq
    rw [hlenv]; simp [Slice.len, hlen, hsz]
  obtain ⟨o,n,hloop,hp⟩ := first_loop h enc ys off he hl 64 0#usize rfl out
    (Array.repeat 256#usize 0#u32) (by simp [ZPrefixOk, corrected, zPrefix])
  obtain ⟨res,hr,hval⟩ := corrected_eq o n
  refine ⟨res,?_, prefix_full ys off o n res hp hval⟩
  simp [unpack_z_coeffs, ml_dsa.ntt.kernel.has_avx512, ml_dsa.ntt.kernel.has_avx2,
    unpack_z_coeffs_inline, lift, hshift, hm, show IScalar.hcast .U32 1#i32 = 1#u32 from rfl,
    hs, hmul, hl', massert, Mono.range_into_iter, hloop,
    core.hint.black_box, hr]

end MlDsaGateA.DecodeStrict
