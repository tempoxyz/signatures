import Release.Partial

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease.Digits
open Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem width : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with e | e <;> omega

theorem space : 2^20 < 2^UScalarTy.Usize.numBits :=
  Nat.pow_lt_pow_right (by decide) (by have := width; omega)

theorem small_cast (i : Usize) (h : i.val ≤ 20) :
    (UScalar.cast .U32 i).val = i.val := by
  change (i.bv.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]

theorem sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  rw [Usize.wrapping_sub_val_eq, show a.val + (UScalar.size .Usize - b.val) =
    a.val - b.val + UScalar.size .Usize by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shift_ok (a : Usize) (b : U32) (h : b.val ≤ 12) (ha : a.val * 2^b.val < 2^20) :
    (Usize.wrapping_shl a b).val = a.val * 2^b.val := by
  change (a.bv <<< (b.val % UScalarTy.Usize.numBits)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (show b.val < UScalarTy.Usize.numBits by have := width; omega),
    UScalar.bv_toNat, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (lt_trans ha space)

theorem mask_ok (a : Usize) (b : U32) (h : b.val ≤ 12) :
    (a &&& (Usize.wrapping_shl 1#usize b).wrapping_sub 1#usize).val = a.val % 2^b.val := by
  have hb : 2 ^ b.val ≤ 2^12 := Nat.pow_le_pow_right (by decide) h
  have e := shift_ok 1#usize b h (by simp; omega)
  simp only [show (1#usize).val = 1 by rfl,Nat.one_mul] at e
  let x := (Usize.wrapping_shl 1#usize b).wrapping_sub 1#usize
  have ex : x.val = 2^b.val-1 := by
    unfold x
    rw [sub_ok _ _ (by rw [e]; exact Nat.one_le_two_pow), e]; rfl
  change (a.bv &&& x.bv).toNat = _
  rw [BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat, ex, Nat.and_two_pow_sub_one_eq_mod]

theorem extend_mod (t b x : Nat) (hx : x < 256) :
    (t * 256 + x) % 2^(b+8) = t % 2^b * 256 + x := by
  rw [Nat.pow_add, Nat.mul_comm (2^b), Nat.add_comm (t*256), Nat.mod_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mul_comm 256, Nat.add_comm]

abbrev Acc := Usize × Usize × Usize

/-- Shared inner-loop body of the two base conversions. -/
def fillBody (b : Usize) (x : Slice U8) (bits i total : Usize) : Result (ControlFlow Acc Acc) := do
  if bits < b then
    let high ← lift (Usize.wrapping_shl total (IScalar.hcast .U32 8#i32))
    let byte ← Slice.index_usize x i
    let low ← lift (UScalar.cast .Usize byte)
    let acc ← lift (Usize.wrapping_add high low)
    let next ← lift (Usize.wrapping_add bits 8#usize)
    let j ← lift (Usize.wrapping_add i 1#usize)
    ok (.cont (next,j,acc))
  else ok (.done (bits,i,total))

def fill (b : Usize) (x : Slice U8) (bits i total : Usize) : Result Acc :=
  loop (fun (n,j,t) => fillBody b x n j t) (bits,i,total)

theorem fill_refines (b : Usize) (hb : b.val ≤ 12) (x : Slice U8) (bits i total : Usize)
    (t : Nat) (ht : total.val = t % 2^bits.val) (h : bits.val < b.val + 8)
    (hlen : i.val*8 + b.val ≤ x.val.length*8 + bits.val) :
    ∃ (m j u : Usize) (v : Nat), fill b x bits i total = ok (m,j,u) ∧
      base2bFill (Wire.bytes x) b.val i.val bits.val t = (j.val,m.val,v) ∧
      u.val = v % 2^m.val ∧ b.val ≤ m.val ∧ m.val < b.val + 8 ∧
      j.val*8 + bits.val = i.val*8 + m.val := by
  induction bits using (measure (fun n : Usize => b.val - n.val)).wf.induction generalizing i total t with
  | h bits ih =>
    by_cases lt : bits.val < b.val
    · have hi : i.val < x.val.length := by omega
      have bt : total.val < 2^12 := lt_of_lt_of_le
        (ht ▸ Nat.mod_lt t (Nat.two_pow_pos bits.val)) (Nat.pow_le_pow_right (by decide) (by omega))
      let y := x.val[i.val]
      have hy : y.val < 256 := y.bv.isLt
      have cast : (UScalar.cast .Usize y).val = y.val := by
        simp only [UScalar.cast,UScalar.val,BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt]; change y.val < _; scalar_tac
      let high := Usize.wrapping_shl total (IScalar.hcast .U32 8#i32)
      have eh : high.val = total.val * 256 := shift_ok _ _ (by decide)
        (by change total.val * 256 < 2^20; omega)
      obtain ⟨u,hu,eu⟩ := Wire.wrapping_add_ok high (UScalar.cast .Usize y) (by scalar_tac)
      obtain ⟨m,hm,em⟩ := Wire.wrapping_add_ok bits 8#usize (by scalar_tac)
      obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
      simp at em ej
      have body : fillBody b x bits i total = ok (.cont (m,j,u)) := by
        obtain ⟨_,hr,rfl⟩ := success (Slice.index_usize_spec x i hi)
        rw [fillBody, ite_eq_left (show bits < b from lt)]
        simp only [lift, bind_ok, hr, hm, hj]
        rw [hu]
      have e : (Wire.bytes x)[i.val]!.toNat = y.val := by
        rw [← List.Inhabited_getElem_eq_getElem! _ _ (by simp [Wire.bytes,hi])]
        simp only [Wire.bytes,List.getElem_map]; rfl
      have ev : u.val = (t <<< 8 + y.val) % 2^m.val := by
        rw [eu, eh, cast, ht, em, Nat.shiftLeft_eq, extend_mod _ _ _ hy]
      obtain ⟨p,k,w,v,hf,hv,ew,bp,pu,ek⟩ :=
        ih m (by change b.val - m.val < b.val - bits.val; omega) j u _ ev (by omega) (by omega)
      refine ⟨p,k,w,v,?_,?_,ew,bp,pu,by omega⟩
      · unfold fill at hf ⊢
        rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact hf
      · rw [base2bFill, ite_eq_left lt, e, ← ej, ← em]; exact hv
    · refine ⟨bits,i,total,t,?_,?_,ht,by omega,h,rfl⟩
      · unfold fill
        rw [loop.eq_1]; dsimp only
        rw [fillBody, ite_eq_right (show ¬ bits < b from lt),bind_ok]
      · rw [base2bFill, ite_eq_right lt]

end SlhSignRelease.Digits
