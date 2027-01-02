import Release.Bits

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
namespace SlhRelease.Digits
open Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Range := core.ops.range.Range Usize

def body {N : Usize} (b : Usize) (small : U8) (x : Slice U8) (iter : Range)
    (bits i total : Usize) (res : Array U16 N) :
    Result (ControlFlow (Range × Usize × Usize × Usize × Array U16 N) (Array U16 N)) := do
  let (o, iter') ← Mono.range_next_usize iter
  match o with
  | none => ok (.done res)
  | some k =>
    let (m, j, u) ← fill b x bits i total
    let bits' ← lift (Usize.wrapping_sub m b)
    let high ← lift (Usize.wrapping_shr u (UScalar.cast .U32 bits'))
    let pow ← lift (Usize.wrapping_shl 1#usize (UScalar.cast .U32 small))
    let mask ← lift (Usize.wrapping_sub pow 1#usize)
    let out ← lift (high &&& mask)
    let pow' ← lift (Usize.wrapping_shl 1#usize (UScalar.cast .U32 bits'))
    let mask' ← lift (Usize.wrapping_sub pow' 1#usize)
    let total' ← lift (u &&& mask')
    let r ← Mono.try_u16 out
    let digit ← Mono.result_expect r (toStr "B is less than 16")
    let (_, back) ← Mono.ha_index_mut_usize res k
    ok (.cont (iter',bits',j,total',back digit))

theorem take_digit {N : Usize} (b : Usize) (small : U8) (hb : b.val ≤ 12)
    (hs : small.val = b.val) (x : Slice U8) (bits i total : Usize) (t : Nat)
    (ht : total.val = t % 2^bits.val) (h : bits.val < 8)
    (hlen : i.val*8 + b.val ≤ x.val.length*8 + bits.val)
    (k : Usize) (hk : k.val < N.val) (a : Array U16 N) :
    ∃ (l z j w : Usize) (v : Nat) (d : U16),
      body b small x ⟨k,N⟩ bits i total a = ok (.cont (⟨l,N⟩,z,j,w,a.set k d)) ∧
      l.val = k.val + 1 ∧ w.val = v % 2^z.val ∧ z.val < 8 ∧
      j.val*8 + bits.val = i.val*8 + b.val + z.val ∧
      ∀ n, base2bGo (Wire.bytes x) b.val (n+1) i.val bits.val t =
        d.val :: base2bGo (Wire.bytes x) b.val n j.val z.val v := by
  obtain ⟨m,j,u,v,hf,ef,eu,lo,up,ej⟩ := fill_refines b hb x bits i total t ht (by omega) hlen
  obtain ⟨l,hl,el⟩ := Wire.range_next_lt k N hk
  let z := Usize.wrapping_sub m b
  have ez : z.val = m.val - b.val := sub_ok m b lo
  have hz : z.val < 8 := by omega
  let c := UScalar.cast .U32 z
  have ec : c.val = z.val := small_cast z (by omega)
  let r := UScalar.cast .U32 small
  have er : r.val = b.val := by
    change (small.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, hs, Nat.mod_eq_of_lt (by omega)]
  let high := Usize.wrapping_shr u c
  let out := high &&& Usize.wrapping_sub (Usize.wrapping_shl 1#usize r) 1#usize
  let w := u &&& Usize.wrapping_sub (Usize.wrapping_shl 1#usize c) 1#usize
  have ew : w.val = v % 2^z.val := by
    unfold w
    rw [mask_ok u c (by omega), ec, eu, show m.val = z.val + b.val by omega,
      Nat.pow_add, Nat.mod_mul_right_mod]
  have eh : high.val = u.val / 2^z.val := by
    change (u.bv >>> (c.val % UScalarTy.Usize.numBits)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by have := width; omega), ec,
      Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
  have eo : out.val = (v >>> z.val) % 2^b.val := by
    unfold out
    rw [mask_ok high r (by omega), er, eh, eu, show m.val = z.val + b.val by omega,
      Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.shiftRight_eq_div_pow]
  have ho : out.val < 2^16 := by
    rw [eo]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  let d := UScalar.cast .U16 out
  have ed : d.val = out.val := by
    change (out.bv.setWidth 16).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt ho]
  have hd : Mono.try_u16 out = ok (.Ok d) := by
    rw [Mono.try_u16, core.num.tryFromUScalar, ite_eq_left (by scalar_tac)]
  refine ⟨l,z,j,w,v,d,?_,el,ew,hz,by omega,?_⟩
  · obtain ⟨_,hr,rfl⟩ := success (Array.index_usize_spec a k (by simp [hk]))
    rw [body,hl,bind_pair]
    dsimp only
    rw [hf,bind_ok]
    change Std.bind (lift z) _ = _
    simp only [lift,bind_ok]
    erw [hd,bind_ok,Mono.result_expect,bind_ok,Mono.ha_index_mut_usize,
      Array.index_mut_usize,hr,bind_tc_ok,bind_ok]
    rfl
  · intro n
    rw [base2bGo,ef,ed,eo,ez]

theorem base_refines (N b : Usize) (small : U8) (hb : b.val ≤ 12) (hs : small.val = b.val)
    (x : Slice U8) (hlen : N.val*b.val ≤ x.val.length*8) (init : Array U16 N) :
    ∃ a : Array U16 N, loop (fun (r,n,j,t,u) => body b small x r n j t u)
      (⟨0#usize,N⟩,0#usize,0#usize,0#usize,init) = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) b.val N.val := by
  have go (n : Nat) (k bits i total : Usize) (t : Nat) (res : Array U16 N)
      (hk : k.val + n = N.val) (ht : total.val = t % 2^bits.val) (h : bits.val < 8)
      (hi : i.val*8 + n*b.val ≤ x.val.length*8 + bits.val) :
      ∃ a : Array U16 N, loop (fun (r,n,j,t,u) => body b small x r n j t u)
        (⟨k,N⟩,bits,i,total,res) = ok a ∧
        a.val.map UScalar.val = (res.val.take k.val).map UScalar.val ++
          base2bGo (Wire.bytes x) b.val n i.val bits.val t := by
    induction n generalizing k bits i total t res with
    | zero =>
      have done : body b small x ⟨k,N⟩ bits i total res = ok (.done res) := by
        rw [body, Wire.range_next_ge k N (by omega), bind_ok]; rfl
      refine ⟨res,?_,?_⟩
      · rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · rw [List.take_of_length_le (by simp; omega),base2bGo,List.append_nil]
    | succ n ih =>
      rw [Nat.succ_mul] at hi
      obtain ⟨l,z,j,w,v,d,he,el,ew,hz,ej,eg⟩ :=
        take_digit b small hb hs x bits i total t ht h (by omega) k (by omega) res
      obtain ⟨a,ha,ea⟩ := ih l z j w v (res.set k d) (by omega) ew hz (by omega)
      refine ⟨a,?_,?_⟩
      · rw [loop.eq_1]; dsimp only; rw [he,bind_ok]; exact ha
      · rw [ea,el,eg]
        have il : k.val < res.val.length := by simp; omega
        simp only [Array.set_val_eq]
        rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact il :
          k.val < (res.val.set k.val d).length), List.getElem_set_self, List.take_set_of_le le_rfl]
        simp
  simpa only [base2b, show (0#usize).val = 0 by rfl, List.take_zero, List.map_nil, List.nil_append]
    using go N.val 0#usize 0#usize 0#usize 0#usize 0 init (by simp) (by simp) (by decide) (by simpa using hlen)


theorem fors_digits (x : Slice U8) (hx : x.val.length = 21) :
    ∃ a : Array U16 14#usize, slh_dsa.util.base_2b x = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) 12 14 := by
  have hz : (Mono.ha_default : Result (Array U16 14#usize)) = ok (Array.repeat 14#usize 0#u16) := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  rw [slh_dsa.util.base_2b, hz, bind_ok, Mono.range_into_iter, bind_ok]
  unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hb : slh_dsa.util.base_2b_loop0.body x =
      body (N := 14#usize) 12#usize 12#u8 x := by
    unfold slh_dsa.util.base_2b_loop0.body slh_dsa.util.base_2b_loop0_loop0
      slh_dsa.util.base_2b_loop0_loop0.body
      typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE
      typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.U8
    rfl
  unfold slh_dsa.util.base_2b_loop0
  rw [hb]
  exact base_refines 14#usize 12#usize 12#u8 (by decide) rfl x (by simp [hx]) _

theorem wots_digits (x : Slice U8) (hx : x.val.length = 16) :
    ∃ a : Array U16 32#usize, slh_dsa.util.base_2b_1 x = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) 4 32 := by
  have hz : (Mono.ha_default : Result (Array U16 32#usize)) = ok (Array.repeat 32#usize 0#u16) := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  rw [slh_dsa.util.base_2b_1, hz, bind_ok, Mono.range_into_iter, bind_ok]
  unfold typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hb : slh_dsa.util.base_2b_1_loop0.body x =
      body (N := 32#usize) 4#usize 4#u8 x := by
    unfold slh_dsa.util.base_2b_1_loop0.body slh_dsa.util.base_2b_1_loop0_loop0
      slh_dsa.util.base_2b_1_loop0_loop0.body
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8
    rfl
  unfold slh_dsa.util.base_2b_1_loop0
  rw [hb]
  exact base_refines 32#usize 4#usize 4#u8 (by decide) rfl x (by simp [hx]) _

theorem checksum_digits (x : Slice U8) (hx : x.val.length = 2) :
    ∃ a : Array U16 3#usize, slh_dsa.util.base_2b_2 x = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) 4 3 := by
  have hz : (Mono.ha_default : Result (Array U16 3#usize)) = ok (Array.repeat 3#usize 0#u16) := by
    simp [Mono.ha_default,Mono.MonoDefault.default]
  rw [slh_dsa.util.base_2b_2, hz, bind_ok, Mono.range_into_iter, bind_ok]
  unfold typenum.uint.UInt_8.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hb : slh_dsa.util.base_2b_2_loop0.body x =
      body (N := 3#usize) 4#usize 4#u8 x := by
    unfold slh_dsa.util.base_2b_2_loop0.body slh_dsa.util.base_2b_2_loop0_loop0
      slh_dsa.util.base_2b_2_loop0_loop0.body
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8
    rfl
  unfold slh_dsa.util.base_2b_2_loop0
  rw [hb]
  exact base_refines 3#usize 4#usize 4#u8 (by decide) rfl x (by simp [hx]) _

end SlhRelease.Digits
