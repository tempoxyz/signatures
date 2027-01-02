import MlReleaseAvx2.Wide

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2 MlRelease.Montgomery
namespace MlReleaseAvx2
set_option maxHeartbeats 1700000

private theorem low_cast (x : I64) :
    I32.bv (IScalar.cast .I32 x) = x.bv.extractLsb' 0 32 := by
  change (x.bv.signExtend 32) = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_extractLsb',hi,
    show i < 64 by omega, Nat.zero_add, decide_true, Bool.true_and, ↓reduceIte]

private theorem high_cast (x : I64) :
    I32.bv (IScalar.cast .I32 (x.wrapping_shr 32#u32)) = x.bv.extractLsb' 32 32 := by
  rw [low_cast]
  change (x.bv.sshiftRight 32).extractLsb' 0 32 = _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_sshiftRight,Nat.zero_add,
    hi,show 32+i < 64 by omega,show ¬64 ≤ i by omega,decide_true,
    decide_false,Bool.not_false,Bool.true_and,↓reduceIte]

private theorem quotient_agrees (h : Features) (a q qi : Reg)
    (hq : ∀ k, k < 4 → lane q (2*k) = 8380417#i32)
    (hi : ∀ k, k < 4 → lane qi (2*k) = QINV_I32) :
    ∃ t, montgomery_reduce32.closure.Insts.CoreOpsFunctionFnTuple__m256i.call (qi,q) a = ok t ∧
      ∀ k, k < 4 → I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce
        ⟨wide a k⟩ 8380417#i32 QINV_I32 = ok (lane t (2*k+1)) := by
  obtain ⟨x,hx,ex⟩ := vpmuldq h a qi
  obtain ⟨y,hy,ey⟩ := vpmuldq h x q
  obtain ⟨t,ht,et⟩ := sub64 h a y
  refine ⟨t,?_,fun k hk => ?_⟩
  · simp [montgomery_reduce32.closure.Insts.CoreOpsFunctionFnTuple__m256i.call,hx,hy,ht]
  have low : I32.bv (IScalar.cast .I32 (⟨wide a k⟩ : I64)) * QINV_I32.bv =
      (lane x (2*k)).bv := by
    rw [low_cast,wide_even x,ex k hk,low_product,hi k hk,wide_even a]
  simp only [I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce,lift,bind_ok,
    mul_i32_low_spec,low,show core.num.I32.BITS = 32#u32 by unfold core.num.I32.BITS; rfl,
    module_lattice.montgomery.mul_i32]
  apply congrArg Result.ok
  suffices ∀ p v : I32, p.bv = v.bv → p = v from this _ _ (by
    rw [high_cast,wide_odd,et k hk,ey k hk,hq k hk]; rfl)
  intro p v e
  exact congrArg (fun b => (⟨b⟩ : I32)) e

theorem reduce_agrees (h : Features) (e o : Reg) :
    ∃ r, ml_dsa.ntt.kernel.avx2.montgomery_reduce e o = ok r ∧ ∀ i, i < 8 →
      I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce
        ⟨interleave e o i⟩ 8380417#i32 QINV_I32 = ok (lane r i) := by
  obtain ⟨q,hq,eq⟩ := splat_q h
  have splat : ∃ qi, CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 QINV_I32 = ok qi ∧
      ∀ k, k < 4 → lane qi (2*k) = QINV_I32 := by
    simp [CoreArch.core.core_arch.x86.avx._mm256_set1_epi32,TargetFeature.require,h.avx]
    intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨qi,hi,ei⟩ := splat
  obtain ⟨x,hx,ex⟩ := quotient_agrees h e q qi eq ei
  obtain ⟨y,hy,ey⟩ := quotient_agrees h o q qi eq ei
  obtain ⟨z,hz,ez⟩ := shr32 h x
  obtain ⟨r,hr,er⟩ := blend h z y
  refine ⟨r,?_,fun i hi' => ?_⟩
  · unfold QINV_I32 at hi
    simp [ml_dsa.ntt.kernel.avx2.montgomery_reduce,montgomery_reduce32,
      h.avx2,massert,hq,hi,hx,hy,hz,hr]
  have hk : i/2 < 4 := by omega
  unfold interleave
  split
  · rw [ex _ hk,← ez _ hk,← (er _ hk).1,show 2*(i/2) = i by omega]
  · rw [ey _ hk,← (er _ hk).2,show 2*(i/2)+1 = i by omega]

private theorem quotient_refines (x : I64)
    (hx : -(2^31 * 8380417 : Int) < x.val ∧ x.val < 2^31 * 8380417) :
    ∃ r, I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce x 8380417#i32 QINV_I32 = ok r ∧
      -8380416 ≤ r.val ∧ r.val ≤ 8380416 ∧
      r.val * 2^32 % 8380417 = x.val % 8380417 := by
  let t : I32 := ⟨I32.bv (IScalar.cast .I32 x) * QINV_I32.bv⟩
  have ht : -(2^31 : Int) ≤ t.val ∧ t.val < 2^31 := by scalar_tac
  have low : t.val % 4294967296 = x.val * 58728449 % 4294967296 := by
    change ((I32.bv (IScalar.cast .I32 x)) * (58728449#32)).toInt % 4294967296 =
      x.bv.toInt * 58728449 % 4294967296
    rw [low_cast,BitVec.toInt_mul, BitVec.toInt_extractLsb', Nat.shiftRight_zero,
      show (58728449#32).toInt = 58728449 by decide,BitVec.toInt_eq_toNat_cond]
    rw [show (4294967296 : Int) = ↑((2:Nat)^32) by decide, Int.bmod_emod, Int.mul_emod, Int.bmod_emod, ← Int.mul_emod]
    split_ifs <;> omega
  have em : (t.val * 8380417) % (2^32 : Int) = x.val % (2^32 : Int) := by
    change t.val % (2^32 : Int) = _ % (2^32 : Int) at low
    rw [Int.mul_emod,low,← Int.mul_emod,mul_assoc,Int.mul_emod,
      show (58728449 : Int) * 8380417 % 2^32 = 1 by decide,mul_one,Int.emod_emod]
  obtain ⟨p,hp,ep⟩ := mul_i32_spec t 8380417#i32
  rw [show (8380417#i32).val = 8380417 by rfl] at ep
  let d := x.wrapping_sub p
  have ed : d.val = x.val - t.val * 8380417 := by
    unfold d
    rw [I64.wrapping_sub_val_eq,ep,Int.bmod_eq_of_le (by omega) (by omega)]
  let s := d.wrapping_shr 32#u32
  have es : s.val = d.val / 2^32 := by
    change (d.bv.sshiftRight 32).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  have exact_div : s.val * 2^32 = x.val - t.val * 8380417 := by omega
  refine ⟨IScalar.cast .I32 s,?_,?_⟩
  · simp only [I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce,lift,bind_ok,
      mul_i32_low_spec,show core.num.I32.BITS = 32#u32 by unfold core.num.I32.BITS; rfl]
    erw [hp,bind_ok]
  · rw [i64_cast_i32_val _ (by omega) (by omega),exact_div,Int.sub_mul_emod_self_right]
    exact ⟨by omega,by omega,rfl⟩

theorem reduce_refines (h : Features) (e o : Reg)
    (hb : ∀ i, i < 8 → -(2^31 * 8380417 : Int) < (interleave e o i).toInt ∧
      (interleave e o i).toInt < 2^31 * 8380417) :
    ∃ r, ml_dsa.ntt.kernel.avx2.montgomery_reduce e o = ok r ∧ ∀ i, i < 8 →
      -8380416 ≤ (lane r i).val ∧ (lane r i).val ≤ 8380416 ∧
      (lane r i).val * 2^32 % 8380417 = (interleave e o i).toInt % 8380417 := by
  obtain ⟨r,hr,er⟩ := reduce_agrees h e o
  refine ⟨r,hr,fun i hi => ?_⟩
  obtain ⟨x,hx,ex⟩ := quotient_refines ⟨interleave e o i⟩ (hb i hi)
  rw [er i hi,ok.injEq] at hx
  subst x
  exact ex

end MlReleaseAvx2
