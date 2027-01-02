import MlReleaseAvx2.Finish

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.simd module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2
open MlRelease MlRelease.DecodeStrict MlRelease.Montgomery
namespace MlReleaseAvx2
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

private theorem q_ok : ml_dsa.ntt.kernel.avx2.Q = ok 8380417#i32 := by
  rw [ml_dsa.ntt.kernel.avx2.Q,montgomery_constants,bind_ok]; rfl

private def fact (x : I32) : MontgomeryFactor32 := ⟨x,⟨x.bv * QINV_I32.bv⟩⟩

/-- Evaluate the two factors together: a fused negative last twiddle and the plain scale. -/
private theorem scaling_pair (s w : U64) (x y : I32)
    (hw : (U64.wrapping_mul (U64.wrapping_sub 8380417#u64 4808194#u64) s % 8380417#u64 : Result U64) = ok w)
    (hx : ml_dsa.ntt.kernel.avx2.to_montgomery w = ok x)
    (hy : ml_dsa.ntt.kernel.avx2.to_montgomery s = ok y)
    (bx : -4190208 ≤ x.val ∧ x.val ≤ 4190208) (by' : -4190208 ≤ y.val ∧ y.val ≤ 4190208) :
    scaling s = ok (fact x,fact y) := by
  obtain ⟨t,ht,et⟩ := Twiddle.powers_refines
  have z : Wide.get t 1 (by decide) = 4808194#u64 :=
    UScalar.eq_of_val_eq (et 1 (by decide)).1
  have idx : Array.index_usize t 1#usize = ok 4808194#u64 := (array_index_ok t _ (by decide)).trans (congrArg Result.ok z)
  simp only [scaling,q_ok,lift,bind_ok,
    show IScalar.hcast .U64 8380417#i32 = 8380417#u64 by rfl,ht,idx,hw,hx,hy,
    factor_from_montgomery x bx,factor_from_montgomery y by',fact]

private theorem convert (x r : U64) (y : I32)
    (value : (x.val * 2^32 % 2^64) % 8380417 = r.val)
    (hy : (if UScalar.hcast .I32 r > 4190208#i32
      then (UScalar.hcast .I32 r).wrapping_sub 8380417#i32 else UScalar.hcast .I32 r) = y) :
    ml_dsa.ntt.kernel.avx2.to_montgomery x = ok y := by
  let sh := IScalar.hcast .U32 32#i32
  obtain ⟨z,hz,ez⟩ := u64_shl_ok x sh (by decide)
  obtain ⟨v,hv,ev⟩ := MlRelease.Sponge.success (UScalar.rem_spec z (y := 8380417#u64) (by decide))
  have hm : (x.wrapping_shl sh % 8380417#u64 : Result U64) = ok r := by
    rw [hz,hv]
    apply congrArg Result.ok; apply UScalar.eq_of_val_eq
    change v.val = z.val % 8380417 at ev
    rw [ev,ez]; exact value
  have half : (I32.wrapping_sub 8380417#i32 1#i32 / 2#i32 : Result I32) = ok 4190208#i32 := by
    obtain ⟨z,hz,ez⟩ := IScalar.div_spec
      (x := I32.wrapping_sub 8380417#i32 1#i32) (y := 2#i32)
      (by decide) (fun e => (by decide : (2#i32).val ≠ -1) e.2)
    rw [hz]; exact congrArg Result.ok (IScalar.eq_of_val_eq ez)
  dsimp only [sh] at hm
  simp only [ml_dsa.ntt.kernel.avx2.to_montgomery,q_ok,bind_ok,lift,
    show IScalar.hcast .U64 8380417#i32 = 8380417#u64 by rfl,hm,half]
  rw [← hy]; split <;> rfl

theorem inverse_scaling_refines :
    ∃ last scale, scaling INVERSE_256 = ok (last,scale) ∧
      Encoded ((q-zetas[1]!) * nInv % q) last ∧ Encoded nInv scale := by
  rw [INVERSE_256]
  have e := scaling_pair 8347681#u64 46690#u64 (-294725)#i32 16382#i32 rfl
    (convert 46690#u64 8085692#u64 (-294725)#i32 (by decide +kernel) (by decide +kernel))
    (convert 8347681#u64 16382#u64 16382#i32 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide)
  exact ⟨_,_,e,⟨rfl,by decide,by decide +kernel⟩,⟨rfl,by decide,by decide⟩⟩

theorem row_scaling_refines :
    ∃ last scale, SCALING_R = ok (last,scale) ∧
      Encoded ((q-zetas[1]!) * (nInv * 2^32) % q) last ∧ Encoded (nInv * 2^32) scale := by
  have e := scaling_pair 16382#u64 8085692#u64 3975713#i32 41978#i32 rfl
    (convert 8085692#u64 3975713#u64 3975713#i32 (by decide +kernel) (by decide +kernel))
    (convert 16382#u64 41978#u64 41978#i32 (by decide +kernel) (by decide +kernel))
    (by decide) (by decide)
  refine ⟨fact 3975713#i32,fact 41978#i32,?_,⟨rfl,by decide,by decide +kernel⟩,⟨rfl,by decide,by decide⟩⟩
  simp only [SCALING_R,montgomery_constants,module_lattice.montgomery.ParamsI32.r_mod_q,
    INVERSE_256,lift,bind_ok,q_ok]
  apply bind_step (show (8347681#u64 * UScalar.cast .U64 4193792#u32 : Result U64) =
    ok 35008437796352#u64 by rfl)
  apply bind_step (show (35008437796352#u64 % IScalar.hcast .U64 8380417#i32 : Result U64) =
    ok 16382#u64 by rfl)
  exact e

/-- The last inverse pair in a fused row: the difference uses a pre-scaled
twiddle, while the sum is scaled after the butterfly. Both return canonical
words. This is a composition of direct register calls, before array writeback. -/
theorem row_finish_pair_refines (h : Features) (a b : Reg) (B : Int) (hB : 2*B < 2^31)
    (ha : Bounded a B) (hb : Bounded b B) :
    ∃ last scale f g x y z lo hi, SCALING_R = ok (last,scale) ∧
      Factor328380417.splat last = ok f ∧ Factor328380417.splat scale = ok g ∧
      inverse_butterfly a b f = ok (x,y) ∧ multiply32 x g = ok z ∧
      canonical z = ok lo ∧ canonical y = ok hi ∧
      ∀ i, i < 8 →
        let u := residue (lane a i)
        let v := residue (lane b i)
        (lane lo i).bv.toNat = nInv * 2^32 * ((u+v)%q) % q ∧
        (lane hi i).bv.toNat = ((q-zetas[1]!) * (nInv * 2^32) % q) * ((u+q-v)%q) % q := by
  obtain ⟨last,scale,he,el,es⟩ := row_scaling_refines
  obtain ⟨f,hf,ef⟩ := splat_refines h _ last el
  obtain ⟨g,hg,eg⟩ := splat_refines h _ scale es
  obtain ⟨x,y,hxy,_,by',ep⟩ := inverse_butterfly_refines h a b f _ ef B hB ha hb
  obtain ⟨z,hz,bz,ez⟩ := twiddle_refines h x g _ eg
  obtain ⟨lo,hl,elo⟩ := canonical_refines h z bz
  obtain ⟨hi,hh,ehi⟩ := canonical_refines h y by'
  refine ⟨last,scale,f,g,x,y,z,lo,hi,he,hf,hg,hxy,hz,hl,hh,fun i hlt => ?_⟩
  have p := ep i hlt
  simp only [invNttButterflyPair,Prod.mk.injEq,List.cons.injEq,and_true] at p
  exact ⟨by rw [elo i hlt,ez i hlt,← p.1],(ehi i hlt).trans p.2.symm⟩

end MlReleaseAvx2
