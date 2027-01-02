import MlReleaseAvx2.Butterflies
import Release.Twiddle

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.simd module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2
open MlRelease MlRelease.Montgomery MlRelease.DecodeStrict

namespace MlReleaseAvx2
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def twiddle (inv : Bool) (j : Nat) : Nat :=
  if inv then (q - zetas[j]!) % q else zetas[j]!

def Encoded (w : Nat) (f : MontgomeryFactor32) : Prop :=
  f.qinv_multiple.bv = f.value.bv * QINV_I32.bv ∧
    (-4190208 ≤ f.value.val ∧ f.value.val ≤ 4190208) ∧
    f.value.val % 8380417 = ((w : Int)*2^32) % 8380417

theorem zeta_lt (j : Nat) (hj : j < 256) : zetas[j]! < q := by
  obtain ⟨_,_,e⟩ := Twiddle.powers_refines
  rw [← (e j hj).1]; exact (e j hj).2

theorem factor_from_montgomery (x : I32) (hx : -4190208 ≤ x.val ∧ x.val ≤ 4190208) :
    MontgomeryFactor328380417.from_montgomery x =
      ok ⟨x,⟨x.bv * QINV_I32.bv⟩⟩ := by
  have hp := montgomery_constants
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q at hp
  have ex : (IScalar.cast .I64 x).val = x.val := by
    change (x.bv.signExtend 64).toInt = _
    rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
  have half : (I64.wrapping_sub (UScalar.hcast .I64 8380417#u32) 1#i64 / 2#i64 : Result I64) =
      ok 4190208#i64 := by
    obtain ⟨z,hz,ez⟩ := IScalar.div_spec
      (x := I64.wrapping_sub (UScalar.hcast .I64 8380417#u32) 1#i64) (y := 2#i64)
      (by decide) (fun e => (by decide : (2#i64).val ≠ -1) e.2)
    rw [hz]; apply congrArg Result.ok; apply IScalar.eq_of_val_eq; exact ez
  have l : IScalar.cast .I64 x ≥ I64.wrapping_sub 0#i64 4190208#i64 := by
    change -4190208 ≤ (IScalar.cast .I64 x).val; omega
  have u : IScalar.cast .I64 x ≤ 4190208#i64 := by
    change (IScalar.cast .I64 x).val ≤ 4190208; omega
  simp only [MontgomeryFactor328380417.from_montgomery,MontgomeryFactor328380417.PARAMS,
    hp,lift,bind_ok,half,l,u,↓reduceIte,module_lattice.montgomery.ParamsI32.qinv_multiple,
    mul_i32_low_spec]

private theorem signed (inv : Bool) (j : Nat) (hj : j < 256) (x m : I32)
    (hx : Twiddle.Lane j x m) :
    ∃ f, MontgomeryFactor328380417.from_montgomery
      (if inv then I32.wrapping_sub 0#i32 x else x) = ok f ∧ Encoded (twiddle inv j) f := by
  obtain ⟨l,u,eq,_⟩ := hx
  cases inv with
  | false => exact ⟨_,factor_from_montgomery x ⟨l,u⟩,rfl,⟨l,u⟩,eq⟩
  | true =>
    have neg : (I32.wrapping_sub 0#i32 x).val = -x.val := by
      rw [I32.wrapping_sub_val_eq,show (0#i32).val = 0 by rfl,Int.bmod_eq_of_le (by omega) (by omega)]
      simp
    have b : -4190208 ≤ (I32.wrapping_sub 0#i32 x).val ∧
        (I32.wrapping_sub 0#i32 x).val ≤ 4190208 := by omega
    refine ⟨_,factor_from_montgomery _ b,rfl,b,?_⟩
    change (I32.wrapping_sub 0#i32 x).val % 8380417 = (↑((q-zetas[j]!)%q) * 2^32 : Int) % 8380417
    change _ % 8380417 = _ % 8380417 at eq
    rw [neg,Int.natCast_emod,Int.ofNat_sub (Nat.le_of_lt (zeta_lt j hj)),
      show (q:Int) = 8380417 by rfl,sub_eq_add_neg,Int.add_emod_left,
      Int.mul_emod ((-(zetas[j]! : Int)) % 8380417), Int.emod_emod,← Int.mul_emod,neg_mul]
    omega

theorem splat (h : Features) (x : I32) :
    ∃ r, CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 x = ok r ∧ ∀ j, j < 8 → lane r j = x := by
  simp [CoreArch.core.core_arch.x86.avx._mm256_set1_epi32,TargetFeature.require,h.avx]
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [lane,CoreArch.Raw.X86.mm256_set1_epi32,CoreArch.Raw.ofU32x8,
      CoreArch.Raw.getLane,Nat.reduceMul] <;>
    repeat first | rw [BitVec.extractLsb'_append_eq_right] | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]; norm_num

theorem splat_refines (h : Features) (w : Nat) (x : MontgomeryFactor32) (hx : Encoded w x) :
    ∃ f, Factor328380417.splat x = ok f ∧ Twiddles f (fun _ => w) := by
  obtain ⟨a,ha,ea⟩ := splat h x.value
  obtain ⟨b,hb,eb⟩ := splat h x.qinv_multiple
  refine ⟨⟨a,b⟩,?_,fun i hi => ?_⟩
  · simp [Factor328380417.splat,MontgomeryFactor328380417.value,
      MontgomeryFactor328380417.qinv_multiple,h.avx2,massert,ha,hb]
  · unfold factor companion
    rw [ea _ (by omega),eb _ (by omega)]
    exact hx


private abbrev Factors := Array MontgomeryFactor32 32#usize

private def Filled (inv : Bool) (a : Factors) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ hj : j < a.val.length, Encoded (twiddle inv j) a.val[j]

theorem splats_refines (h : Features) (inv : Bool) :
    ∃ s, Splats.new inv = ok s ∧ ∀ i : Usize, i.val < 32 →
      ∃ f, Splats.factor s i = ok f ∧ Twiddles f (fun _ => twiddle inv i.val) := by
  obtain ⟨table,ht,_,_,_,et⟩ := Twiddle.zetas_refines
  have hz : ml_dsa.ntt.kernel.avx2.ZETAS = ok table.zetas := by
    rw [ml_dsa.ntt.kernel.avx2.ZETAS,ht,bind_ok]; rfl
  have fill (rem : Nat) (i : Usize) (a : Factors) (hi : i.val + rem = 32)
      (ha : Filled inv a i.val) :
      ∃ b, Splats.new_loop inv a i = ok b ∧ Filled inv b 32 := by
    induction rem generalizing i a with
    | zero =>
      have ei : i.val = 32 := by omega
      refine ⟨a,?_,ei ▸ ha⟩
      have ge : ¬ i < (Array.to_slice a).len := by
        change ¬ i.val < (Array.to_slice a).len.val; simp [ei]
      unfold Splats.new_loop
      rw [loop.eq_1]; simp only [Splats.new_loop.body,lift,bind_ok,ge,↓reduceIte]
    | succ n ih =>
      have ix : i.val < 32 := by omega
      have lt : i < (Array.to_slice a).len := by
        change i.val < (Array.to_slice a).len.val; simpa using ix
      let x := Wide.get table.zetas i.val (by omega)
      obtain ⟨f,hf,ef⟩ := signed inv i.val (by omega) x _ (et i.val (by omega))
      let k := i.wrapping_add 1#usize
      have ek : k.val = i.val+1 := by
        rw [show k = i.wrapping_add 1#usize by rfl,Usize.wrapping_add_val_eq,
          Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)];rfl
      have hx : Array.index_usize table.zetas i = ok x := array_index_ok _ _ (by simp;omega)
      have step : Splats.new_loop.body inv a i = ok (.cont (a.set i f,k)) := by
        cases inv <;> simp only [Bool.false_eq_true,↓reduceIte] at hf <;>
          simp only [Splats.new_loop.body,lift,bind_ok,lt,↓reduceIte,Bool.false_eq_true,hz,hx,
            hf,array_index_mut_ok a i ix,k] <;> rfl
      have next : Filled inv (a.set i f) k.val := by
        intro j hj e
        simp only [Array.set_val_eq]
        by_cases eq : i.val = j
        · subst j; rw [List.getElem_set_self]; exact ef
        · rw [List.getElem_set_ne eq]; exact ha j (by omega) _
      obtain ⟨b,hb,eb⟩ := ih k _ (by omega) next
      refine ⟨b,?_,eb⟩
      unfold Splats.new_loop at hb ⊢
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact hb
  obtain ⟨a,he,ea⟩ := fill 32 0#usize
    (Array.repeat 32#usize ⟨0#i32,⟨I32.bv 0#i32 * QINV_I32.bv⟩⟩) rfl (by simp [Filled])
  refine ⟨⟨a⟩,?_,fun i hi => ?_⟩
  · rw [Splats.new,factor_from_montgomery _ (by decide),bind_ok]; dsimp only; rw [he,bind_ok]
  · obtain ⟨f,hf,ef⟩ := splat_refines h _ _ (ea i.val hi (by simp;omega))
    refine ⟨f,?_,ef⟩
    simp only [Splats.factor,h.avx2,massert,↓reduceIte,bind_ok,array_index_ok a i hi,hf]

theorem zeta_refines (h : Features) (blocks j : Usize) (hb : blocks.val ≤ 16)
    (hj : j.val < blocks.val) :
    ∃ f, ml_dsa.ntt.kernel.avx2.zeta blocks j = ok f ∧
      Twiddles f (fun _ => zetas[blocks.val+j.val]!) := by
  obtain ⟨s,hs,es⟩ := splats_refines h false
  have e : (blocks.wrapping_add j).val = blocks.val+j.val := by
    rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]
  obtain ⟨f,hf,ef⟩ := es (blocks.wrapping_add j) (by omega)
  rw [e] at ef
  exact ⟨f,by simp [ml_dsa.ntt.kernel.avx2.zeta,h.avx2,massert,NTT_SPLATS,hs,lift,hf],ef⟩

theorem inverse_zeta_refines (h : Features) (blocks j : Usize) (hb : blocks.val ≤ 16)
    (hj : j.val < blocks.val) :
    ∃ f, inverse_zeta blocks j = ok f ∧
      Twiddles f (fun _ => (q-zetas[2*blocks.val-1-j.val]!)%q) := by
  obtain ⟨s,hs,es⟩ := splats_refines h true
  let m := Usize.wrapping_mul 2#usize blocks
  have em : m.val = 2*blocks.val := by
    unfold m
    rw [Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]; rfl
  have e1 : (m.wrapping_sub 1#usize).val = 2*blocks.val-1 := by
    erw [wrapping_sub_val m 1#usize (by simp;omega),em];rfl
  have e : ((m.wrapping_sub 1#usize).wrapping_sub j).val = 2*blocks.val-1-j.val := by
    erw [wrapping_sub_val _ j (by omega),e1]
  obtain ⟨f,hf,ef⟩ := es ((m.wrapping_sub 1#usize).wrapping_sub j) (by omega)
  rw [e] at ef
  refine ⟨f,?_,ef⟩
  simp only [inverse_zeta,h.avx2,massert,↓reduceIte,NTT_INVERSE_SPLATS,hs,bind_ok,lift]
  exact hf

end MlReleaseAvx2
