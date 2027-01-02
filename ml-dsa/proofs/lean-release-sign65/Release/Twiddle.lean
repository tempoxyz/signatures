import Release.Powers

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.montgomery ml_dsa.ntt.kernel
namespace MlRelease65.Twiddle
open Wire DecodeStrict Montgomery

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem centered_val (x : U64) (hx : x.val < 8380417) :
    ∃ y, centered x 8380417#u64 = ok y ∧
      -4190208 ≤ (IScalar.cast .I32 y).val ∧ (IScalar.cast .I32 y).val ≤ 4190208 ∧
      (IScalar.cast .I32 y).val % 8380417 = (x.val : Int) := by
  have h : (UScalar.hcast .I64 x).val = (x.val : Int) := by
    change x.bv.toInt = (x.bv.toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond,ite_eq_left (by change 2*x.val < 2^64; omega)]
  have div : (8380416#u64 / 2#u64 : Result U64) = ok 4190208#u64 := by rfl
  simp only [centered,show x < 8380417#u64 from hx,decide_true,massert,↓reduceIte,bind_ok,lift,
    show U64.wrapping_sub 8380417#u64 1#u64 = 8380416#u64 by decide,div]
  split
  · rename_i e
    change x.val > 4190208 at e
    have ev : (I64.wrapping_sub (UScalar.hcast .I64 x) (UScalar.hcast .I64 8380417#u64)).val =
        (x.val : Int) - 8380417 := by
      rw [I64.wrapping_sub_val_eq,h,show (UScalar.hcast .I64 8380417#u64).val = 8380417 by rfl,
        Int.bmod_eq_of_le (by omega) (by omega)]
    refine ⟨_,rfl,?_⟩
    rw [i64_cast_i32_val _ (by omega) (by omega),ev]
    exact ⟨by omega, by omega, by omega⟩
  · rename_i e
    change ¬ x.val > 4190208 at e
    refine ⟨_,rfl,?_⟩
    rw [i64_cast_i32_val _ (by omega) (by omega),h]
    exact ⟨by omega, by omega, by omega⟩

def Lane (j : Nat) (z m : I32) : Prop :=
  -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧
    z.val % (q : Int) = ((zetas[j]! : Int) * 2^32) % (q : Int) ∧
    m.bv = z.bv * QINV_I32.bv

private theorem mont_eq (x : Nat) :
    ((x * 4193792 % 8380417 : Nat) : Int) = ((x : Int) * 2^32) % (q : Int) := by
  rw [Int.natCast_emod,Int.natCast_mul]
  change ((x : Int) * 4193792) % 8380417 = ((x : Int) * 2^32) % 8380417
  rw [Int.mul_emod,Int.mul_emod (x : Int) (2^32)]
  rfl

private def Table (z m : Wide.Block I32) (n : Nat) : Prop :=
  ∀ j (hj : j < 256), j < n → Lane j (Wide.get z j hj) (Wide.get m j hj)

private theorem convert (t : Wide.Block U64)
    (ht : ∀ j (hj : j < 256), (Wide.get t j hj).val = zetas[j]! ∧ (Wide.get t j hj).val < 8380417)
    (rem : Nat) (i : Usize) (hi : i.val+rem = 256) (z m : Wide.Block I32) (hp : Table z m i.val) :
    ∃ a b, ZetasI32256.new_loop0
      8380417#i32 58728449#i32 4193792#u32 2365951#i32 2145647103#i32 8380417#i64
      8380417#u64 t 4193792#u64 z m i = ok (a,b) ∧ Table a b 256 := by
  induction rem generalizing i z m with
  | zero =>
    have e : i.val = 256 := by omega
    refine ⟨z,m,?_,e ▸ hp⟩
    unfold ZetasI32256.new_loop0
    rw [loop.eq_1]; simp [ZetasI32256.new_loop0.body, show ¬ i < 256#usize by scalar_tac]
  | succ rem ih =>
    have lt : i.val < 256 := by omega
    obtain ⟨et,lt'⟩ := ht _ lt
    obtain ⟨x,hx,ex⟩ := product_mod _ 4193792#u64 lt' (by decide)
    obtain ⟨y,hy,ly,uy,ey⟩ := centered_val x (by rw [ex]; exact Nat.mod_lt _ (by decide))
    let a : I32 := IScalar.cast .I32 y
    let b := I32.wrapping_mul a QINV_I32
    have he : Lane i.val a b := by
      refine ⟨ly,uy,?_,rfl⟩
      rw [ex,et] at ey
      exact ey.trans (mont_eq _)
    obtain ⟨k,hk,ek⟩ := wrapping_add_ok i 1#usize (by scalar_tac)
    change k.val = i.val+1 at ek
    have inv : Table (z.set i a) (m.set i b) k.val := by
      intro j hj hj'
      by_cases e : i.val = j
      · subst j; simpa only [Wide.get,Array.set_val_eq,List.getElem_set_self] using he
      · simpa only [Wide.get,Array.set_val_eq,List.getElem_set_ne e] using hp j hj (by omega)
    obtain ⟨u,v,hu,hv⟩ := ih k (by omega) _ _ inv
    have hs : ZetasI32256.new_loop0.body
        8380417#i32 58728449#i32 4193792#u32 2365951#i32 2145647103#i32 8380417#i64
        8380417#u64 t 4193792#u64 z m i = ok (.cont (z.set i a,m.set i b,k)) := by
      rw [ZetasI32256.new_loop0.body,ite_eq_left (show i < 256#usize from lt)]
      apply bind_step (array_index_ok t i lt)
      simp only [lift,bind_ok]
      apply bind_step hx
      apply bind_step hy
      apply bind_step (array_index_mut_ok z i lt)
      apply bind_step (array_index_ok (z.set i a) i lt)
      simp [ParamsI32.qinv_multiple,mul_i32_low_spec,array_index_mut_ok m i lt,hk]; exact ⟨rfl,rfl⟩
    refine ⟨u,v,?_,hv⟩
    unfold ZetasI32256.new_loop0 at hu ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hu

private theorem scale : ZetasI32256.new_loop1 8380417#u64 8#u32 1#u64 0#u32 = ok 8347681#u64 := by
  have go (rem : Nat) (i : U32) (x : U64) (hi : i.val+rem = 8)
      (hx : x.val = powModQ 4190209 i.val) (lt : x.val < 8380417) :
      ZetasI32256.new_loop1 8380417#u64 8#u32 x i = ok 8347681#u64 := by
    induction rem generalizing i x with
    | zero =>
      have e : x = 8347681#u64 := by
        apply UScalar.eq_of_val_eq
        rw [hx,show i.val = 8 by omega]; decide
      unfold ZetasI32256.new_loop1
      rw [loop.eq_1]; simp [ZetasI32256.new_loop1.body, show ¬ i < 8#u32 by scalar_tac,e]
    | succ n ih =>
      have div : core.num.U64.div_ceil 8380417#u64 2#u64 = ok 4190209#u64 := by rfl
      obtain ⟨y,hy,ey⟩ := product_mod _ 4190209#u64 lt (by decide)
      let k := U32.wrapping_add i 1#u32
      have ek : k.val = i.val+1 := by
        unfold k
        rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac)]; rfl
      have he := ih k y (by omega) (by rw [ey,hx,ek,powModQ];rfl)
        (by rw [ey]; exact Nat.mod_lt _ (by decide))
      have step : ZetasI32256.new_loop1.body 8380417#u64 8#u32 x i = ok (.cont (y,k)) := by
        simp only [ZetasI32256.new_loop1.body,show i < 8#u32 by scalar_tac,
          ↓reduceIte,div,bind_ok,lift,hy]; rfl
      unfold ZetasI32256.new_loop1 at he ⊢
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact he
  exact go 8 0#u32 1#u64 rfl rfl (by decide)

/-- The scalar transform's generated table, including both Montgomery
multipliers and the inverse scaling pair. -/
theorem zetas_refines :
    ∃ t, ZETAS = ok t ∧ t.q = 8380417#i32 ∧ t.inv_scale = 16382#i32 ∧
      t.inv_scale_qinv.bv = t.inv_scale.bv * QINV_I32.bv ∧
      ∀ j (hj : j < 256), Lane j (Wide.get t.zetas j hj) (Wide.get t.zetas_qinv j hj) := by
  obtain ⟨t,ht,et⟩ := powers_refines
  obtain ⟨z,m,hz,ez⟩ := convert t et 256 0#usize rfl
    (Array.repeat 256#usize 0#i32) (Array.repeat 256#usize 0#i32) (by simp [Table])
  refine ⟨⟨8380417#i32,z,m,16382#i32,I32.wrapping_mul 16382#i32 QINV_I32⟩,?_,rfl,rfl,rfl,
    fun j hj => ez j hj hj⟩
  unfold ZETAS
  rw [montgomery_constants,bind_ok,ZetasI32256.new]
  simp only [lift,bind_ok,trailing]
  apply bind_step ht
  apply bind_step hz
  apply bind_step scale
  have r : (U64.wrapping_mul 8347681#u64 4193792#u64 % 8380417#u64 : Result U64) =
      ok 16382#u64 := by rfl
  apply bind_step r
  have c : centered 16382#u64 8380417#u64 = ok 16382#i64 := by
    unfold centered
    simp only [show 16382#u64 < 8380417#u64 by decide,decide_true,massert,↓reduceIte,bind_ok,lift,
      show U64.wrapping_sub 8380417#u64 1#u64 = 8380416#u64 by decide,
      show (8380416#u64 / 2#u64 : Result U64) = ok 4190208#u64 by rfl,
      show ¬ 16382#u64 > 4190208#u64 by decide]
    rfl
  apply bind_step c
  rw [ParamsI32.qinv_multiple,mul_i32_low_spec,bind_ok]; rfl

end MlRelease65.Twiddle
