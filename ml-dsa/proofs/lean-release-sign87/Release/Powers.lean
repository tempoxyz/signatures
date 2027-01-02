import Release.WideReduce
import Release.Montgomery

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.montgomery
namespace MlRelease87.Twiddle
open Wide Wire DecodeStrict Sponge

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private def reversed (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => reversed x i ||| (((x >>> i) &&& 1) <<< (7-i))

private theorem rev_facts (n : Nat) (hn : n < 256) :
    reversed n 8 = bitRev8 n ∧ bitRev8 n < 256 ∧ bitRev8 (bitRev8 n) = n := by
  have h : ∀ i : Fin 256, reversed i.val 8 = bitRev8 i.val ∧ bitRev8 i.val < 256 ∧
      bitRev8 (bitRev8 i.val) = i.val := by decide +kernel
  exact h ⟨n,hn⟩

private def power (i : Nat) := if i < 256 then zetas[bitRev8 i]! else 8380416

/-- Check the shared constants by the generator's recurrence, including
the final power used by the order check. -/
private theorem table (n : Nat) (hn : n < 256) :
    power n < 8380417 ∧ power (n+1) = power n * 1753 % 8380417 := by
  have h : ∀ i : Fin 256, power i.val < 8380417 ∧
      power (i.val+1) = power i.val * 1753 % 8380417 := by decide +kernel
  exact h ⟨n,hn⟩

theorem trailing : Mono.usize_trailing_zeros 256#usize = ok 8#u32 := by
  unfold Mono.usize_trailing_zeros
  congr 1
  apply UScalar.eq_of_val_eq
  change ((256#usize).bv.ctz.setWidth 32).toNat = 8
  have chk (w : Nat) (hw : w = 32 ∨ w = 64) (b : BitVec w) (hb : b.toNat = 256) :
      (b.ctz.setWidth 32).toNat = 8 := by
    have e : b = BitVec.ofNat w 256 := by
      apply BitVec.eq_of_toNat_eq
      rw [hb,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      rcases hw with rfl|rfl <;> decide
    rw [e]; rcases hw with rfl|rfl <;> decide
  exact chk _ System.Platform.numBits_eq (256#usize).bv rfl

private theorem width : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits,h]

private theorem shl (a : Usize) (k : U32) (ha : a.val ≤ 1) (hk : k.val ≤ 8) :
    (Usize.wrapping_shl a k).val = a.val <<< k.val := by
  have h : 32 ≤ System.Platform.numBits := width
  have hw := width
  change (a.bv <<< (k.val % UScalarTy.Usize.numBits)).toNat = _
  rw [Nat.mod_eq_of_lt (by omega),BitVec.toNat_shiftLeft,UScalar.bv_toNat,Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) hk))
    (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))

theorem bitrev_refines (x : Usize) (hx : x.val < 256) :
    ∃ y, bitrev x 8#u32 = ok y ∧ y.val = bitRev8 x.val := by
  have go (rem : Nat) (out : Usize) (i : U32) (hi : i.val+rem = 8)
      (ho : out.val = reversed x.val i.val) :
      ∃ y, bitrev_loop x 8#u32 out i = ok y ∧ y.val = bitRev8 x.val := by
    induction rem generalizing out i with
    | zero =>
      refine ⟨out,?_,by rw [ho,show i.val = 8 by omega,(rev_facts _ hx).1]⟩
      unfold bitrev_loop
      rw [loop.eq_1]; simp [bitrev_loop.body,show ¬ i < 8#u32 by scalar_tac]
    | succ n ih =>
      let a := Usize.wrapping_shr x i
      let b : Usize := a &&& 1#usize
      let k := U32.wrapping_sub 7#u32 i
      let c := Usize.wrapping_shl b k
      let j := U32.wrapping_add i 1#u32
      have ea : a.val = x.val >>> i.val := by
        change (x.bv >>> (i.val % UScalarTy.Usize.numBits)).toNat = _
        rw [Nat.mod_eq_of_lt (by have := width; omega),BitVec.toNat_ushiftRight]; rfl
      have eb : b.val = a.val &&& 1 := BitVec.toNat_and a.bv (1#usize).bv
      have ek : k.val = 7 - i.val := wrapping_sub_val 7#u32 i (by scalar_tac)
      have ec : c.val = ((x.val >>> i.val) &&& 1) <<< (7 - i.val) := by
        unfold c
        rw [shl _ _ (by rw [eb]; exact Nat.and_le_right) (by omega),eb,ea,ek]
      have ej : j.val = i.val + 1 := by
        unfold j
        rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac)]; rfl
      have eo : (out ||| c : Usize).val = reversed x.val j.val := by
        have e : (out ||| c : Usize).val = out.val ||| c.val := BitVec.toNat_or _ _
        rw [e,ho,ec,ej,reversed]
      obtain ⟨y,hy,ey⟩ := ih (out ||| c) j (by omega) eo
      refine ⟨y,?_,ey⟩
      have hs : bitrev_loop.body x 8#u32 out i = ok (.cont (out ||| c,j)) := by
        simp only [bitrev_loop.body,show i < 8#u32 by scalar_tac,↓reduceIte,lift,bind_ok]; rfl
      unfold bitrev_loop at hy ⊢
      rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hy
  have h : x < Usize.wrapping_shl 1#usize 8#u32 := by
    change x.val < _
    rw [shl _ _ (by decide) (by decide)]; exact hx
  simp only [bitrev,lift,bind_ok,h,decide_true,massert,↓reduceIte]
  exact go 8 0#usize 0#u32 rfl rfl

theorem product_mod (a b : U64) (ha : a.val < 8380417) (hb : b.val < 8380417) :
    ∃ c, (U64.wrapping_mul a b % 8380417#u64 : Result U64) = ok c ∧
      c.val = a.val * b.val % 8380417 := by
  obtain ⟨c,hc,ec⟩ := success (U64.rem_spec (U64.wrapping_mul a b) (y := 8380417#u64) (by decide))
  refine ⟨c,hc,?_⟩
  rw [ec,U64.wrapping_mul_val_eq,UScalar.size_def,Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide))]; rfl

private def Filled (t : Block U64) (n : Nat) : Prop :=
  ∀ j (hj : j < 256), bitRev8 j < n → (get t j hj).val = zetas[j]!

private theorem fill (rem : Nat) (i : Usize) (acc : U64) (t : Block U64)
    (hi : i.val + rem = 256) (ha : acc.val = power i.val) (ht : Filled t i.val) :
    ∃ u, powers_loop 8380417#u64 1753#u64 t acc i = ok (u,8380416#u64) ∧ Filled u 256 := by
  induction rem generalizing i acc t with
  | zero =>
    have ei : i.val = 256 := by omega
    have ea : acc = 8380416#u64 := UScalar.eq_of_val_eq (by rw [ha,ei]; rfl)
    refine ⟨t,?_,ei ▸ ht⟩
    unfold powers_loop
    rw [loop.eq_1]; simp [powers_loop.body, show ¬ i < 256#usize by scalar_tac,ea]
  | succ rem ih =>
    have lt : i.val < 256 := by omega
    obtain ⟨r,hr,er⟩ := bitrev_refines i lt
    have lr : r.val < 256 := er.symm ▸ (rev_facts _ lt).2.1
    obtain ⟨k,hk,ek⟩ := wrapping_add_ok i 1#usize (by scalar_tac)
    change k.val = i.val+1 at ek
    obtain ⟨la,hp⟩ := table _ lt
    obtain ⟨v,hv,ev⟩ := product_mod acc 1753#u64 (ha.symm ▸ la) (by decide)
    have hnext : v.val = power k.val := by rw [ev,ha,ek,hp]; rfl
    have hnew : Filled (t.set r acc) k.val := by
      intro j hj hj'
      unfold Wide.get
      simp only [Array.set_val_eq]
      by_cases eq : r.val = j
      · subst j
        rw [List.getElem_set_self,ha,er,power,ite_eq_left lt]
      · have ne : bitRev8 j ≠ i.val := by
          intro h
          exact eq (er.trans (by rw [← h,(rev_facts _ hj).2.2]))
        rw [List.getElem_set_ne eq]
        exact ht j hj (by omega)
    obtain ⟨u,hu,eu⟩ := ih k v (t.set r acc) (by omega) hnext hnew
    have hs : powers_loop.body 8380417#u64 1753#u64 t acc i =
        ok (.cont (t.set r acc,v,k)) := by
      simp [powers_loop.body, show i < 256#usize from lt,trailing,hr,array_index_mut_ok t r lr,
        lift,hv,hk]
    refine ⟨u,?_,eu⟩
    unfold powers_loop at hu ⊢
    rw [loop.eq_1]; dsimp only; rw [hs,bind_ok]; exact hu

/-- The extracted generator stores all 256 entries in FIPS bit-reversed
order and returns successfully from its final order check. -/
theorem powers_refines :
    ∃ t, powers 8380417#u64 1753#u64 = ok t ∧
      ∀ j (hj : j < 256), (get t j hj).val = zetas[j]! ∧ (get t j hj).val < 8380417 := by
  obtain ⟨t,ht,et⟩ := fill 256 0#usize 1#u64 (Array.repeat 256#usize 0#u64) rfl
    (by change 1 = power 0; decide +kernel) (by simp [Filled])
  refine ⟨t,?_,?_⟩
  · have e : core.num.Usize.is_power_of_two 256#usize = ok true := by rfl
    have hm : 8380417#u64 ≤ UScalar.cast .U64 core.num.U32.MAX := by
      unfold core.num.U32.MAX; decide
    simp only [powers,bind_ok,↓reduceIte, show 256#usize ≥ 2#usize by decide,e,lift,hm,
      show 1753#u64 > 1#u64 by decide,show 1753#u64 < 8380417#u64 by decide,ht,
      show U64.wrapping_sub 8380417#u64 1#u64 = 8380416#u64 by decide]; rfl
  · intro j hj
    obtain ⟨_,lj,ej⟩ := rev_facts j hj
    have h := (table _ lj).1
    rw [power,ite_eq_left lj,ej] at h
    exact ⟨et _ hj lj,by rw [et _ hj lj]; exact h⟩

end MlRelease87.Twiddle
