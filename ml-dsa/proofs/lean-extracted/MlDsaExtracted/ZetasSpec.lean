import MlDsaExtracted.MontSpec

/-!
# ML-DSA Twiddle Table Specifications (`ZETAS`, `avx2::ZETAS`, `INVERSE_256`, `R2`)

Proves that both the portable `ml_dsa.ntt.ZETAS` and the AVX2 `ml_dsa.ntt.avx2.ZETAS`,
`INVERSE_256`, and `R2` constants terminate without panic and match VCVio's `vcvioZeta k * R_ZMOD`
and `MLDSA.Concrete.nInv * R_ZMOD` with centered signed bounds `[-4190208, 4190208]`.
-/

namespace MlDsaExtracted.ZetasSpec

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge MlDsaExtracted.MontSpec

private theorem loop_step_done {α β : Type} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β} (h : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {body : α → Result (ControlFlow α β)}
    {a a' : α} {b : β} (h1 : body a = ok (cont a')) (h2 : loop body a' = ok b) :
    loop body a = ok b := by
  rw [loop.eq_1, h1, bind_ok]; exact h2

private theorem nat_mod_q_zmod (n : Nat) :
    (((n % 8380417 : Nat) : MLDSA.Coeff)) = ((n : Nat) : MLDSA.Coeff) := by
  have hdiv := Nat.div_add_mod n 8380417
  have hq0 : ((8380417 : Nat) : MLDSA.Coeff) = 0 := ZMod.natCast_self 8380417
  calc (((n % 8380417 : Nat) : MLDSA.Coeff))
      = ((8380417 : Nat) : MLDSA.Coeff) * ((n / 8380417 : Nat) : MLDSA.Coeff) +
          ((n % 8380417 : Nat) : MLDSA.Coeff) := by rw [hq0, zero_mul, zero_add]
    _ = ((8380417 * (n / 8380417) + n % 8380417 : Nat) : MLDSA.Coeff) := by
        rw [Nat.cast_add, Nat.cast_mul]
    _ = ((n : Nat) : MLDSA.Coeff) := by rw [hdiv]

private theorem numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

set_option maxRecDepth 2000 in
/-- Helper: `MLDSA.Concrete.bitRev8 n < 256` for `n < 256`. -/
theorem bitRev8_lt_256 (n : Nat) (hn : n < 256) : MLDSA.Concrete.bitRev8 n < 256 := by
  have h : ∀ m : Fin 256, MLDSA.Concrete.bitRev8 m.val < 256 := by decide
  exact h ⟨n, hn⟩

set_option maxRecDepth 2000 in
/-- Helper: `U8.reverse_bits` agrees with `MLDSA.Concrete.bitRev8`. -/
theorem u8_reverse_bits_spec (x : U8) :
    ∃ r : U8, core.num.U8.reverse_bits x = ok r ∧ r.val = MLDSA.Concrete.bitRev8 x.val := by
  unfold core.num.U8.reverse_bits
  refine ⟨_, rfl, ?_⟩
  have h : ∀ m : Fin 256,
      (((m.val % 2) * 128 + ((m.val / 2) % 2) * 64 + ((m.val / 4) % 2) * 32 +
        ((m.val / 8) % 2) * 16 + ((m.val / 16) % 2) * 8 + ((m.val / 32) % 2) * 4 +
        ((m.val / 64) % 2) * 2 + (m.val / 128) % 2) % 256) = MLDSA.Concrete.bitRev8 m.val := by
    decide
  have hlt : x.val < 256 := by scalar_tac
  change (((x.val % 2) * 128 + ((x.val / 2) % 2) * 64 + ((x.val / 4) % 2) * 32 +
        ((x.val / 8) % 2) * 16 + ((x.val / 16) % 2) * 8 + ((x.val / 32) % 2) * 4 +
        ((x.val / 64) % 2) * 2 + (x.val / 128) % 2) % 256) = MLDSA.Concrete.bitRev8 x.val
  exact h ⟨x.val, hlt⟩

/-- Helper: bit-reversal partial sum for `bitrev_loop`. -/
private def bitRev8Prefix (x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => bitRev8Prefix x i ||| (((x >>> i) &&& 1) <<< (7 - i))

set_option maxRecDepth 2000 in
private theorem bitRev8Prefix_eq_bitRev8 (n : Nat) (hn : n < 256) :
    bitRev8Prefix n 8 = MLDSA.Concrete.bitRev8 n := by
  have h : ∀ m : Fin 256, bitRev8Prefix m.val 8 = MLDSA.Concrete.bitRev8 m.val := by decide
  exact h ⟨n, hn⟩

/-- `module_lattice.montgomery.bitrev_loop` computes `bitRev8Prefix x 8 = bitRev8 x`. -/
private theorem bitrev_loop_spec (x : Usize) (hx : x.val < 256) :
    ∀ (rem : Nat) (out : Usize) (i : U32),
      i.val + rem = 8 → out.val = bitRev8Prefix x.val i.val →
      ∃ r : Usize, module_lattice.montgomery.bitrev_loop x 8#u32 out i = ok r ∧
        r.val = MLDSA.Concrete.bitRev8 x.val := by
  intro rem
  induction rem with
  | zero =>
    intro out i hi hout
    refine ⟨out, ?_, ?_⟩
    · unfold module_lattice.montgomery.bitrev_loop
      apply loop_step_done; dsimp only
      unfold module_lattice.montgomery.bitrev_loop.body
      have hnl : ¬(i < 8#u32) := by scalar_tac
      simp only [hnl, ↓reduceIte]
    · rw [hout, show i.val = 8 by omega, bitRev8Prefix_eq_bitRev8 x.val hx]
  | succ rem ih =>
    intro out i hi hout
    have hilt : i < 8#u32 := by scalar_tac
    have hnb := numBits_ge_32
    obtain ⟨s1, hs1, hs1_v⟩ := of_wp (e := x >>> i) (P := fun s1 => s1.val = x.val >>> i.val)
      (by step as ⟨s1, hs1v⟩; exact hs1v)
    have hs2_v : (s1 &&& 1#usize).val = (x.val >>> i.val) &&& 1 := by
      have h1 : (s1 &&& 1#usize).val = s1.val &&& (1#usize).val := BitVec.toNat_and s1.bv (1#usize).bv
      rw [h1, hs1_v]; rfl
    have h7 : (8#u32 : U32) - 1#u32 = ok 7#u32 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
    obtain ⟨sh, hsh, hsh_v⟩ := of_wp (e := 7#u32 - i) (P := fun sh => sh.val = 7 - i.val)
      (by step; scalar_tac)
    obtain ⟨s5, hs5, hs5_v⟩ := of_wp (e := (s1 &&& 1#usize) <<< sh)
      (P := fun s5 => s5.val = ((x.val >>> i.val) &&& 1) <<< (7 - i.val)) (by
        step as ⟨s5, hs5v, _⟩
        rw [hs5v, hs2_v, hsh_v]
        have hlt256 : ((x.val >>> i.val) &&& 1) <<< (7 - i.val) < 256 := by
          have hb : (x.val >>> i.val) &&& 1 ≤ 1 := Nat.and_le_right
          rw [Nat.shiftLeft_eq]
          have hp : 2 ^ (7 - i.val) ≤ 128 := by
            have : 7 - i.val ≤ 7 := by omega
            calc 2 ^ (7 - i.val) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) this
              _ = 128 := by decide
          nlinarith
        have hsize : 256 ≤ Usize.size := by scalar_tac
        exact Nat.mod_eq_of_lt (by omega))
    have hout1_v : (out ||| s5).val = bitRev8Prefix x.val (i.val + 1) := by
      have h1 : (out ||| s5).val = out.val ||| s5.val := BitVec.toNat_or out.bv s5.bv
      rw [h1, hout, hs5_v]; rfl
    obtain ⟨i6, hi6, hi6_v⟩ := of_wp (e := i + 1#u32) (P := fun i6 => i6.val = i.val + 1)
      (by step; scalar_tac)
    obtain ⟨r, hr, hrv⟩ := ih (out ||| s5) i6 (by omega) (by rw [hi6_v]; exact hout1_v)
    refine ⟨r, ?_, hrv⟩
    unfold module_lattice.montgomery.bitrev_loop
    apply loop_step_cont (a' := (out ||| s5, i6))
    · dsimp only; unfold module_lattice.montgomery.bitrev_loop.body
      simp only [hilt, ↓reduceIte, hs1, bind_ok, lift, h7, hsh, hs5, hi6]
    · exact hr

/-- `module_lattice.montgomery.bitrev x 8#u32` computes `MLDSA.Concrete.bitRev8 x.val`. -/
theorem bitrev_8_spec (x : Usize) (hx : x.val < 256) :
    ∃ r : Usize, module_lattice.montgomery.bitrev x 8#u32 = ok r ∧
      r.val = MLDSA.Concrete.bitRev8 x.val := by
  unfold module_lattice.montgomery.bitrev
  have hnb := numBits_ge_32
  have hsh : (1#usize : Usize) <<< 8#u32 = ok 256#usize := eq_ok_of_wp (by
    step as ⟨v, hv, _⟩
    apply UScalar.eq_of_val_eq
    have hlt : 256 < Usize.size := by scalar_tac
    rw [hv, show (1 : Nat) <<< 8 = 256 by decide, Nat.mod_eq_of_lt hlt]
    have h256 : (256#usize).val = 256 := by scalar_tac
    exact h256.symm)
  rw [hsh, bind_ok]
  have hlt : x < 256#usize := by scalar_tac
  simp only [hlt, decide_true, massert, ↓reduceIte, bind_ok]
  exact bitrev_loop_spec x hx 8 0#usize 0#u32 (by decide) rfl

/-- Helper: `Usize.trailing_zeros 256#usize = ok 8#u32`. -/
theorem usize_trailing_zeros_256 :
    core.num.Usize.trailing_zeros 256#usize = ok 8#u32 := by
  unfold core.num.Usize.trailing_zeros
  have h256 : (256#usize).val = 256 := by scalar_tac
  rw [h256]
  simp only [show (256 = 0) = false by decide]
  congr 1; apply UScalar.eq_of_val_eq
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; decide
  · rw [h64]; decide

/-- Loop 0 of `ZetasI32256::new` fills `pow[k] = 1753^k mod q` and returns `acc = 1753^256 mod q = q - 1`. -/
private theorem zetas_new_loop0_spec :
    ∀ (rem : Nat) (pow : Array U64 256#usize) (acc : U64) (i : Usize),
      i.val + rem = 256 →
      acc.val < 8380417 →
      ((acc.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ i.val →
      (∀ k : Nat, (hk : k < 256) → k < i.val →
        (pow.val[k]'(by rw [pow.property]; exact hk)).val < 8380417 ∧
        (((pow.val[k]'(by rw [pow.property]; exact hk)).val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ k) →
      ∃ (pow' : Array U64 256#usize) (acc' : U64),
        module_lattice.montgomery.ZetasI32256.new_loop0 8380417#u64 1753#u64 pow acc i = ok (pow', acc') ∧
        acc'.val < 8380417 ∧
        ((acc'.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ 256 ∧
        (∀ k : Nat, (hk : k < 256) →
          (pow'.val[k]'(by rw [pow'.property]; exact hk)).val < 8380417 ∧
          (((pow'.val[k]'(by rw [pow'.property]; exact hk)).val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ k) := by
  intro rem
  induction rem with
  | zero =>
    intro pow acc i hi hacc_lt hacc_eq hpow
    have hi256 : i.val = 256 := by omega
    refine ⟨pow, acc, ?_, hacc_lt, by rw [← hi256]; exact hacc_eq, fun k hk => hpow k hk (by omega)⟩
    unfold module_lattice.montgomery.ZetasI32256.new_loop0
    apply loop_step_done; dsimp only
    unfold module_lattice.montgomery.ZetasI32256.new_loop0.body
    have hnl : ¬(i < 256#usize) := by scalar_tac
    simp only [hnl, ↓reduceIte]
  | succ rem ih =>
    intro pow acc i hi hacc_lt hacc_eq hpow
    have hilt : i < 256#usize := by scalar_tac
    obtain ⟨⟨_, back⟩, hidx, hback⟩ := of_wp (e := Array.index_mut_usize pow i)
      (P := fun p => ∀ v, (p.2 v).val = pow.val.set i.val v) (by
        step as ⟨x, _, hback⟩; rw [hback]; simp)
    obtain ⟨i1, hi1, hi1_v⟩ := of_wp (e := acc * 1753#u64) (P := fun i1 => i1.val = acc.val * 1753)
      (by step as ⟨v, hv⟩; exact hv)
    obtain ⟨acc1, hacc1, hacc1_v⟩ := of_wp (e := i1 % 8380417#u64)
      (P := fun acc1 => acc1.val = (acc.val * 1753) % 8380417)
      (by step as ⟨v, hv⟩; rw [hv, hi1_v])
    obtain ⟨i2, hi2, hi2_v⟩ := of_wp (e := i + 1#usize) (P := fun i2 => i2.val = i.val + 1)
      (by step; scalar_tac)
    set pow1 := back acc
    have hacc1_lt : acc1.val < 8380417 := by rw [hacc1_v]; exact Nat.mod_lt _ (by decide)
    have hacc1_eq : ((acc1.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ i2.val := by
      rw [hacc1_v, hi2_v, pow_succ, nat_mod_q_zmod, Nat.cast_mul, hacc_eq]; rfl
    have hpow1 : ∀ k : Nat, (hk : k < 256) → k < i2.val →
        (pow1.val[k]'(by rw [pow1.property]; exact hk)).val < 8380417 ∧
        (((pow1.val[k]'(by rw [pow1.property]; exact hk)).val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ k := by
      intro k hk hki2
      have hset : pow1.val = pow.val.set i.val acc := hback acc
      by_cases hki : k = i.val
      · subst hki
        have hget : pow1.val[i.val]'(by rw [pow1.property]; exact hk) = acc := by
          simp [hset]
        rw [hget]; exact ⟨hacc_lt, hacc_eq⟩
      · have hget : pow1.val[k]'(by rw [pow1.property]; exact hk) =
            pow.val[k]'(by rw [pow.property]; exact hk) := by
          simp [hset, List.getElem_set_ne (Ne.symm hki)]
        rw [hget]; exact hpow k hk (by omega)
    obtain ⟨pow', acc', hloop, hlt', heq', hpow'⟩ := ih pow1 acc1 i2 (by omega) hacc1_lt hacc1_eq hpow1
    refine ⟨pow', acc', ?_, hlt', heq', hpow'⟩
    unfold module_lattice.montgomery.ZetasI32256.new_loop0
    apply loop_step_cont (a' := (pow1, acc1, i2))
    · dsimp only; unfold module_lattice.montgomery.ZetasI32256.new_loop0.body
      simp only [hilt, ↓reduceIte, hidx, bind_ok, hi1, hacc1, hi2]; rfl
    · exact hloop

/-- Loop 1 of `ZetasI32256::new` fills centered Montgomery twiddles `zetas[k]` and `zetas_qinv[k]`. -/
private theorem zetas_new_loop1_spec (pow : Array U64 256#usize)
    (hpow : ∀ k : Nat, (hk : k < 256) →
      (pow.val[k]'(by rw [pow.property]; exact hk)).val < 8380417 ∧
      (((pow.val[k]'(by rw [pow.property]; exact hk)).val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ k) :
    ∀ (rem : Nat) (zetas zetas_qinv : Array I32 256#usize) (i6 : Usize),
      i6.val + rem = 256 →
      (∀ k : Nat, (hk : k < 256) → k < i6.val →
        let zk := zetas.val[k]'(by rw [zetas.property]; exact hk);
        let zqk := zetas_qinv.val[k]'(by rw [zetas_qinv.property]; exact hk);
        -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
        ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD ∧
        zqk.bv = zk.bv * QINV_I32.bv) →
      ∃ (zetas' zetas_qinv' : Array I32 256#usize),
        module_lattice.montgomery.ZetasI32256.new_loop1
          8380417#i32 58728449#i32 4193792#u32 2365951#i32 2145647103#i32 8380417#i64
          8380417#u64 8#u32 pow 4193792#u64 zetas zetas_qinv i6 = ok (zetas', zetas_qinv') ∧
        (∀ k : Nat, (hk : k < 256) →
          let zk := zetas'.val[k]'(by rw [zetas'.property]; exact hk);
          let zqk := zetas_qinv'.val[k]'(by rw [zetas_qinv'.property]; exact hk);
          -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
          ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD ∧
          zqk.bv = zk.bv * QINV_I32.bv) := by
  intro rem
  induction rem with
  | zero =>
    intro zetas zetas_qinv i6 hi hinv
    refine ⟨zetas, zetas_qinv, ?_, fun k hk => hinv k hk (by omega)⟩
    unfold module_lattice.montgomery.ZetasI32256.new_loop1
    apply loop_step_done; dsimp only
    unfold module_lattice.montgomery.ZetasI32256.new_loop1.body
    have hnl : ¬(i6 < 256#usize) := by scalar_tac
    simp only [hnl, ↓reduceIte]
  | succ rem ih =>
    intro zetas zetas_qinv i6 hi hinv
    have hilt : i6 < 256#usize := by scalar_tac
    obtain ⟨br, hbr, hbr_v⟩ := bitrev_8_spec i6 (by omega)
    have hbr_lt : br.val < 256 := by rw [hbr_v]; exact bitRev8_lt_256 i6.val (by omega)
    obtain ⟨pv, hpv, hpv_eq⟩ := of_wp (e := Array.index_usize pow br)
      (P := fun pv => pv = pow.val[br.val]'(by rw [pow.property]; exact hbr_lt))
      (by step as ⟨pv, hpv'⟩; exact hpv')
    have hpv_spec := hpow br.val hbr_lt
    rw [← hpv_eq] at hpv_spec
    obtain ⟨i9, hi9, hi9_v⟩ := of_wp (e := pv * 4193792#u64) (P := fun i9 => i9.val = pv.val * 4193792)
      (by step as ⟨v, hv⟩; exact hv)
    obtain ⟨i10, hi10, hi10_v⟩ := of_wp (e := i9 % 8380417#u64)
      (P := fun i10 => i10.val = (pv.val * 4193792) % 8380417)
      (by step as ⟨v, hv⟩; rw [hv, hi9_v])
    have hi10_lt : i10.val < 8380417 := by rw [hi10_v]; exact Nat.mod_lt _ (by decide)
    obtain ⟨i11, hi11, hi11_lo, hi11_hi, hi11_eq⟩ := centered_spec i10 hi10_lt
    obtain ⟨⟨_, back_z⟩, hidx_z, hback_z⟩ := of_wp (e := Array.index_mut_usize zetas i6)
      (P := fun p => ∀ v, (p.2 v).val = zetas.val.set i6.val v) (by
        step as ⟨x, _, hback⟩; rw [hback]; simp)
    set zi : I32 := IScalar.cast .I32 i11
    have hzi_val : zi.val = i11.val := by
      let xb : BitVec 64 := i11.bv
      have h1 : zi.val = (BitVec.signExtend 32 xb).toInt := rfl
      have hse : BitVec.signExtend 32 xb = BitVec.setWidth 32 xb := by
        ext k hk; simp [BitVec.getElem_signExtend, show k < 64 by omega]
      rw [h1, hse, BitVec.toInt_setWidth]
      have hxv : xb.toInt = i11.val := rfl
      rw [BitVec.toInt_eq_toNat_cond] at hxv
      have hlt64 : xb.toNat < 2 ^ 64 := xb.isLt
      split at hxv
      · rw [hxv, Int.bmod_eq_of_le (by omega) (by omega)]
      · have hnat : (xb.toNat : Int) = i11.val + 2 ^ 64 := by omega
        rw [hnat, Int.bmod_def]
        have hmod : (i11.val + 2 ^ 64) % ((2 ^ 32 : Nat) : Int) = i11.val % ((2 ^ 32 : Nat) : Int) := by
          rw [show (2 ^ 64 : Int) = (2 ^ 32 : Int) * ((2 ^ 32 : Nat) : Int) by decide, Int.add_mul_emod_self_right]
        rw [hmod, ← Int.bmod_def, Int.bmod_eq_of_le (by omega) (by omega)]
    set zetas1 := back_z zi
    have hi6_lt256 : i6.val < 256 := by omega
    have hzetas1_get : zetas1.val[i6.val]'(by rw [zetas1.property]; exact hi6_lt256) = zi := by
      simp [zetas1, hback_z zi]
    obtain ⟨i13, hi13, hi13_eq⟩ := of_wp (e := Array.index_usize zetas1 i6)
      (P := fun v => v = zi) (by step as ⟨v, hv⟩; rw [hv, hzetas1_get])
    have hqinv_call : module_lattice.montgomery.ParamsI32.qinv_multiple
        { q := 8380417#i32, qinv := 58728449#i32, r_mod_q := 4193792#u32,
          r2 := 2365951#i32, r2_qinv := 2145647103#i32, q_i64 := 8380417#i64 } i13 =
        ok ⟨zi.bv * QINV_I32.bv⟩ := by
      unfold module_lattice.montgomery.ParamsI32.qinv_multiple
      rw [hi13_eq, mul_i32_low_spec]
    obtain ⟨⟨_, back_zq⟩, hidx_zq, hback_zq⟩ := of_wp (e := Array.index_mut_usize zetas_qinv i6)
      (P := fun p => ∀ v, (p.2 v).val = zetas_qinv.val.set i6.val v) (by
        step as ⟨x, _, hback⟩; rw [hback]; simp)
    obtain ⟨i15, hi15, hi15_v⟩ := of_wp (e := i6 + 1#usize) (P := fun v => v.val = i6.val + 1)
      (by step; scalar_tac)
    set zetas_qinv1 := back_zq ⟨zi.bv * QINV_I32.bv⟩
    have hzi_zmod : ((zi.val : Int) : MLDSA.Coeff) = vcvioZeta i6.val * R_ZMOD := by
      rw [hzi_val, hi11_eq, hi10_v, nat_mod_q_zmod, Nat.cast_mul, hpv_spec.2, hbr_v, r_zmod_eq]
      unfold vcvioZeta; norm_cast
    have hinv1 : ∀ k : Nat, (hk : k < 256) → k < i15.val →
        let zk := zetas1.val[k]'(by rw [zetas1.property]; exact hk);
        let zqk := zetas_qinv1.val[k]'(by rw [zetas_qinv1.property]; exact hk);
        -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
        ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD ∧
        zqk.bv = zk.bv * QINV_I32.bv := by
      intro k hk hki15
      by_cases hki : k = i6.val
      · subst hki
        have hz1 : zetas1.val[i6.val]'(by rw [zetas1.property]; exact hk) = zi := hzetas1_get
        have hzq1 : zetas_qinv1.val[i6.val]'(by rw [zetas_qinv1.property]; exact hk) = ⟨zi.bv * QINV_I32.bv⟩ := by
          simp [zetas_qinv1, hback_zq _]
        dsimp only; rw [hz1, hzq1]
        exact ⟨by omega, by omega, hzi_zmod, rfl⟩
      · have hz1 : zetas1.val[k]'(by rw [zetas1.property]; exact hk) =
            zetas.val[k]'(by rw [zetas.property]; exact hk) := by
          simp [zetas1, hback_z _, List.getElem_set_ne (Ne.symm hki)]
        have hzq1 : zetas_qinv1.val[k]'(by rw [zetas_qinv1.property]; exact hk) =
            zetas_qinv.val[k]'(by rw [zetas_qinv.property]; exact hk) := by
          simp [zetas_qinv1, hback_zq _, List.getElem_set_ne (Ne.symm hki)]
        dsimp only; rw [hz1, hzq1]
        exact hinv k hk (by omega)
    obtain ⟨zetas', zetas_qinv', hloop, hinv'⟩ := ih zetas1 zetas_qinv1 i15 (by omega) hinv1
    refine ⟨zetas', zetas_qinv', ?_, hinv'⟩
    unfold module_lattice.montgomery.ZetasI32256.new_loop1
    apply loop_step_cont (a' := (zetas1, zetas_qinv1, i15))
    · dsimp only; unfold module_lattice.montgomery.ZetasI32256.new_loop1.body
      have bind_ok_prod : ∀ {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ),
          (do let (x, y) ← ok (a, b); f x y) = f a b := fun _ _ _ => by simp [bind_ok]
      simp only [hilt, ↓reduceIte, hbr, bind_ok, hpv, hi9, hi10, hi11, lift]
      rw [hidx_z, bind_ok_prod]
      simp only [zetas1, zi] at hi13
      rw [hi13, bind_ok, hqinv_call, bind_ok, hidx_zq, bind_ok_prod, hi15, bind_ok]
    · exact hloop

/-- Loop 2 of `ZetasI32256::new` computes `((q+1)/2)^8 mod q = 8347681`. -/
private theorem zetas_new_loop2_spec :
    module_lattice.montgomery.ZetasI32256.new_loop2 8380417#u64 8#u32 1#u64 0#u32 = ok 8347681#u64 := by
  have hinv : ∀ (rem : Nat) (scale : U64) (i : U32),
      i.val + rem = 8 → scale.val < 8380417 →
      ((scale.val : Nat) : MLDSA.Coeff) = ((4190209 : Nat) : MLDSA.Coeff) ^ i.val →
      ∃ s : U64, module_lattice.montgomery.ZetasI32256.new_loop2 8380417#u64 8#u32 scale i = ok s ∧
        s.val < 8380417 ∧ ((s.val : Nat) : MLDSA.Coeff) = ((4190209 : Nat) : MLDSA.Coeff) ^ 8 := by
    intro rem
    induction rem with
    | zero =>
      intro scale i hi hlt heq
      have hi8 : i.val = 8 := by omega
      refine ⟨scale, ?_, hlt, by rw [← hi8]; exact heq⟩
      unfold module_lattice.montgomery.ZetasI32256.new_loop2
      apply loop_step_done; dsimp only
      unfold module_lattice.montgomery.ZetasI32256.new_loop2.body
      have hnl : ¬(i < 8#u32) := by scalar_tac
      simp only [hnl, ↓reduceIte]
    | succ rem ih =>
      intro scale i hi hlt heq
      have hilt : i < 8#u32 := by scalar_tac
      have hdc : core.num.U64.div_ceil 8380417#u64 2#u64 = ok 4190209#u64 :=
        eq_ok_of_wp (by step as ⟨x, hx⟩; apply UScalar.eq_of_val_eq; rw [hx]; decide)
      obtain ⟨i2, hi2, hi2_v⟩ := of_wp (e := scale * 4190209#u64) (P := fun v => v.val = scale.val * 4190209)
        (by step as ⟨v, hv⟩; exact hv)
      obtain ⟨scale1, hsc1, hsc1_v⟩ := of_wp (e := i2 % 8380417#u64)
        (P := fun v => v.val = (scale.val * 4190209) % 8380417)
        (by step as ⟨v, hv⟩; rw [hv, hi2_v])
      obtain ⟨i3, hi3, hi3_v⟩ := of_wp (e := i + 1#u32) (P := fun v => v.val = i.val + 1)
        (by step; scalar_tac)
      have hsc1_lt : scale1.val < 8380417 := by rw [hsc1_v]; exact Nat.mod_lt _ (by decide)
      have hsc1_eq : ((scale1.val : Nat) : MLDSA.Coeff) = ((4190209 : Nat) : MLDSA.Coeff) ^ i3.val := by
        rw [hsc1_v, hi3_v, pow_succ, nat_mod_q_zmod, Nat.cast_mul, heq]
      obtain ⟨s, hs, hslt, hseq⟩ := ih scale1 i3 (by omega) hsc1_lt hsc1_eq
      refine ⟨s, ?_, hslt, hseq⟩
      unfold module_lattice.montgomery.ZetasI32256.new_loop2
      apply loop_step_cont (a' := (scale1, i3))
      · dsimp only; unfold module_lattice.montgomery.ZetasI32256.new_loop2.body
        simp only [hilt, ↓reduceIte, hdc, bind_ok, hi2, hsc1, hi3]
      · exact hs
  obtain ⟨s, hs, hslt, hseq⟩ := hinv 8 1#u64 0#u32 (by decide) (by decide) (by simp)
  have h419 : ((4190209 : Nat) : MLDSA.Coeff) ^ 8 = ((8347681 : Nat) : MLDSA.Coeff) := by
    have hq0 : ((8380417 : Nat) : MLDSA.Coeff) = 0 := ZMod.natCast_self 8380417
    have h2 : ((2 : Nat) : MLDSA.Coeff) * ((4190209 : Nat) : MLDSA.Coeff) = 1 := by
      rw [← Nat.cast_mul, show (2 : Nat) * 4190209 = 8380417 + 1 by decide, Nat.cast_add, hq0, zero_add]; norm_cast
    have h256 : ((256 : Nat) : MLDSA.Coeff) * ((8347681 : Nat) : MLDSA.Coeff) = 1 := by
      rw [← Nat.cast_mul, show (256 : Nat) * 8347681 = 255 * 8380417 + 1 by decide,
          Nat.cast_add, Nat.cast_mul, hq0, mul_zero, zero_add]; norm_cast
    have hpow : ((256 : Nat) : MLDSA.Coeff) * ((4190209 : Nat) : MLDSA.Coeff) ^ 8 = 1 := by
      have h28 : ((256 : Nat) : MLDSA.Coeff) = ((2 : Nat) : MLDSA.Coeff) ^ 8 := by norm_cast
      rw [h28, ← mul_pow, h2, one_pow]
    calc ((4190209 : Nat) : MLDSA.Coeff) ^ 8
        = ((8347681 : Nat) : MLDSA.Coeff) * (((256 : Nat) : MLDSA.Coeff) * ((4190209 : Nat) : MLDSA.Coeff) ^ 8) := by
          rw [← mul_assoc, mul_comm ((8347681 : Nat) : MLDSA.Coeff) ((256 : Nat) : MLDSA.Coeff), h256, one_mul]
      _ = ((8347681 : Nat) : MLDSA.Coeff) := by rw [hpow, mul_one]
  rw [h419] at hseq
  have hval_eq : s.val = 8347681 := by
    have h1 := congrArg ZMod.val hseq
    change s.val % 8380417 = 8347681 % 8380417 at h1
    rwa [Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt (by decide : 8347681 < 8380417)] at h1
  rw [hs]; congr 1; apply UScalar.eq_of_val_eq; exact hval_eq

/-- Complete specification of `ml_dsa.ntt.ZETAS`. -/
theorem ml_dsa_ntt_zetas_spec :
    ∃ z : module_lattice.montgomery.Zetas,
      ml_dsa.ntt.ZETAS = ok z ∧
      z.q = 8380417#i32 ∧
      z.inv_scale = 16382#i32 ∧
      z.inv_scale_qinv.bv = z.inv_scale.bv * QINV_I32.bv ∧
      (∀ k : Nat, (hk : k < 256) →
        let zk := z.zetas.val[k]'(by rw [z.zetas.property]; exact hk);
        let zqk := z.zetas_qinv.val[k]'(by rw [z.zetas_qinv.property]; exact hk);
        -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
        ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD ∧
        zqk.bv = zk.bv * QINV_I32.bv) := by
  unfold ml_dsa.ntt.ZETAS
  rw [montgomery_const_spec, bind_ok]
  unfold module_lattice.montgomery.ZetasI32256.new
  have hne128 : (256#usize : Usize) ≠ 128#usize := by decide
  simp only [hne128, ↓reduceIte, bind_ok, lift,
    show IScalar.hcast .U64 8380417#i64 = 8380417#u64 by decide,
    show UScalar.cast .U64 1753#u32 = 1753#u64 by decide,
    show (1753#u64 > 1#u64) = true by decide,
    show (1753#u64 < 8380417#u64) = true by decide,
    usize_trailing_zeros_256]
  obtain ⟨pow1, acc, hloop0, hacc_lt, hacc_eq, hpow1⟩ := zetas_new_loop0_spec 256
    (Array.repeat 256#usize 0#u64) 1#u64 0#usize (by decide) (by decide) (by simp)
    (fun k _ hk0 => by have : (0#usize).val = 0 := rfl; omega)
  have bind_ok_prod : ∀ {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ),
      (do let (x, y) ← ok (a, b); f x y) = f a b := fun _ _ _ => by simp [bind_ok]
  rw [hloop0, bind_ok_prod]
  have hq1 : (8380417#u64 : U64) - 1#u64 = ok 8380416#u64 :=
    eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hq1, bind_ok]
  have hacc_val : acc = 8380416#u64 := by
    have hzeta256 : (MLDSA.zeta : MLDSA.Coeff) ^ 256 = ((8380416 : Nat) : MLDSA.Coeff) := by
      have h1 : (MLDSA.zeta : MLDSA.Coeff) ^ 256 = -1 := by
        have hprim := MLDSA.Concrete.zeta_isPrimitiveRoot
        have h512 := hprim.pow_eq_one
        have hne := hprim.pow_ne_one_of_pos_of_lt (l := 256) (by decide) (by decide)
        have hfac : ((MLDSA.zeta : MLDSA.Coeff) ^ 256 - 1) * ((MLDSA.zeta : MLDSA.Coeff) ^ 256 + 1) = 0 := by
          have : ((MLDSA.zeta : MLDSA.Coeff) ^ 256) ^ 2 = 1 := by rw [← pow_mul]; exact h512
          linear_combination this
        have : Fact (Nat.Prime MLDSA.modulus) := ⟨MLDSA.modulus_prime⟩
        rcases mul_eq_zero.mp hfac with h0 | h0
        · exact False.elim (hne (sub_eq_zero.mp h0))
        · exact eq_neg_of_add_eq_zero_left h0
      rw [h1]
      have hq0 : ((8380417 : Nat) : MLDSA.Coeff) = 0 := ZMod.natCast_self 8380417
      have : ((8380416 : Nat) : MLDSA.Coeff) + 1 = 0 := by
        calc ((8380416 : Nat) : MLDSA.Coeff) + 1 = ((8380417 : Nat) : MLDSA.Coeff) := by norm_cast
          _ = 0 := hq0
      exact (eq_neg_of_add_eq_zero_left this).symm
    rw [hzeta256] at hacc_eq
    have h1 := congrArg ZMod.val hacc_eq
    change acc.val % 8380417 = 8380416 % 8380417 at h1
    rw [Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt (by decide : 8380416 < 8380417)] at h1
    apply UScalar.eq_of_val_eq; exact h1
  obtain ⟨zetas1, zetas_qinv1, hloop1, hz_spec⟩ := zetas_new_loop1_spec pow1 hpow1 256
    (Array.repeat 256#usize 0#i32) (Array.repeat 256#usize 0#i32) 0#usize (by decide)
    (fun k _ hk0 => by have : (0#usize).val = 0 := rfl; omega)
  simp only [hacc_val, ↓reduceIte, show UScalar.cast .U64 4193792#u32 = 4193792#u64 by decide]
  rw [hloop1, bind_ok_prod, zetas_new_loop2_spec, bind_ok]
  have hm : (8347681#u64 : U64) * 4193792#u64 = ok 35008437796352#u64 :=
    eq_ok_of_wp (by step as ⟨x, hx⟩; apply UScalar.eq_of_val_eq; rw [hx]; change 8347681 * 4193792 = 35008437796352; norm_num)
  have hr : (35008437796352#u64 : U64) % 8380417#u64 = ok 16382#u64 :=
    eq_ok_of_wp (by step as ⟨x, hx⟩; apply UScalar.eq_of_val_eq; rw [hx]; change 35008437796352 % 8380417 = 16382; norm_num)
  have hc : module_lattice.montgomery.centered 16382#u64 8380417#u64 = ok 16382#i64 := by
    unfold module_lattice.montgomery.centered
    have hlt : (16382#u64 : U64) < 8380417#u64 := by decide
    simp only [hlt, decide_true, massert, ↓reduceIte, bind_ok]
    have hs1 : (8380417#u64 : U64) - 1#u64 = ok 8380416#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
    have hd1 : (8380416#u64 : U64) / 2#u64 = ok 4190208#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
    rw [hs1, bind_ok, hd1, bind_ok]
    have hng : ¬((16382#u64 : U64) > 4190208#u64) := by decide
    simp only [hng, ↓reduceIte]; congr 1
  rw [hm, bind_ok, hr, bind_ok, hc, bind_ok]
  rw [show IScalar.cast .I32 16382#i64 = 16382#i32 by decide]
  unfold module_lattice.montgomery.ParamsI32.qinv_multiple
  rw [mul_i32_low_spec, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl, hz_spec⟩

/-- `ml_dsa.ntt.avx2.Q = ok 8380417#i32`. -/
theorem avx2_q_spec : ml_dsa.ntt.avx2.Q = ok 8380417#i32 := by
  unfold ml_dsa.ntt.avx2.Q ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
  unfold core.num.U32.cast_signed; rfl

/-- `ml_dsa.ntt.avx2.to_montgomery x` computes centered `(x * 2^32) mod q`. -/
theorem avx2_to_montgomery_spec (x : U64) (hx : x.val < 8380417) :
    ∃ r : I32, ml_dsa.ntt.avx2.to_montgomery x = ok r ∧
      -4190208 ≤ r.val ∧ r.val ≤ 4190208 ∧
      ((r.val : Int) : MLDSA.Coeff) = ((x.val : Nat) : MLDSA.Coeff) * R_ZMOD := by
  unfold ml_dsa.ntt.avx2.to_montgomery
  obtain ⟨i, hi, hi_v⟩ := of_wp (e := x <<< 32#i32) (P := fun i => i.val = x.val * 2 ^ 32) (by
    step as ⟨v, hv, _⟩
    rw [hv, Nat.shiftLeft_eq]
    have hlt : x.val * 2 ^ 32 < U64.size := by
      have hs : U64.size = 2 ^ 64 := by rw [U64.size, U64.numBits]; rfl
      rw [hs]; nlinarith [show (8380417 : Nat) * 2 ^ 32 < 2 ^ 64 by decide]
    exact Nat.mod_eq_of_lt hlt)
  rw [hi, bind_ok, avx2_q_spec, bind_ok]
  have hq64 : IScalar.hcast .U64 8380417#i32 = 8380417#u64 := by decide
  rw [hq64]; simp only [lift, bind_ok]
  obtain ⟨i3, hi3, hi3_v⟩ := of_wp (e := i % 8380417#u64)
    (P := fun i3 => i3.val = (x.val * 2 ^ 32) % 8380417)
    (by step as ⟨v, hv⟩; rw [hv, hi_v])
  rw [hi3, bind_ok]
  have hi3_lt : i3.val < 8380417 := by rw [hi3_v]; exact Nat.mod_lt _ (by decide)
  have hr_val : (UScalar.hcast .I32 i3).val = (i3.val : Int) := by
    change (BitVec.setWidth 32 i3.bv).toInt = (i3.bv.toNat : Int)
    rw [BitVec.toInt_setWidth]
    have hlt : i3.bv.toNat < 8380417 := hi3_lt
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hq1 : (8380417#i32 : I32) - 1#i32 = ok 8380416#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hq2 : (8380416#i32 : I32) / 2#i32 = ok 4190208#i32 :=
    eq_ok_of_wp (by
      step as ⟨v, hv⟩
      apply IScalar.eq_of_val_eq
      rw [hv, Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
      have h4 : (4190208#i32).val = 4190208 := by scalar_tac
      rw [h4]; norm_num)
  rw [hq1, bind_ok, hq2, bind_ok]
  have hi3_zmod : ((i3.val : Nat) : MLDSA.Coeff) = ((x.val : Nat) : MLDSA.Coeff) * R_ZMOD := by
    rw [hi3_v, nat_mod_q_zmod, Nat.cast_mul]; congr 1
  split
  · rename_i hgt
    have hgt' : 4190208 < i3.val := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := of_wp (e := UScalar.hcast .I32 i3 - 8380417#i32)
      (P := fun r => r.val = (i3.val : Int) - 8380417) (by step; omega)
    refine ⟨r, hr, by omega, by omega, ?_⟩
    rw [hrv, Int.cast_sub, zmod_q_zero, sub_zero]; norm_cast
  · rename_i hng
    have hle' : i3.val ≤ 4190208 := by scalar_tac
    refine ⟨UScalar.hcast .I32 i3, rfl, by omega, by omega, ?_⟩
    rw [hr_val]; norm_cast

/-- `ml_dsa.ntt.avx2.power 1753#u64 e` computes `1753^e mod q`. -/
theorem avx2_power_spec (e : U8) :
    ∃ r : U64, ml_dsa.ntt.avx2.power 1753#u64 e = ok r ∧
      r.val < 8380417 ∧ ((r.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ e.val := by
  have hinv : ∀ (rem : Nat) (out : U64) (i : U8),
      i.val + rem = e.val → out.val < 8380417 →
      ((out.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ i.val →
      ∃ r : U64, ml_dsa.ntt.avx2.power_loop 1753#u64 e out i = ok r ∧
        r.val < 8380417 ∧ ((r.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ e.val := by
    intro rem
    induction rem with
    | zero =>
      intro out i hi hlt heq
      have hie : i.val = e.val := by omega
      refine ⟨out, ?_, hlt, by rw [← hie]; exact heq⟩
      unfold ml_dsa.ntt.avx2.power_loop
      apply loop_step_done; dsimp only
      unfold ml_dsa.ntt.avx2.power_loop.body
      have hnl : ¬(i < e) := by scalar_tac
      simp only [hnl, ↓reduceIte]
    | succ rem ih =>
      intro out i hi hlt heq
      have hilt : i < e := by scalar_tac
      obtain ⟨i1, hi1, hi1_v⟩ := of_wp (e := out * 1753#u64) (P := fun v => v.val = out.val * 1753)
        (by step as ⟨v, hv⟩; exact hv)
      obtain ⟨out1, hout1, hout1_v⟩ := of_wp (e := i1 % 8380417#u64)
        (P := fun v => v.val = (out.val * 1753) % 8380417)
        (by step as ⟨v, hv⟩; rw [hv, hi1_v])
      obtain ⟨i4, hi4, hi4_v⟩ := of_wp (e := i + 1#u8) (P := fun v => v.val = i.val + 1)
        (by step; scalar_tac)
      have hout1_lt : out1.val < 8380417 := by rw [hout1_v]; exact Nat.mod_lt _ (by decide)
      have hout1_eq : ((out1.val : Nat) : MLDSA.Coeff) = MLDSA.zeta ^ i4.val := by
        rw [hout1_v, hi4_v, pow_succ, nat_mod_q_zmod, Nat.cast_mul, heq]; rfl
      obtain ⟨r, hr, hrlt, hreq⟩ := ih out1 i4 (by omega) hout1_lt hout1_eq
      refine ⟨r, ?_, hrlt, hreq⟩
      unfold ml_dsa.ntt.avx2.power_loop
      apply loop_step_cont (a' := (out1, i4))
      · dsimp only; unfold ml_dsa.ntt.avx2.power_loop.body
        simp only [hilt, ↓reduceIte, hi1, bind_ok, avx2_q_spec, lift,
          show IScalar.hcast .U64 8380417#i32 = 8380417#u64 by decide, hout1, hi4]
      · exact hr
  exact hinv e.val 1#u64 0#u8 (by simp) (by decide) (by simp)

/-- Complete specification of `ml_dsa.ntt.avx2.ZETAS`. -/
theorem avx2_zetas_spec :
    ∃ z : Array I32 256#usize,
      ml_dsa.ntt.avx2.ZETAS = ok z ∧
      ∀ k : Nat, (hk : k < 256) →
        let zk := z.val[k]'(by rw [z.property]; exact hk);
        -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
        ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD := by
  have hinv : ∀ (rem : Nat) (out : Array I32 256#usize) (i : Usize),
      i.val + rem = 256 →
      (∀ k : Nat, (hk : k < 256) → k < i.val →
        let zk := out.val[k]'(by rw [out.property]; exact hk);
        -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
        ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD) →
      ∃ out' : Array I32 256#usize,
        ml_dsa.ntt.avx2.ZETAS_loop out i = ok out' ∧
        ∀ k : Nat, (hk : k < 256) →
          let zk := out'.val[k]'(by rw [out'.property]; exact hk);
          -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
          ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD := by
    intro rem
    induction rem with
    | zero =>
      intro out i hi hpre
      refine ⟨out, ?_, fun k hk => hpre k hk (by omega)⟩
      unfold ml_dsa.ntt.avx2.ZETAS_loop
      apply loop_step_done; dsimp only
      unfold ml_dsa.ntt.avx2.ZETAS_loop.body
      have hnl : ¬(i < 256#usize) := by scalar_tac
      simp only [hnl, ↓reduceIte]
    | succ rem ih =>
      intro out i hi hpre
      have hilt : i < 256#usize := by scalar_tac
      set i1 : U8 := UScalar.cast .U8 i
      have hi1_v : i1.val = i.val := by
        have hlt : i.bv.toNat < 2 ^ 8 := by change i.val < 256; omega
        change (BitVec.setWidth 8 i.bv).toNat = i.bv.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
      obtain ⟨i2, hi2, hi2_v⟩ := u8_reverse_bits_spec i1
      obtain ⟨i3, hi3, hi3_lt, hi3_eq⟩ := avx2_power_spec i2
      obtain ⟨i4, hi4, hi4_lo, hi4_hi, hi4_eq⟩ := avx2_to_montgomery_spec i3 hi3_lt
      obtain ⟨⟨_, back⟩, hidx, hback⟩ := of_wp (e := Array.index_mut_usize out i)
        (P := fun p => ∀ v, (p.2 v).val = out.val.set i.val v) (by
          step as ⟨x, _, hback⟩; rw [hback]; simp)
      obtain ⟨i5, hi5, hi5_v⟩ := of_wp (e := i + 1#usize) (P := fun v => v.val = i.val + 1)
        (by step; scalar_tac)
      set out1 := back i4
      have hi4_zmod : ((i4.val : Int) : MLDSA.Coeff) = vcvioZeta i.val * R_ZMOD := by
        rw [hi4_eq, hi3_eq, hi2_v, hi1_v]; rfl
      have hpre1 : ∀ k : Nat, (hk : k < 256) → k < i5.val →
          let zk := out1.val[k]'(by rw [out1.property]; exact hk);
          -4190208 ≤ zk.val ∧ zk.val ≤ 4190208 ∧
          ((zk.val : Int) : MLDSA.Coeff) = vcvioZeta k * R_ZMOD := by
        intro k hk hki5
        by_cases hki : k = i.val
        · subst hki
          have hg : out1.val[i.val]'(by rw [out1.property]; exact hk) = i4 := by
            simp [out1, hback _]
          dsimp only; rw [hg]; exact ⟨hi4_lo, hi4_hi, hi4_zmod⟩
        · have hg : out1.val[k]'(by rw [out1.property]; exact hk) =
              out.val[k]'(by rw [out.property]; exact hk) := by
            simp [out1, hback _, List.getElem_set_ne (Ne.symm hki)]
          dsimp only; rw [hg]; exact hpre k hk (by omega)
      obtain ⟨out', hloop, hspec'⟩ := ih out1 i5 (by omega) hpre1
      refine ⟨out', ?_, hspec'⟩
      unfold ml_dsa.ntt.avx2.ZETAS_loop
      apply loop_step_cont (a' := (out1, i5))
      · dsimp only; unfold ml_dsa.ntt.avx2.ZETAS_loop.body
        dsimp only [i1] at hi2
        simp only [hilt, ↓reduceIte, lift, bind_ok, hi2, hi3, hi4, hidx, hi5]; rfl
      · exact hloop
  unfold ml_dsa.ntt.avx2.ZETAS
  exact hinv 256 (Array.repeat 256#usize 0#i32) 0#usize (by decide)
    (fun k _ hk0 => by have : (0#usize).val = 0 := rfl; omega)

/-- `ml_dsa.ntt.avx2.INVERSE_256` equals `nInv * R_ZMOD`. -/
theorem avx2_inverse_256_spec :
    ∃ s : I32, ml_dsa.ntt.avx2.INVERSE_256 = ok s ∧
      -4190208 ≤ s.val ∧ s.val ≤ 4190208 ∧
      ((s.val : Int) : MLDSA.Coeff) = MLDSA.Concrete.nInv * R_ZMOD := by
  unfold ml_dsa.ntt.avx2.INVERSE_256
  obtain ⟨s, hs, hlo, hhi, heq⟩ := avx2_to_montgomery_spec 8347681#u64 (by decide)
  refine ⟨s, hs, hlo, hhi, ?_⟩
  rw [heq, nInv_eq_zmod]; norm_cast

/-- `ml_dsa.ntt.avx2.dot_minus.R2` equals `r2` with `r2 = R_ZMOD * R_ZMOD`. -/
theorem avx2_r2_spec :
    ∃ r : I32, ml_dsa.ntt.avx2.dot_minus.R2 = ok r ∧
      -4190208 ≤ r.val ∧ r.val ≤ 4190208 ∧
      ((r.val : Int) : MLDSA.Coeff) = R_ZMOD * R_ZMOD := by
  unfold ml_dsa.ntt.avx2.dot_minus.R2
  have hsh32 : (1#u64 : U64) <<< 32#i32 = ok 4294967296#u64 :=
    eq_ok_of_wp (by step as ⟨v, hv, _⟩; apply UScalar.eq_of_val_eq; rw [hv, U64.size, U64.numBits]; norm_num)
  have hrmod : (4294967296#u64 : U64) % 8380417#u64 = ok 4193792#u64 :=
    eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hsh32, bind_ok, avx2_q_spec, bind_ok]
  rw [show IScalar.hcast .U64 8380417#i32 = 8380417#u64 by decide]
  simp only [lift, bind_ok, hrmod]
  obtain ⟨r, hr, hlo, hhi, heq⟩ := avx2_to_montgomery_spec 4193792#u64 (by decide)
  refine ⟨r, hr, hlo, hhi, ?_⟩
  rw [heq, r_zmod_eq]; norm_cast

/-- `ml_dsa.ntt.dot_minus_portable.R2` and `R2_QINV`. -/
theorem portable_r2_spec :
    ml_dsa.ntt.dot_minus_portable.R2 = ok 2365951#i32 ∧
    ml_dsa.ntt.dot_minus_portable.R2_QINV = ok 2145647103#i32 := by
  constructor
  · unfold ml_dsa.ntt.dot_minus_portable.R2 module_lattice.montgomery.ParamsI32.r2
    rw [montgomery_const_spec, bind_ok]
  · unfold ml_dsa.ntt.dot_minus_portable.R2_QINV module_lattice.montgomery.ParamsI32.qinv_multiple
    rw [montgomery_const_spec, bind_ok]
    have hr2 : ml_dsa.ntt.dot_minus_portable.R2 = ok 2365951#i32 := by
      unfold ml_dsa.ntt.dot_minus_portable.R2 module_lattice.montgomery.ParamsI32.r2
      rw [montgomery_const_spec, bind_ok]
    rw [hr2, bind_ok, mul_i32_low_spec]
    congr 1

end MlDsaExtracted.ZetasSpec
