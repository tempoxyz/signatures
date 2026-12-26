import ArmSailProofs.Sha512

/-! Sail `execute` = `Raw.AArch64` for SHA-512 (`SHA512H/H2/SU0/SU1`) and SHA-3 (`EOR3`, `RAX1`, `XAR`). -/

/-! Kernel-checked equivalence: Sail-generated Arm crypto execute clauses vs
Aeneas.Std.CoreArch.Raw.AArch64 instruction models. -/

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem shr_127_71 (v : BitVec 128) :
    (0#7 ++ Sail.BitVec.extractLsb v 127 71 : BitVec 64) = getLane v 64 1 >>> 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, getLane, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i < 127 - 71 + 1
  · have h1 : 7 + i < 64 := by omega
    have h2 : 1 * 64 + (7 + i) = 71 + i := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (7 + i < 64) := by omega
    simp [h, h1]

theorem shr_63_7 (v : BitVec 128) :
    (0#7 ++ Sail.BitVec.extractLsb v 63 7 : BitVec 64) = getLane v 64 0 >>> 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, getLane, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i < 63 - 7 + 1
  · have h1 : 7 + i < 64 := by omega
    have h2 : 0 * 64 + (7 + i) = 7 + i := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (7 + i < 64) := by omega
    simp [h, h1]

theorem shr_127_70 (v : BitVec 128) :
    (0#6 ++ Sail.BitVec.extractLsb v 127 70 : BitVec 64) = getLane v 64 1 >>> 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, getLane, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i < 127 - 70 + 1
  · have h1 : 6 + i < 64 := by omega
    have h2 : 1 * 64 + (6 + i) = 70 + i := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (6 + i < 64) := by omega
    simp [h, h1]

theorem shr_63_6 (v : BitVec 128) :
    (0#6 ++ Sail.BitVec.extractLsb v 63 6 : BitVec 64) = getLane v 64 0 >>> 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, getLane, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : i < 63 - 6 + 1
  · have h1 : 6 + i < 64 := by omega
    have h2 : 0 * 64 + (6 + i) = 6 + i := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (6 + i < 64) := by omega
    simp [h, h1]

theorem getLane_xor64 (a b : BitVec 128) (i : Nat) :
    getLane (a ^^^ b) 64 i = getLane a 64 i ^^^ getLane b 64 i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [getLane, hj]

theorem ROR64_all (x : BitVec 64) (s : Nat) (hs : s < 64) : ROR x s = rotr64 x s := by
  by_cases h : s = 0
  · subst h; unfold ROR; simp only [rotr64]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_rotateRight, hi]
  · exact ROR64 x s (by omega) hs

theorem xor_append64 (v : BitVec 128) (a b : BitVec 64) :
    (v ^^^ (a ++ b) : BitVec 128) = ofU64x2 (getLane v 64 0 ^^^ b) (getLane v 64 1 ^^^ a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ofU64x2, getLane, BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · have h1 : i - 64 < 64 := by omega
    have h2 : 64 + (i - 64) = i := by omega
    simp [h, h1, h2]

/-! ## Pure cores (Sail let-chains transcribed with getLane) -/

theorem sha512h_pure (x y w : BitVec 128) :
    (let MSigma1 : BitVec 64 := (ROR (getLane y 64 1) 14 ^^^ ROR (getLane y 64 1) 18) ^^^ ROR (getLane y 64 1) 41
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange (0 : BitVec 128) 127 64
        ((getLane y 64 1 &&& getLane x 64 0) ^^^ (~~~(getLane y 64 1) &&& getLane x 64 1))
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 127 64 ((getLane Vtmp 64 1 + MSigma1) + getLane w 64 1)
     let tmp : BitVec 64 := getLane Vtmp 64 1 + getLane y 64 0
     let MSigma1 : BitVec 64 := (ROR tmp 14 ^^^ ROR tmp 18) ^^^ ROR tmp 41
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 63 0 ((tmp &&& getLane y 64 1) ^^^ (~~~tmp &&& getLane x 64 0))
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 63 0 ((getLane Vtmp 64 0 + MSigma1) + getLane w 64 0)
     Vtmp) = vsha512hq_u64 w x y := by
  apply (split128 _).trans
  simp only [getLane_upd_hi_0, getLane_upd_hi_1, getLane_upd_lo_0, getLane_upd_lo_1,
    ROR64 _ 14 (by decide) (by decide), ROR64 _ 18 (by decide) (by decide), ROR64 _ 41 (by decide) (by decide),
    choose_sail, vsha512hq_u64, sha512BigSigma1]

theorem sha512h2_pure (x y w : BitVec 128) :
    (let NSigma0 : BitVec 64 := (ROR (getLane y 64 0) 28 ^^^ ROR (getLane y 64 0) 34) ^^^ ROR (getLane y 64 0) 39
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange (0 : BitVec 128) 127 64
        (((getLane x 64 0 &&& getLane y 64 1) ^^^ (getLane x 64 0 &&& getLane y 64 0)) ^^^ (getLane y 64 1 &&& getLane y 64 0))
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 127 64 ((getLane Vtmp 64 1 + NSigma0) + getLane w 64 1)
     let NSigma0 : BitVec 64 := (ROR (getLane Vtmp 64 1) 28 ^^^ ROR (getLane Vtmp 64 1) 34) ^^^ ROR (getLane Vtmp 64 1) 39
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 63 0
        (((getLane Vtmp 64 1 &&& getLane y 64 0) ^^^ (getLane Vtmp 64 1 &&& getLane y 64 1)) ^^^ (getLane y 64 1 &&& getLane y 64 0))
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 63 0 ((getLane Vtmp 64 0 + NSigma0) + getLane w 64 0)
     Vtmp) = vsha512h2q_u64 w x y := by
  apply (split128 _).trans
  simp only [getLane_upd_hi_0, getLane_upd_hi_1, getLane_upd_lo_0, getLane_upd_lo_1,
    ROR64 _ 28 (by decide) (by decide), ROR64 _ 34 (by decide) (by decide), ROR64 _ 39 (by decide) (by decide),
    maj_sail, maj_sail', vsha512h2q_u64, sha512BigSigma0]
  have hv1 : shaMajority64 (getLane y 64 0) (getLane y 64 1) (getLane x 64 0) +
        (rotr64 (getLane y 64 0) 28 ^^^ rotr64 (getLane y 64 0) 34 ^^^ rotr64 (getLane y 64 0) 39) +
        getLane w 64 1 =
      getLane w 64 1 + (rotr64 (getLane y 64 0) 28 ^^^ rotr64 (getLane y 64 0) 34 ^^^ rotr64 (getLane y 64 0) 39) +
        shaMajority64 (getLane y 64 0) (getLane y 64 1) (getLane x 64 0) := by ac_rfl
  rw [hv1]
  congr 1
  ac_rfl

theorem sha512su0_pure (x w : BitVec 128) :
    (let sig0 : BitVec 64 := (ROR (getLane w 64 1) 1 ^^^ ROR (getLane w 64 1) 8) ^^^
        (0#7 ++ Sail.BitVec.extractLsb w 127 71 : BitVec 64)
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange (0 : BitVec 128) 63 0 (getLane w 64 0 + sig0)
     let sig0 : BitVec 64 := (ROR (getLane x 64 0) 1 ^^^ ROR (getLane x 64 0) 8) ^^^
        (0#7 ++ Sail.BitVec.extractLsb x 63 7 : BitVec 64)
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 127 64 (getLane w 64 1 + sig0)
     Vtmp) = vsha512su0q_u64 w x := by
  apply (split128 _).trans
  simp only [getLane_upd_hi_0, getLane_upd_hi_1, getLane_upd_lo_0, getLane_upd_lo_1,
    ROR64 _ 1 (by decide) (by decide), ROR64 _ 8 (by decide) (by decide), shr_127_71, shr_63_7,
    vsha512su0q_u64, sha512SmallSigma0]

theorem sha512su1_pure (x y w : BitVec 128) :
    (let sig1 : BitVec 64 := (ROR (getLane x 64 1) 19 ^^^ ROR (getLane x 64 1) 61) ^^^
        (0#6 ++ Sail.BitVec.extractLsb x 127 70 : BitVec 64)
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange (0 : BitVec 128) 127 64 ((getLane w 64 1 + sig1) + getLane y 64 1)
     let sig1 : BitVec 64 := (ROR (getLane x 64 0) 19 ^^^ ROR (getLane x 64 0) 61) ^^^
        (0#6 ++ Sail.BitVec.extractLsb x 63 6 : BitVec 64)
     let Vtmp : BitVec 128 := Sail.BitVec.updateSubrange Vtmp 63 0 ((getLane w 64 0 + sig1) + getLane y 64 0)
     Vtmp) = vsha512su1q_u64 w x y := by
  apply (split128 _).trans
  simp only [getLane_upd_hi_0, getLane_upd_hi_1, getLane_upd_lo_0, getLane_upd_lo_1,
    ROR64 _ 19 (by decide) (by decide), ROR64 _ 61 (by decide) (by decide), shr_127_70, shr_63_6,
    vsha512su1q_u64, sha512SmallSigma1]
  congr 1 <;> ac_rfl

/-! ## Instruction theorems -/

/-- `SHA512H Qd, Qn, Vm.2D` = `vsha512hq_u64` -/
theorem sha512h_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha512_sha512h d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let x ← V_read n 128
          let y ← V_read m 128
          let w ← V_read d 128
          V_set d 128 (vsha512hq_u64 w x y)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha512_sha512h
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun y => ?_
  refine bind_congr fun w => ?_
  exact congrArg (V_set d 128) (sha512h_pure x y w)

/-- `SHA512H2 Qd, Qn, Vm.2D` = `vsha512h2q_u64` -/
theorem sha512h2_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha512_sha512h2 d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let x ← V_read n 128
          let y ← V_read m 128
          let w ← V_read d 128
          V_set d 128 (vsha512h2q_u64 w x y)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha512_sha512h2
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun y => ?_
  refine bind_congr fun w => ?_
  exact congrArg (V_set d 128) (sha512h2_pure x y w)

/-- `SHA512SU0 Vd.2D, Vn.2D` = `vsha512su0q_u64` -/
theorem sha512su0_eq (d n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha512_sha512su0 d n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let x ← V_read n 128
          let w ← V_read d 128
          V_set d 128 (vsha512su0q_u64 w x)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha512_sha512su0
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun w => ?_
  exact congrArg (V_set d 128) (sha512su0_pure x w)

/-- `SHA512SU1 Vd.2D, Vn.2D, Vm.2D` = `vsha512su1q_u64` -/
theorem sha512su1_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha512_sha512su1 d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let x ← V_read n 128
          let y ← V_read m 128
          let w ← V_read d 128
          V_set d 128 (vsha512su1q_u64 w x y)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha512_sha512su1
  simp only [undefined_bitvector_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun y => ?_
  refine bind_congr fun w => ?_
  exact congrArg (V_set d 128) (sha512su1_pure x y w)

/-- `EOR3 Vd.16B, Vn.16B, Vm.16B, Va.16B` = `veor3q_u64` -/
theorem eor3_eq (a d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3_eor3 a d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vm ← V_read m 128
          let Vn ← V_read n 128
          let Va ← V_read a 128
          V_set d 128 (veor3q_u64 Vn Vm Va)) := rfl

/-- `RAX1 Vd.2D, Vn.2D, Vm.2D` = `vrax1q_u64` -/
theorem rax1_eq (d m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3_rax1 d m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vm ← V_read m 128
          let Vn ← V_read n 128
          V_set d 128 (vrax1q_u64 Vn Vm)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha3_rax1
  refine bind_congr fun _ => ?_
  refine bind_congr fun Vm => ?_
  refine bind_congr fun Vn => ?_
  have h1 : ROL (Sail.BitVec.extractLsb Vm 127 64) 1 = pure (rotl64 (getLane Vm 64 1) 1) := ROL_one _
  have h2 : ROL (Sail.BitVec.extractLsb Vm 63 0) 1 = pure (rotl64 (getLane Vm 64 0) 1) := ROL_one _
  rw [h1, h2]
  simp only [pure_bind]
  exact congrArg (V_set d 128) (xor_append64 Vn _ _)

theorem xar_pure (Vn Vm : BitVec 128) (s : Nat) (hs : s < 64) :
    (ROR (getLane (Vn ^^^ Vm) 64 1) s ++ ROR (getLane (Vn ^^^ Vm) 64 0) s : BitVec 128) =
      vxarq_u64 s Vn Vm := by
  rw [ROR64_all _ s hs, ROR64_all _ s hs, getLane_xor64, getLane_xor64]
  rfl

/-- `XAR Vd.2D, Vn.2D, Vm.2D, #imm6` = `vxarq_u64` -/
theorem xar_eq (d : Nat) (imm6 : BitVec 6) (m n : Nat) :
    execute_aarch64_instrs_vector_crypto_sha3_xar d imm6 m n =
      (do AArch64_CheckFPAdvSIMDEnabled ()
          let Vm ← V_read m 128
          let Vn ← V_read n 128
          V_set d 128 (vxarq_u64 imm6.toNat Vn Vm)) := by
  unfold execute_aarch64_instrs_vector_crypto_sha3_xar
  refine bind_congr fun _ => ?_
  refine bind_congr fun Vm => ?_
  refine bind_congr fun Vn => ?_
  exact congrArg (V_set d 128) (xar_pure Vn Vm imm6.toNat imm6.isLt)

end ArmSailProofs
