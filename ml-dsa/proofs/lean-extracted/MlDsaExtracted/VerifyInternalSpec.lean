import MlDsaExtracted.DecodeSpec
import MlDsaExtracted.HintDecodeSpec
import MlDsaExtracted.SigDecodeSpec
import MlDsaExtracted.UseHintSpec
import MlDsaExtracted.W1EncodeSpec
import MlDsaExtracted.ShakeSpec
import MlDsaExtracted.SamplingSpec
import MlDsaExtracted.NttAvx2InvSpec
import MlDsaExtracted.VcvioVerifyBridge
import LatticeCrypto.MLDSA.Concrete.VerifyBytes
import LatticeCrypto.MLDSA.Concrete.Pure

set_option maxHeartbeats 800000
set_option linter.internalConstructors false

namespace MlDsaExtracted.VerifyInternalSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.DecodeSpec
open MlDsaExtracted.HintDecodeSpec
open MlDsaExtracted.SigDecodeSpec
open MlDsaExtracted.UseHintSpec
open MlDsaExtracted.W1EncodeSpec
open MlDsaExtracted.ShakeSpec
open MlDsaExtracted.VcvioSamplingBridge
open MlDsaExtracted.SamplingSpec
open MlDsaExtracted.MontSpec
open MlDsaExtracted.NttPortableSpec
open MlDsaExtracted.NttAvx2Spec
open MlDsaExtracted.NttAvx2InvSpec
open MlDsaExtracted.VcvioVerifyBridge

/-- Convert an Aeneas `Slice U8` to a VCVio `List Byte`. -/
def sliceToListByte (s : Slice Std.U8) : List MLDSA.Byte :=
  s.val.map (fun b => b.val.toUInt8)

private theorem u8ToVcvio_eq_u8ToByte (x : Std.U8) : u8ToVcvio x = u8ToByte x := by
  unfold u8ToVcvio u8ToByte
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.hBounds]

private theorem u8ToVcvio_eq_toUInt8 (x : Std.U8) : u8ToVcvio x = x.val.toUInt8 := by
  unfold u8ToVcvio
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.hBounds]

private theorem array_ext_val {α : Type _} {N : Usize} {a b : Array α N} (h : a.val = b.val) : a = b := by
  have aux : ∀ {n : Nat} {x y : Data.ListN.ListN α n}, x.toList = y.toList → x = y := by
    intro n x; induction x with
    | nil => intro y hy; cases y; rfl
    | cons a xs ih =>
      intro y hy; cases y with
      | cons b ys =>
        simp only [Data.ListN.ListN.toList, List.cons.injEq] at hy
        rw [hy.1, ih hy.2]
  cases a; cases b; congr 1; exact aux h

private theorem array_from_drop_getElem {N M : Usize} (a : Array Std.U8 N) (k : Nat)
    (h : (a.val.drop k).length = M.val) (i : Nat) (hi : i < M.val) (h2 : k + i < a.val.length) :
    (Array.from (a.val.drop k) h).val[i]'(by rw [(Array.from (a.val.drop k) h).property]; exact hi) =
      a.val[k + i]'h2 := by
  simp only [Array.from_val, List.getElem_drop]

private theorem ha_clone_u8_arr {N : Usize} (a : Array Std.U8 N) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  have hcl : ∀ (xs : List Std.U8),
      Aeneas.Std.Mono.cloneListLen (fun x : Std.U8 => ok x) xs = ok ⟨xs, rfl⟩ := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold Aeneas.Std.Mono.cloneListLen
      rw [bind_ok, ih, bind_ok]
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  change (do let r ← Aeneas.Std.Mono.cloneListLen (fun x : Std.U8 => ok x) a.val; ok (Array.from r.val (r.property.trans a.property))) = ok a
  rw [hcl, bind_ok]; congr 1; exact array_ext_val (Array.from_val _ _)

private theorem ha_eq_u8_arr {N : Usize} (a b : Array Std.U8 N) :
    Aeneas.Std.Mono.ha_eq a b = ok (decide (a = b)) := by
  have heq : ∀ (xs ys : List Std.U8),
      Aeneas.Std.Mono.eqList (fun x y : Std.U8 => ok (x == y)) xs ys = ok (decide (xs = ys)) := by
    intro xs; induction xs with
    | nil => intro ys; cases ys <;> rfl
    | cons x xs ih =>
      intro ys; cases ys with
      | nil => rfl
      | cons y ys =>
        unfold Aeneas.Std.Mono.eqList
        rw [bind_ok]
        by_cases hxy : x = y
        · subst hxy; simp [ih]
        · have hbf : (x == y) = false := beq_false_of_ne hxy
          simp [hbf, hxy]
  unfold Aeneas.Std.Mono.ha_eq Aeneas.Std.Mono.MonoPartialEq.eq
  change Aeneas.Std.Mono.eqList (fun x y : Std.U8 => ok (x == y)) a.val b.val = ok (decide (a = b))
  rw [heq]; congr 1
  exact decide_eq_decide.mpr ⟨array_ext_val, fun h => by rw [h]⟩

private theorem w1EncodeBytes_mldsa65_sz (v : MLDSA.RqVec MLDSA.mldsa65.k) :
    (MLDSA.Concrete.w1EncodeBytes MLDSA.mldsa65 v).size = 768 :=
  VcvioEncodingBridge.w1EncodeBytes_mldsa65_size v

private theorem arrayToByteArray_getElem {N : Usize} (a : Array Std.U8 N) (idx : Nat)
    (h : idx < (arrayToByteArray a).data.size) :
    (arrayToByteArray a).data[idx]'h = u8ToByte (a.val[idx]'(by simpa [arrayToByteArray] using h)) := by
  simp [arrayToByteArray]

private theorem bind_ok_prod {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [bind_ok]

private theorem bind_step {α β : Type _} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (h1 : m = ok a) (h2 : f a = r) : (m >>= f) = r := by
  rw [h1, bind_tc_ok, h2]

private theorem decide_eq_of_eq {α : Type _} [DecidableEq α] {a b c d : α}
    (h1 : a = c) (h2 : b = d) : decide (a = b) = decide (c = d) := by
  subst h1; subst h2; rfl

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop]; simp [h]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h1 : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop]; simp [h1, h2]

private theorem range_next_usize_lt (k hi : Usize) (hlt : k.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := k, «end» := hi } =
      ok (some k, { start := ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩, «end» := hi }) := by
  have hadd : k + 1#usize = ok ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩ := by
    obtain ⟨k', hk', hk'_val⟩ := of_wp (e := k + 1#usize) (P := fun x => x.val = k.val + 1) (by step; omega)
    have hlt_nb : k.val + 1 < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt hlt hi.hBounds
    rw [hk']; congr 1; apply UScalar.eq_of_val_eq
    change k'.val = (BitVec.ofNat System.Platform.numBits (k.val + 1)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, hk'_val]
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt_u : k < hi := by scalar_tac
  simp only [hlt_u, ↓reduceIte, hadd, bind_ok]

private theorem range_next_usize_ge (k hi : Usize) (hge : hi.val ≤ k.val) :
    Aeneas.Std.Mono.range_next_usize { start := k, «end» := hi } =
      ok (none, { start := k, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hnl : ¬(k < hi) := by scalar_tac
  simp [hnl]

-- ============================================================================
-- Section 1: Vector NTT specs (Vector_1 length 5, Vector_2 length 6)
-- ============================================================================

theorem ml_dsa_ntt_vector_1_spec
    (v : module_lattice.algebra.Vector_1)
    (hcan : ∀ r : Fin 5, elemArrayCanonical (v.val[r.val]'(by rw [v.property]; exact r.isLt)))
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ out : module_lattice.algebra.NttVector_1,
      module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt v = ok out ∧
      (∀ r : Fin 5, elemArrayCanonical (out.val[r.val]'(by rw [out.property]; exact r.isLt))) ∧
      (∀ (r : Fin 5) (j : Fin 256),
        elemArrayToCoeffs (out.val[r.val]'(by rw [out.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) := by
  have hloop : ∀ (rem : Nat) (k0 : Usize) (acc : module_lattice.algebra.NttVector_1),
      k0.val + rem = 5 →
      (∀ r : Fin 5, r.val < k0.val →
        elemArrayCanonical (acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) ∧
        ∀ j : Fin 256, elemArrayToCoeffs (acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) →
      ∃ out : module_lattice.algebra.NttVector_1,
        module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt_loop { start := k0, «end» := 5#usize } v acc = ok out ∧
        (∀ r : Fin 5,
          elemArrayCanonical (out.val[r.val]'(by rw [out.property]; exact r.isLt)) ∧
          ∀ j : Fin 256, elemArrayToCoeffs (out.val[r.val]'(by rw [out.property]; exact r.isLt)) j =
            (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) := by
    intro rem
    induction rem with
    | zero =>
      intro k0 acc hk0 hdone
      refine ⟨acc, ?_, fun r => hdone r (by omega)⟩
      unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt_loop
      apply loop_step_done; dsimp only; unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt_loop.body
      rw [range_next_usize_ge k0 5#usize (by show 5 ≤ k0.val; omega), bind_ok_prod]
    | succ rem ih =>
      intro k0 acc hk0 hdone
      have hk_lt : k0.val < 5 := by omega
      set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k0.val + 1)⟩
      have hk1_val : k1.val = k0.val + 1 := by
        have hlt_nb : k0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (k0.val + 1)).toNat = k0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      have hnext := range_next_usize_lt k0 5#usize (by show k0.val < 5; omega)
      set p := v.val[k0.val]'(by rw [v.property]; exact hk_lt)
      have hp_idx : Aeneas.Std.Mono.ha_index_usize v k0 = ok p := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize v k0)
          (P := fun u => u = p) (by step; assumption)
        rw [hu, heq]
      obtain ⟨np, hnp, hnp_can, hnp_eq⟩ := ml_dsa_ntt_polynomial_spec p (hcan ⟨k0.val, hk_lt⟩) havx
      obtain ⟨⟨_, acc_back⟩, hacc_idx, hacc_back⟩ := of_wp (e := Aeneas.Std.Mono.ha_index_mut_usize acc k0)
        (P := fun q => ∀ x, (q.2 x).val = acc.val.set k0.val x)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨_, _, hb⟩; rw [hb]; simp)
      set acc1 := acc_back np
      have hdone1 : ∀ r : Fin 5, r.val < k1.val →
          elemArrayCanonical (acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt)) ∧
          ∀ j : Fin 256, elemArrayToCoeffs (acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt)) j =
            (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j := by
        intro r hr
        by_cases heq : r.val = k0.val
        · have hget : acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt) = np := by
            simp only [acc1, hacc_back, heq, List.getElem_set_self]
          rw [hget]; exact ⟨hnp_can, fun j => by simpa only [p, heq] using hnp_eq j⟩
        · have hget : acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt) = acc.val[r.val]'(by rw [acc.property]; exact r.isLt) := by
            simp only [acc1, hacc_back, List.getElem_set_ne (Ne.symm heq)]
          rw [hget]; exact hdone r (by omega)
      obtain ⟨out, hout, hout_spec⟩ := ih k1 acc1 (by omega) hdone1
      refine ⟨out, ?_, hout_spec⟩
      unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt_loop
      apply loop_step_cont (a' := ({ start := k1, «end» := 5#usize }, v, acc1))
      · dsimp only; unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt_loop.body
        rw [hnext, bind_ok_prod]; dsimp only
        rw [hp_idx, bind_ok, hnp, bind_ok, hacc_idx, bind_ok_prod]
      · exact hout
  unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaNttNtt.ntt
    module_lattice.algebra.NttVector_1.Insts.CoreDefaultDefault.default
    Aeneas.Std.Mono.range_into_iter
  have h5 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 5#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hdef : ∃ d : module_lattice.algebra.NttVector_1, Aeneas.Std.Mono.ha_default = ok d :=
    ⟨Array.repeat 5#usize (Array.repeat 256#usize 0#u32), by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨d, hd⟩ := hdef
  rw [hd, bind_ok, bind_ok, bind_ok, h5]
  obtain ⟨out, hout, hout_spec⟩ := hloop 5 0#usize d (by decide) (fun _ h => by have : (0#usize).val = 0 := rfl; omega)
  exact ⟨out, hout, fun r => (hout_spec r).1, fun r => (hout_spec r).2⟩

theorem ml_dsa_ntt_vector_2_spec
    (v : module_lattice.algebra.Vector_2)
    (hcan : ∀ r : Fin 6, elemArrayCanonical (v.val[r.val]'(by rw [v.property]; exact r.isLt)))
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ out : module_lattice.algebra.NttVector_2,
      module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt v = ok out ∧
      (∀ r : Fin 6, elemArrayCanonical (out.val[r.val]'(by rw [out.property]; exact r.isLt))) ∧
      (∀ (r : Fin 6) (j : Fin 256),
        elemArrayToCoeffs (out.val[r.val]'(by rw [out.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) := by
  have hloop : ∀ (rem : Nat) (k0 : Usize) (acc : module_lattice.algebra.NttVector_2),
      k0.val + rem = 6 →
      (∀ r : Fin 6, r.val < k0.val →
        elemArrayCanonical (acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) ∧
        ∀ j : Fin 256, elemArrayToCoeffs (acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) →
      ∃ out : module_lattice.algebra.NttVector_2,
        module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt_loop { start := k0, «end» := 6#usize } v acc = ok out ∧
        (∀ r : Fin 6,
          elemArrayCanonical (out.val[r.val]'(by rw [out.property]; exact r.isLt)) ∧
          ∀ j : Fin 256, elemArrayToCoeffs (out.val[r.val]'(by rw [out.property]; exact r.isLt)) j =
            (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j) := by
    intro rem
    induction rem with
    | zero =>
      intro k0 acc hk0 hdone
      refine ⟨acc, ?_, fun r => hdone r (by omega)⟩
      unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt_loop
      apply loop_step_done; dsimp only; unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt_loop.body
      rw [range_next_usize_ge k0 6#usize (by show 6 ≤ k0.val; omega), bind_ok_prod]
    | succ rem ih =>
      intro k0 acc hk0 hdone
      have hk_lt : k0.val < 6 := by omega
      set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k0.val + 1)⟩
      have hk1_val : k1.val = k0.val + 1 := by
        have hlt_nb : k0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (k0.val + 1)).toNat = k0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      have hnext := range_next_usize_lt k0 6#usize (by show k0.val < 6; omega)
      set p := v.val[k0.val]'(by rw [v.property]; exact hk_lt)
      have hp_idx : Aeneas.Std.Mono.ha_index_usize v k0 = ok p := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize v k0)
          (P := fun u => u = p) (by step; assumption)
        rw [hu, heq]
      obtain ⟨np, hnp, hnp_can, hnp_eq⟩ := ml_dsa_ntt_polynomial_spec p (hcan ⟨k0.val, hk_lt⟩) havx
      obtain ⟨⟨_, acc_back⟩, hacc_idx, hacc_back⟩ := of_wp (e := Aeneas.Std.Mono.ha_index_mut_usize acc k0)
        (P := fun q => ∀ x, (q.2 x).val = acc.val.set k0.val x)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨_, _, hb⟩; rw [hb]; simp)
      set acc1 := acc_back np
      have hdone1 : ∀ r : Fin 6, r.val < k1.val →
          elemArrayCanonical (acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt)) ∧
          ∀ j : Fin 256, elemArrayToCoeffs (acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt)) j =
            (MLDSA.Concrete.ntt (Vector.ofFn (elemArrayToCoeffs (v.val[r.val]'(by rw [v.property]; exact r.isLt))))).coeffs.get j := by
        intro r hr
        by_cases heq : r.val = k0.val
        · have hget : acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt) = np := by
            simp only [acc1, hacc_back, heq, List.getElem_set_self]
          rw [hget]; exact ⟨hnp_can, fun j => by simpa only [p, heq] using hnp_eq j⟩
        · have hget : acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt) = acc.val[r.val]'(by rw [acc.property]; exact r.isLt) := by
            simp only [acc1, hacc_back, List.getElem_set_ne (Ne.symm heq)]
          rw [hget]; exact hdone r (by omega)
      obtain ⟨out, hout, hout_spec⟩ := ih k1 acc1 (by omega) hdone1
      refine ⟨out, ?_, hout_spec⟩
      unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt_loop
      apply loop_step_cont (a' := ({ start := k1, «end» := 6#usize }, v, acc1))
      · dsimp only; unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt_loop.body
        rw [hnext, bind_ok_prod]; dsimp only
        rw [hp_idx, bind_ok, hnp, bind_ok, hacc_idx, bind_ok_prod]
      · exact hout
  unfold module_lattice.algebra.Vector_2.Insts.Ml_dsaNttNtt.ntt
    module_lattice.algebra.NttVector_2.Insts.CoreDefaultDefault.default
    Aeneas.Std.Mono.range_into_iter
  have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hdef : ∃ d : module_lattice.algebra.NttVector_2, Aeneas.Std.Mono.ha_default = ok d :=
    ⟨Array.repeat 6#usize (Array.repeat 256#usize 0#u32), by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨d, hd⟩ := hdef
  rw [hd, bind_ok, bind_ok, bind_ok, h6]
  obtain ⟨out, hout, hout_spec⟩ := hloop 6 0#usize d (by decide) (fun _ h => by have : (0#usize).val = 0 := rfl; omega)
  exact ⟨out, hout, fun r => (hout_spec r).1, fun r => (hout_spec r).2⟩

-- ============================================================================
-- Section 2: PrecomputedValues.new and VerifyingKey.decode full spec
-- ============================================================================

private theorem precomputed_values_new_spec
    (t1 : module_lattice.algebra.Vector_2)
    (tr : Array Std.U8 64#usize)
    (A_hat : ml_dsa.algebra.NttMatrix_1)
    (ht1_lt : ∀ (r : Fin 6) (j : Fin 256),
      ((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[j.val]'(by rw [(t1.val[r.val]'_).property]; exact j.isLt)).val < 1024)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ pv : ml_dsa.verifying.PrecomputedValues_1,
      ml_dsa.verifying.PrecomputedValues_1MlDsa65.new t1 tr A_hat = ok pv ∧
      pv.A_hat = A_hat ∧ pv.tr = tr ∧
      (∀ r : Fin 6, elemArrayCanonical (pv.t1_2d_hat.val[r.val]'(by rw [pv.t1_2d_hat.property]; exact r.isLt))) ∧
      (∀ (r : Fin 6) (j : Fin 256),
        elemArrayToCoeffs (pv.t1_2d_hat.val[r.val]'(by rw [pv.t1_2d_hat.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (MLDSA.Concrete.power2RoundShift ((toVcvioT1 t1).get r))).coeffs.get j) := by
  have hinner : ∀ (i : Usize) (hi : i.val < 6) (rem : Nat) (j0 : Usize)
      (acc : module_lattice.algebra.Vector_2),
      j0.val + rem = 256 →
      (∀ (r : Fin 6), r.val ≠ i.val →
        acc.val[r.val]'(by rw [acc.property]; exact r.isLt) = acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) →
      (∀ (j : Fin 256), j.val < j0.val →
        ((acc.val[i.val]'(by rw [acc.property]; exact hi)).val[j.val]'(by rw [(acc.val[i.val]'_).property]; exact j.isLt)).val =
          ((t1.val[i.val]'(by rw [t1.property]; exact hi)).val[j.val]'(by rw [(t1.val[i.val]'_).property]; exact j.isLt)).val * 2 ^ 13) →
      ∃ acc' : module_lattice.algebra.Vector_2,
        ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0_loop0 { start := j0, «end» := 256#usize } t1 acc i = ok (t1, acc') ∧
        (∀ (r : Fin 6), r.val ≠ i.val →
          acc'.val[r.val]'(by rw [acc'.property]; exact r.isLt) = acc.val[r.val]'(by rw [acc.property]; exact r.isLt)) ∧
        (∀ (j : Fin 256),
          ((acc'.val[i.val]'(by rw [acc'.property]; exact hi)).val[j.val]'(by rw [(acc'.val[i.val]'_).property]; exact j.isLt)).val =
            ((t1.val[i.val]'(by rw [t1.property]; exact hi)).val[j.val]'(by rw [(t1.val[i.val]'_).property]; exact j.isLt)).val * 2 ^ 13) := by
    intro i hi rem
    induction rem with
    | zero =>
      intro j0 acc hj0 _ hdone
      refine ⟨acc, ?_, fun _ _ => rfl, fun j => hdone j (by omega)⟩
      unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0_loop0.body
      rw [range_next_usize_ge j0 256#usize (by show 256 ≤ j0.val; omega), bind_ok_prod]
    | succ rem ih =>
      intro j0 acc hj0 _ hdone
      have hj_lt : j0.val < 256 := by omega
      set j1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (j0.val + 1)⟩
      have hj1_val : j1.val = j0.val + 1 := by
        have hlt_nb : j0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (j0.val + 1)).toNat = j0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      have hnext := range_next_usize_lt j0 256#usize (by show j0.val < 256; omega)
      set p := t1.val[i.val]'(by rw [t1.property]; exact hi)
      have hp_idx : Aeneas.Std.Mono.ha_index_usize t1 i = ok p := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize t1 i) (P := fun u => u = p) (by step; assumption)
        rw [hu, heq]
      set e := p.val[j0.val]'(by rw [p.property]; exact hj_lt)
      have he_idx : Aeneas.Std.Mono.ha_index_usize p j0 = ok e := by
        unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize p j0) (P := fun u => u = e) (by step; assumption)
        rw [hu, heq]
      have he_lt : e.val < 1024 := ht1_lt ⟨i.val, hi⟩ ⟨j0.val, hj_lt⟩
      have h13 : typenum.uint.UInt_85.Insts.TypenumMarker_traitsUnsigned.U32 = 13#u32 := by
        unfold typenum.uint.UInt_85.Insts.TypenumMarker_traitsUnsigned.U32; rfl
      obtain ⟨e1, he1, he1_val⟩ := of_wp (e := e <<< 13#u32)
        (P := fun u => u.val = e.val * 2 ^ 13) (by
          step as ⟨u, hu⟩
          rw [hu]; simp only [Nat.shiftLeft_eq]
          exact Nat.mod_eq_of_lt (by scalar_tac))
      obtain ⟨⟨p1, acc_back⟩, hacc_idx, hp1_eq, hacc_back⟩ := of_wp (e := Aeneas.Std.Mono.ha_index_mut_usize acc i)
        (P := fun q => q.1 = acc.val[i.val]'(by rw [acc.property]; exact hi) ∧ ∀ x, (q.2 x).val = acc.val.set i.val x)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨_, h1, h2⟩; exact ⟨h1, fun x => by rw [h2]; simp⟩)
      obtain ⟨⟨_, p1_back⟩, hp1_idx, hp1_back⟩ := of_wp (e := Aeneas.Std.Mono.ha_index_mut_usize p1 j0)
        (P := fun q => ∀ x, (q.2 x).val = p1.val.set j0.val x)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨_, _, hb⟩; rw [hb]; simp)
      set acc1 := acc_back (p1_back e1)
      have hdone1 : ∀ (j : Fin 256), j.val < j1.val →
          ((acc1.val[i.val]'(by rw [acc1.property]; exact hi)).val[j.val]'(by rw [(acc1.val[i.val]'_).property]; exact j.isLt)).val =
            ((t1.val[i.val]'(by rw [t1.property]; exact hi)).val[j.val]'(by rw [(t1.val[i.val]'_).property]; exact j.isLt)).val * 2 ^ 13 := by
        intro j hj
        have hrow : acc1.val[i.val]'(by rw [acc1.property]; exact hi) = p1_back e1 := by
          have h1 : acc1.val = acc.val.set i.val (p1_back e1) := hacc_back (p1_back e1)
          simp only [h1, List.getElem_set_self]
        by_cases heq : j.val = j0.val
        · have hget : (acc1.val[i.val]'(by rw [acc1.property]; exact hi)).val[j.val]'(by rw [(acc1.val[i.val]'_).property]; exact j.isLt) = e1 := by
            simp only [hrow, hp1_back, heq, List.getElem_set_self]
          rw [hget, he1_val]; simp only [e, p, heq]
        · have hget : (acc1.val[i.val]'(by rw [acc1.property]; exact hi)).val[j.val]'(by rw [(acc1.val[i.val]'_).property]; exact j.isLt) =
              (acc.val[i.val]'(by rw [acc.property]; exact hi)).val[j.val]'(by rw [(acc.val[i.val]'_).property]; exact j.isLt) := by
            simp only [hrow, hp1_back, List.getElem_set_ne (Ne.symm heq)]
            dsimp only at hp1_eq
            exact congrArg (fun q : module_lattice.algebra.Polynomial => q.val[j.val]'(by rw [q.property]; exact j.isLt)) hp1_eq
          rw [hget]; exact hdone j (by omega)
      obtain ⟨acc', hrec, hne, hall⟩ := ih j1 acc1 (by omega) (fun _ _ => rfl) hdone1
      refine ⟨acc', ?_, fun r hr => ?_, hall⟩
      · unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0_loop0
        apply loop_step_cont (a' := ({ start := j1, «end» := 256#usize }, t1, acc1))
        · dsimp only; unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0_loop0.body
          rw [hnext, bind_ok_prod]; dsimp only
          rw [hp_idx, bind_ok, he_idx, bind_ok, h13, he1, bind_ok]
          unfold module_lattice.algebra.ElemBaseField.new
          rw [bind_ok, hacc_idx, bind_ok_prod, hp1_idx, bind_ok_prod]
        · exact hrec
      · rw [hne r hr]; simp only [acc1, hacc_back, List.getElem_set_ne (Ne.symm hr)]
  have houter : ∀ (rem : Nat) (i0 : Usize) (acc : module_lattice.algebra.Vector_2),
      i0.val + rem = 6 →
      (∀ (r : Fin 6) (j : Fin 256), r.val < i0.val →
        ((acc.val[r.val]'(by rw [acc.property]; exact r.isLt)).val[j.val]'(by rw [(acc.val[r.val]'_).property]; exact j.isLt)).val =
          ((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[j.val]'(by rw [(t1.val[r.val]'_).property]; exact j.isLt)).val * 2 ^ 13) →
      ∃ out : module_lattice.algebra.Vector_2,
        ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0 { start := i0, «end» := 6#usize } t1 acc = ok out ∧
        (∀ (r : Fin 6) (j : Fin 256),
          ((out.val[r.val]'(by rw [out.property]; exact r.isLt)).val[j.val]'(by rw [(out.val[r.val]'_).property]; exact j.isLt)).val =
            ((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[j.val]'(by rw [(t1.val[r.val]'_).property]; exact j.isLt)).val * 2 ^ 13) := by
    intro rem
    induction rem with
    | zero =>
      intro i0 acc hi0 hdone
      refine ⟨acc, ?_, fun r j => hdone r j (by omega)⟩
      unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0.body
      rw [range_next_usize_ge i0 6#usize (by show 6 ≤ i0.val; omega), bind_ok_prod]
    | succ rem ih =>
      intro i0 acc hi0 hdone
      have hi_lt : i0.val < 6 := by omega
      set i1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (i0.val + 1)⟩
      have hi1_val : i1.val = i0.val + 1 := by
        have hlt_nb : i0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (i0.val + 1)).toNat = i0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
      have hnext := range_next_usize_lt i0 6#usize (by show i0.val < 6; omega)
      obtain ⟨acc1, hacc1, hne, hall⟩ := hinner i0 hi_lt 256 0#usize acc (by decide) (fun _ _ => rfl)
        (fun _ h => by have : (0#usize).val = 0 := rfl; omega)
      have hdone1 : ∀ (r : Fin 6) (j : Fin 256), r.val < i1.val →
          ((acc1.val[r.val]'(by rw [acc1.property]; exact r.isLt)).val[j.val]'(by rw [(acc1.val[r.val]'_).property]; exact j.isLt)).val =
            ((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[j.val]'(by rw [(t1.val[r.val]'_).property]; exact j.isLt)).val * 2 ^ 13 := by
        intro r j hr
        by_cases heq : r.val = i0.val
        · simpa only [heq] using hall j
        · rw [hne r heq]; exact hdone r j (by omega)
      obtain ⟨out, hout, hout_spec⟩ := ih i1 acc1 (by omega) hdone1
      refine ⟨out, ?_, hout_spec⟩
      unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0
      apply loop_step_cont (a' := ({ start := i1, «end» := 6#usize }, t1, acc1))
      · dsimp only; unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new_loop0.body
        rw [hnext, bind_ok_prod]; dsimp only
        unfold Aeneas.Std.Mono.range_into_iter
        rw [bind_ok, hacc1, bind_ok_prod]
      · exact hout
  unfold ml_dsa.verifying.PrecomputedValues_1MlDsa65.new
    module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default
    Aeneas.Std.Mono.range_into_iter
  have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hdef : ∃ d : module_lattice.algebra.Vector_2, Aeneas.Std.Mono.ha_default = ok d :=
    ⟨Array.repeat 6#usize (Array.repeat 256#usize 0#u32), by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨d, hd⟩ := hdef
  rw [hd, bind_ok, bind_ok, bind_ok, h6]
  obtain ⟨t1_2d, ht1_2d, ht1_2d_eq⟩ := houter 6 0#usize d (by decide) (fun _ _ h => by have : (0#usize).val = 0 := rfl; omega)
  have ht1_2d_can : ∀ r : Fin 6, elemArrayCanonical (t1_2d.val[r.val]'(by rw [t1_2d.property]; exact r.isLt)) := fun r j hj => by
    have hval := ht1_2d_eq r ⟨j, hj⟩
    have hlt := ht1_lt r ⟨j, hj⟩
    show ((t1_2d.val[r.val]'(by rw [t1_2d.property]; exact r.isLt)).val[j]'(by rw [(t1_2d.val[r.val]'_).property]; exact hj)).val < 8380417
    rw [hval]; omega
  obtain ⟨t1_2d_hat, hhat, hhat_can, hhat_eq⟩ := ml_dsa_ntt_vector_2_spec t1_2d ht1_2d_can havx
  rw [ht1_2d, bind_ok, hhat, bind_ok]
  refine ⟨{ A_hat, t1_2d_hat, tr }, rfl, rfl, rfl, hhat_can, fun r j => ?_⟩
  rw [hhat_eq r j]
  apply congrArg (fun p => (MLDSA.Concrete.ntt p).coeffs.get j)
  apply Vector.ext; intro k hk
  have hk256 : k < 256 := hk
  refine Eq.trans (Vector.getElem_ofFn (f := elemArrayToCoeffs (t1_2d.val[r.val]'(by rw [t1_2d.property]; exact r.isLt))) hk256) ?_
  have hrhs : (MLDSA.Concrete.power2RoundShift ((toVcvioT1 t1).get r))[k]'hk =
      (MLDSA.Concrete.power2Scale : MLDSA.Coeff) * (((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[k]'(by rw [(t1.val[r.val]'_).property]; exact hk256)).val : MLDSA.Coeff) := by
    have h1 : ∀ (v : MLDSA.Concrete.Power2High),
        (MLDSA.Concrete.power2RoundShift v)[k]'hk = (MLDSA.Concrete.power2Scale : MLDSA.Coeff) * (v[k]'hk : MLDSA.Coeff) :=
      fun _ => Vector.getElem_map _ hk
    rw [h1]
    congr 1
    have h2 : ((toVcvioT1 t1).get r) = toVcvioPoly (t1.val[r.val]'(by rw [t1.property]; exact r.isLt)) :=
      Vector.get_ofFn _ _
    rw [h2]
    exact Vector.getElem_ofFn hk256
  refine Eq.trans ?_ hrhs.symm
  unfold elemArrayToCoeffs
  have hval := ht1_2d_eq r ⟨k, hk256⟩
  rw [hval]; push_cast
  have hp2s : (MLDSA.Concrete.power2Scale : MLDSA.Coeff) = (2 ^ 13 : MLDSA.Coeff) := rfl
  rw [hp2s]; ring

-- ============================================================================
-- Section 3: Hint weight bound for valid decoded hints
-- ============================================================================

private theorem hintWeightVec_le_of_sigDecode (bytes : ByteArray)
    (cTilde : MLDSA.CommitHashBytes MLDSA.mldsa65) (z : MLDSA.RqVec MLDSA.mldsa65.l)
    (h : Vector MLDSA.Concrete.Hint MLDSA.mldsa65.k)
    (hsig : MLDSA.Concrete.sigDecode MLDSA.mldsa65 bytes = some (cTilde, z, h)) :
    MLDSA.Concrete.hintWeightVec h ≤ MLDSA.mldsa65.omega := by
  have hsig_eq := VcvioEncodingBridge.sigDecode_eq MLDSA.mldsa65 bytes
  rw [hsig_eq] at hsig
  dsimp only at hsig
  split_ifs at hsig with hsz
  · generalize hhBytes : MLDSA.Concrete.sliceByteArray bytes (MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * MLDSA.Concrete.polyZPackedBytes MLDSA.mldsa65) (MLDSA.mldsa65.omega + MLDSA.mldsa65.k) = hBytes at hsig
    have hh_sz : hBytes.data.size = 61 := by
      rw [← hhBytes]; simp only [MLDSA.Concrete.sliceByteArray, _root_.Array.size_ofFn]; rfl
    set y : Array Std.U8 61#usize := Array.from ((List.range 61).map fun i => ⟨BitVec.ofNat 8 (hBytes.data.getD i 0).toNat⟩) (by simp)
    have hy_ba : arrayToByteArray y = hBytes := by
      apply ByteArray.ext; apply _root_.Array.ext
      · simp [arrayToByteArray, y, hh_sz]
      · intro i h1 h2
        have hilt : i < 61 := by rwa [hh_sz] at h2
        simp only [arrayToByteArray, y, Array.from_val, List.map_map, List.getElem_toArray,
          List.getElem_map, List.getElem_range, Function.comp_apply]
        apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change (BitVec.ofNat 8 (hBytes.data.getD i 0).toNat).toNat = (hBytes.data[i]'h2).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt (hBytes.data.getD i 0))]
        simp only [_root_.Array.getD, h2, ↓reduceDIte]; rfl
    have hv := vcvio_hint_bit_unpack_spec y
    rw [hy_ba] at hv
    rw [hv] at hsig
    split_ifs at hsig with hvalid
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨_, _, rfl⟩ := hsig
      -- Count true entries in expectedHint y: each poly i has at most cutAt y (i+1) - cutAt y i true entries
      have hpoly_le : ∀ i : Fin MLDSA.mldsa65.k,
          MLDSA.Concrete.hintWeight ((expectedHint y).get i) ≤ cutAt y (i.val + 1) - cutAt y i.val := by
        intro i
        unfold MLDSA.Concrete.hintWeight expectedHint
        rw [Vector.get_ofFn]
        set P : Nat → Prop := fun k => ∃ j : Nat, ∃ hj : j < 55, cutAt y i.val ≤ j ∧ j < cutAt y (i.val + 1) ∧
          (y.val[j]'(by rw [y.property]; show j < 61; omega)).val = k
        -- Map each k < 256 with P k to a witness j ∈ [cutAt y i, cutAt y (i+1))
        have hcard : (Finset.univ.filter fun k : Fin 256 => @decide (P k.val) (Classical.propDecidable _) = true).card ≤
            (Finset.Ico (cutAt y i.val) (cutAt y (i.val + 1))).card := by
          have hsub : (Finset.univ.filter fun k : Fin 256 => @decide (P k.val) (Classical.propDecidable _) = true) ⊆
              (Finset.Ico (cutAt y i.val) (cutAt y (i.val + 1))).image
                (fun j => if hj : j < 55 then ⟨(y.val[j]'(by rw [y.property]; show j < 61; omega)).val, (y.val[j]'_).hBounds⟩ else 0) := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
            obtain ⟨j, hj55, hlo, hhi, hval⟩ := hk
            rw [Finset.mem_image]
            refine ⟨j, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩
            simp only [hj55, ↓reduceDIte]
            ext; exact hval
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hcount : ((Vector.ofFn fun k : Fin MLDSA.ringDegree =>
            @decide (P k.val) (Classical.propDecidable _)).toList.foldl (fun acc b => acc + bif b then 1 else 0) 0) =
            (Finset.univ.filter fun k : Fin 256 => @decide (P k.val) (Classical.propDecidable _) = true).card := by
          have hfold : ∀ (l : List Bool) (acc : Nat),
              l.foldl (fun a b => a + bif b then 1 else 0) acc = acc + l.count true := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons b bs ih =>
              intro acc; cases b
              · simp only [List.foldl_cons, cond_false, Nat.add_zero, ih, List.count_cons, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
              · simp only [List.foldl_cons, cond_true, ih, List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
          rw [hfold, Nat.zero_add, Vector.toList_ofFn, List.ofFn_eq_map, List.count_eq_length_filter]
          rw [List.filter_map, List.length_map]
          have hnd : ((List.finRange 256).filter (fun k : Fin 256 => (@decide (P k.val) (Classical.propDecidable _) == true))).Nodup :=
            (List.nodup_finRange 256).filter _
          change (List.filter (fun k : Fin 256 => (@decide (P k.val) (Classical.propDecidable _) == true)) (List.finRange 256)).length = _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext k
          simp [List.mem_filter, List.mem_finRange]
        rw [Nat.card_Ico] at hcard
        exact hcount ▸ hcard
      -- Telescope the 6 bounds: sum ≤ cutAt y 6 ≤ 55
      have hv_all := of_decide_eq_true (p := validHintBytes y) (inst := Classical.propDecidable _) hvalid
      have hcuts := hv_all.1
      unfold MLDSA.Concrete.hintWeightVec
      have hsum : ((expectedHint y).toList.foldl (fun acc hi => acc + MLDSA.Concrete.hintWeight hi) 0) =
          ∑ i : Fin MLDSA.mldsa65.k, MLDSA.Concrete.hintWeight ((expectedHint y).get i) := by
        have h6 : ∀ (v : Vector MLDSA.Concrete.Hint 6),
            v.toList.foldl (fun acc hi => acc + MLDSA.Concrete.hintWeight hi) 0 =
              ∑ i : Fin 6, MLDSA.Concrete.hintWeight (v.get i) := by
          intro v
          have hl : v.toList = [v.get 0, v.get 1, v.get 2, v.get 3, v.get 4, v.get 5] := by
            apply List.ext_getElem
            · simp
            · intro j h1 h2
              have hj6 : j < 6 := by simpa using h2
              interval_cases j <;> simp [Vector.get_eq_getElem]
          rw [hl]; simp [Fin.sum_univ_six]
        exact h6 (expectedHint y)
      rw [hsum]
      have hle_sum : ∑ i : Fin MLDSA.mldsa65.k, MLDSA.Concrete.hintWeight ((expectedHint y).get i) ≤
          ∑ i : Fin MLDSA.mldsa65.k, (cutAt y (i.val + 1) - cutAt y i.val) := Finset.sum_le_sum (fun i _ => hpoly_le i)
      have htel : ∑ i : Fin MLDSA.mldsa65.k, (cutAt y (i.val + 1) - cutAt y i.val) ≤ 55 := by
        change ∑ i : Fin 6, (cutAt y (i.val + 1) - cutAt y i.val) ≤ 55
        simp only [Fin.sum_univ_six]
        change (cutAt y 1 - cutAt y 0) + (cutAt y 2 - cutAt y 1) + (cutAt y 3 - cutAt y 2) +
          (cutAt y 4 - cutAt y 3) + (cutAt y 5 - cutAt y 4) + (cutAt y 6 - cutAt y 5) ≤ 55
        rcases hcuts 0 (by decide) with ⟨h0, _⟩
        rcases hcuts 1 (by decide) with ⟨h1, _⟩
        rcases hcuts 2 (by decide) with ⟨h2, _⟩
        rcases hcuts 3 (by decide) with ⟨h3, _⟩
        rcases hcuts 4 (by decide) with ⟨h4, _⟩
        rcases hcuts 5 (by decide) with ⟨h5, h5_le⟩
        simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h5_le
        have hc0 : cutAt y 0 = 0 := rfl
        omega
      exact le_trans hle_sum htel


-- ============================================================================
-- Section 4: Full VerifyingKey.decode and VerifyingKey.verify_internal specs
-- ============================================================================

private theorem vk_decode_full_spec
    (enc : Array Std.U8 1952#usize)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true)
    (h_expandA : expandAWithin4096 (MLDSA.Concrete.pkDecode MLDSA.mldsa65 (arrayToByteArray enc)).1) :
    let pk := MLDSA.Concrete.pkDecode MLDSA.mldsa65 (arrayToByteArray enc)
    let prims := MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65
    ∃ vk : ml_dsa.verifying.VerifyingKey_1,
      ml_dsa.verifying.VerifyingKey_1MlDsa65.decode enc = ok vk ∧
      arrayToBytes vk.rho = pk.1 ∧
      toVcvioT1 vk.t1.inner = pk.2 ∧
      listU8ToByteArray vk.precomputed_values.inner.tr.val =
        MLDSA.Concrete.vectorToByteArray (prims.hashPublicKey pk.1 pk.2) ∧
      (∀ (r : Fin 6) (s : Fin 5) (j : Fin 256),
        let e := (((vk.precomputed_values.inner.A_hat.val[r.val]'(by rw [vk.precomputed_values.inner.A_hat.property]; exact r.isLt)).inner.val[s.val]'(by rw [((vk.precomputed_values.inner.A_hat.val[r.val]'_).inner).property]; exact s.isLt)).val[j.val]'(by rw [(((vk.precomputed_values.inner.A_hat.val[r.val]'_).inner.val[s.val]'_)).property]; exact j.isLt))
        e.val < MLDSA.modulus ∧
        (e.val : MLDSA.Coeff) = (((prims.expandA pk.1).get r).get s).coeffs.get j) ∧
      (∀ r : Fin 6, elemArrayCanonical (vk.precomputed_values.inner.t1_2d_hat.val[r.val]'(by rw [vk.precomputed_values.inner.t1_2d_hat.property]; exact r.isLt))) ∧
      (∀ (r : Fin 6) (j : Fin 256),
        elemArrayToCoeffs (vk.precomputed_values.inner.t1_2d_hat.val[r.val]'(by rw [vk.precomputed_values.inner.t1_2d_hat.property]; exact r.isLt)) j =
          (MLDSA.Concrete.ntt (MLDSA.Concrete.power2RoundShift (pk.2.get r))).coeffs.get j) := by
  intro pk prims
  have hrho_len : (enc.val.take 32).length = (32#usize).val := by rw [List.length_take, enc.property]; decide
  have ht1_len : (enc.val.drop 32).length = (1920#usize).val := by rw [List.length_drop, enc.property]; decide
  let rho : Array Std.U8 32#usize := Array.from (enc.val.take 32) hrho_len
  let t1_enc : Array Std.U8 1920#usize := Array.from (enc.val.drop 32) ht1_len
  have hsplit_vk : ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk enc = ok (rho, t1_enc) := by
    unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk
      hybrid_array.Array_3U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
      haSplitRef
    rfl
  obtain ⟨t1, ht1, ht1_eq⟩ := decode_t1_refines_vcvio t1_enc
  have ht1_lt := decode_t1_lt_1024 t1_enc t1 ht1
  have hrho_eq : arrayToBytes rho = pk.1 := by
    apply Vector.ext; intro i hi
    have hi32 : i < 32 := hi
    simp only [pk, VcvioEncodingBridge.pkDecode_eq, arrayToBytes, MLDSA.Concrete.byteArrayToVector,
      Vector.getElem_ofFn, Vector.getElem_mk, List.getElem_toArray, List.getElem_map, Nat.zero_add]
    have hlt_ba : i < (arrayToByteArray enc).data.size := by simp [arrayToByteArray, enc.property]; change i < 1952; omega
    change u8ToByte (rho.val[i]'(by rw [rho.property]; exact hi32)) = ((arrayToByteArray enc).data[i]?).getD 0
    rw [_root_.Array.getElem?_eq_getElem hlt_ba, Option.getD_some]
    simp [arrayToByteArray, rho, Array.from_val, List.getElem_take]
  have hsl_sz : ∀ (b : ByteArray) (s n : Nat), (MLDSA.Concrete.sliceByteArray b s n).data.size = n :=
    fun _ _ _ => _root_.Array.size_ofFn
  have hsl_get : ∀ (b : ByteArray) (s n i : Nat) (hi : i < (MLDSA.Concrete.sliceByteArray b s n).data.size),
      (MLDSA.Concrete.sliceByteArray b s n).data[i]'hi = MLDSA.Concrete.getByteD b (s + i) :=
    fun _ _ _ _ _ => _root_.Array.getElem_ofFn _
  have ht1_vcvio : toVcvioT1 t1 = pk.2 := by
    rw [ht1_eq]
    apply Vector.ext; intro r hr
    have hr6 : r < 6 := hr
    simp only [pk, VcvioEncodingBridge.pkDecode_eq, Vector.getElem_ofFn]
    apply congrArg MLDSA.Concrete.polyT1Unpack
    have h320 : MLDSA.Concrete.polyT1PackedBytes = 320 := by decide
    have h1920 : MLDSA.mldsa65.k * MLDSA.Concrete.polyT1PackedBytes = 1920 := by decide
    apply ByteArray.ext; apply _root_.Array.ext
    · rw [hsl_sz, hsl_sz]
    · intro k h1 h2
      have hk_lt : k < 320 := by rw [hsl_sz, h320] at h2; exact h2
      rw [hsl_get, hsl_get]
      simp only [h320]
      have hlt_t1 : r * 320 + k < (arrayToByteArray t1_enc).data.size := by
        simp [arrayToByteArray, t1_enc.property]; change r * 320 + k < 1920; omega
      have hlt_sl : r * 320 + k < (MLDSA.Concrete.sliceByteArray (arrayToByteArray enc) 32 (MLDSA.mldsa65.k * 320)).data.size := by
        rw [hsl_sz]; change r * 320 + k < 6 * 320; omega
      have hgetD : ∀ (b : ByteArray) (i : Nat) (hi : i < b.data.size),
          MLDSA.Concrete.getByteD b i = b.data[i]'hi := fun b i hi => by
        unfold MLDSA.Concrete.getByteD
        change (b.data[i]?).getD 0 = b.data[i]'hi
        rw [_root_.Array.getElem?_eq_getElem hi, Option.getD_some]
      rw [hgetD _ _ hlt_t1, hgetD _ _ hlt_sl, hsl_get]
      have hlt_enc : 32 + (r * 320 + k) < (arrayToByteArray enc).data.size := by
        simp [arrayToByteArray, enc.property]; change 32 + (r * 320 + k) < 1952; omega
      rw [hgetD _ _ hlt_enc]
      have hdrop : (t1_enc.val)[r * 320 + k]'(by rw [t1_enc.property]; change r * 320 + k < 1920; omega) =
          enc.val[32 + (r * 320 + k)]'(by rw [enc.property]; change 32 + (r * 320 + k) < 1952; omega) :=
        array_from_drop_getElem enc 32 ht1_len (r * 320 + k) (by change r * 320 + k < 1920; omega)
          (by rw [enc.property]; change 32 + (r * 320 + k) < 1952; omega)
      rw [arrayToByteArray_getElem, arrayToByteArray_getElem]
      exact congrArg u8ToByte hdrop
  -- tr = SHAKE256(enc, 64)
  obtain ⟨ss0, hss0, hss0_inv⟩ := shake256_default_spec
  obtain ⟨ss1, hss1, hss1_inv⟩ := shake256_absorb_spec hss0_inv (Array.to_slice enc)
  obtain ⟨tr, ss2, htr, htr_eq⟩ := shake256_squeeze_new_64_spec hss1_inv
  have htr_vcvio : listU8ToByteArray tr.val = MLDSA.Concrete.vectorToByteArray (prims.hashPublicKey pk.1 pk.2) := by
    rw [htr_eq]
    have henc_ba : ByteArray.empty ++ listU8ToByteArray (Array.to_slice enc).val = arrayToByteArray enc := by
      apply ByteArray.ext; apply _root_.Array.ext
      · simp [listU8ToByteArray, arrayToByteArray, Array.to_slice, Slice.from_val]
      · intro k h1 h2; simp [listU8ToByteArray, arrayToByteArray, Array.to_slice, Slice.from_val, u8ToVcvio, u8ToByte]
    rw [henc_ba]
    have hpk_rt : MLDSA.Concrete.pkEncode MLDSA.mldsa65 pk.1 pk.2 = arrayToByteArray enc :=
      pkEncode_pkDecode_mldsa65 (arrayToByteArray enc) (by simp [arrayToByteArray, ByteArray.size, enc.property])
    change VCVio.Algorithms.Keccak.shake256 (arrayToByteArray enc) 64 =
      MLDSA.Concrete.vectorToByteArray (MLDSA.Concrete.byteArrayToVector (VCVio.Algorithms.Keccak.shake256 (MLDSA.Concrete.pkEncode MLDSA.mldsa65 pk.1 pk.2) 64) 0 64)
    rw [hpk_rt]
    have hsh_sz : (VCVio.Algorithms.Keccak.shake256 (arrayToByteArray enc) 64).size = 64 :=
      VCVio.Algorithms.Keccak.shake256_size _ 64
    apply ByteArray.ext; apply _root_.Array.ext
    · simp [MLDSA.Concrete.vectorToByteArray, hsh_sz]
    · intro k h1 h2
      have hk : k < 64 := by simpa [MLDSA.Concrete.vectorToByteArray] using h2
      simp only [MLDSA.Concrete.vectorToByteArray, MLDSA.Concrete.byteArrayToVector, Vector.toArray_ofFn,
        _root_.Array.getElem_ofFn, Nat.zero_add, MLDSA.Concrete.getByteD]
      have hk' : k < (VCVio.Algorithms.Keccak.shake256 (arrayToByteArray enc) 64).data.size := by rw [ByteArray.size_data, hsh_sz]; exact hk
      change _ = ((VCVio.Algorithms.Keccak.shake256 (arrayToByteArray enc) 64).data[k]?).getD 0
      rw [_root_.Array.getElem?_eq_getElem hk']; rfl
  -- expand_a rho
  have hrho_vec : (Vector.ofFn fun i : Fin 32 => u8ToVcvio (rho.val[i.val]'(by rw [rho.property]; exact i.isLt))) = pk.1 := by
    rw [← hrho_eq]; apply Vector.ext; intro i hi
    simp [arrayToBytes, u8ToVcvio, u8ToByte]
  obtain ⟨A_hat, hA, hA_spec⟩ := expand_a_refines_vcvio rho (hrho_vec.symm ▸ h_expandA)
  -- PrecomputedValues.new
  obtain ⟨pv, hpv, hpv_A, hpv_tr, hpv_can, hpv_eq⟩ := precomputed_values_new_spec t1 tr A_hat ht1_lt havx
  refine ⟨{ rho, t1 := { inner := t1 }, precomputed_values := { inner := pv } }, ?_, hrho_eq, ht1_vcvio, ?_, ?_, ?_, ?_⟩
  · unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.decode
    rw [hsplit_vk, bind_ok_prod, ht1, bind_ok, hss0, bind_ok]
    unfold Aeneas.Std.Mono.ha_as_slice
    rw [bind_ok, hss1, bind_ok, htr, bind_ok_prod]
    rw [ha_clone_u8_arr, bind_ok]
    unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.new_expand_a Aeneas.Std.Mono.ha_as_slice
    rw [bind_ok, hA, bind_ok]
    unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.new
      module_lattice.maybe_box.MaybeBox_7Vector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.new
      module_lattice.maybe_box.MaybeBox_8PrecomputedValues_1MlDsa65.new
    rw [hpv, bind_ok, bind_ok, bind_ok]
  · simp only [hpv_tr]; exact htr_vcvio
  · intro r s j; simp only [hpv_A]; have h := hA_spec r s j; rw [hrho_vec] at h; exact h
  · exact hpv_can
  · intro r j; rw [hpv_eq r j, ht1_vcvio]

private theorem raw_verify_mu_loop_spec
    (vk : ml_dsa.verifying.VerifyingKey_1)
    (z_hat : module_lattice.algebra.NttVector_1)
    (c_hat : module_lattice.algebra.NttPolynomial)
    (aHat : MLDSA.TqMatrix MLDSA.mldsa65.k MLDSA.mldsa65.l)
    (z : MLDSA.RqVec MLDSA.mldsa65.l)
    (c : MLDSA.ChallengePoly)
    (t1 : Vector MLDSA.Concrete.Power2High MLDSA.mldsa65.k)
    (hA : ∀ (r : Fin 6) (s : Fin 5) (j : Fin 256),
      let e := (((vk.precomputed_values.inner.A_hat.val[r.val]'(by rw [vk.precomputed_values.inner.A_hat.property]; exact r.isLt)).inner.val[s.val]'(by rw [((vk.precomputed_values.inner.A_hat.val[r.val]'_).inner).property]; exact s.isLt)).val[j.val]'(by rw [(((vk.precomputed_values.inner.A_hat.val[r.val]'_).inner.val[s.val]'_)).property]; exact j.isLt))
      e.val < MLDSA.modulus ∧ (e.val : MLDSA.Coeff) = ((aHat.get r).get s).coeffs.get j)
    (hz_can : ∀ s : Fin 5, elemArrayCanonical (z_hat.val[s.val]'(by rw [z_hat.property]; exact s.isLt)))
    (hz_eq : ∀ (s : Fin 5) (j : Fin 256),
      elemArrayToCoeffs (z_hat.val[s.val]'(by rw [z_hat.property]; exact s.isLt)) j =
        (MLDSA.Concrete.ntt (z.get s)).coeffs.get j)
    (hc_can : elemArrayCanonical c_hat)
    (hc_eq : ∀ j : Fin 256, elemArrayToCoeffs c_hat j = (MLDSA.Concrete.ntt c).coeffs.get j)
    (ht1_can : ∀ r : Fin 6, elemArrayCanonical (vk.precomputed_values.inner.t1_2d_hat.val[r.val]'(by rw [vk.precomputed_values.inner.t1_2d_hat.property]; exact r.isLt)))
    (ht1_eq : ∀ (r : Fin 6) (j : Fin 256),
      elemArrayToCoeffs (vk.precomputed_values.inner.t1_2d_hat.val[r.val]'(by rw [vk.precomputed_values.inner.t1_2d_hat.property]; exact r.isLt)) j =
        (MLDSA.Concrete.ntt (MLDSA.Concrete.power2RoundShift (t1.get r))).coeffs.get j)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∀ (rem : Nat) (k0 : Usize) (w1p : module_lattice.algebra.Vector_2),
      k0.val + rem = 6 →
      (∀ r : Fin 6, r.val < k0.val →
        elemArrayCanonical (w1p.val[r.val]'(by rw [w1p.property]; exact r.isLt)) ∧
        toVcvioPoly (w1p.val[r.val]'(by rw [w1p.property]; exact r.isLt)) =
          (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
            MLDSA.Concrete.concreteNTTRingOps aHat c z t1).get r) →
      ∃ out : module_lattice.algebra.Vector_2,
        ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu_loop { start := k0, «end» := 6#usize } vk z_hat c_hat w1p = ok out ∧
        isCanonicalVec6 out ∧
        toVcvioVec6 out =
          MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
            MLDSA.Concrete.concreteNTTRingOps aHat c z t1 := by
  intro rem
  induction rem with
  | zero =>
    intro k0 w1p hk0 hdone
    refine ⟨w1p, ?_, fun i hi j hj => (hdone ⟨i, hi⟩ (by omega)).1 j hj, ?_⟩
    · unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu_loop
      apply loop_step_done; dsimp only; unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu_loop.body
      rw [range_next_usize_ge k0 6#usize (by show 6 ≤ k0.val; omega), bind_ok_prod]
    · apply Vector.ext; intro r hr
      have h := (hdone ⟨r, hr⟩ (by omega)).2
      have h1 : (toVcvioVec6 w1p)[r]'hr = toVcvioPoly (w1p.val[r]'(by rw [w1p.property]; exact hr)) :=
        Vector.getElem_ofFn hr
      rw [h1, h]
      exact Vector.get_eq_getElem _ (⟨r, hr⟩ : Fin MLDSA.mldsa65.k)
  | succ rem ih =>
    intro k0 w1p hk0 hdone
    have hk_lt : k0.val < 6 := by omega
    set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k0.val + 1)⟩
    have hk1_val : k1.val = k0.val + 1 := by
      have hlt_nb : k0.val + 1 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      change (BitVec.ofNat System.Platform.numBits (k0.val + 1)).toNat = k0.val + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb]
    have hnext := range_next_usize_lt k0 6#usize (by show k0.val < 6; omega)
    set pv := vk.precomputed_values.inner
    set np := pv.t1_2d_hat.val[k0.val]'(by rw [pv.t1_2d_hat.property]; exact hk_lt)
    have hnp_idx : Aeneas.Std.Mono.ha_index_usize pv.t1_2d_hat k0 = ok np := by
      unfold Aeneas.Std.Mono.ha_index_usize
      obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize pv.t1_2d_hat k0) (P := fun u => u = np) (by step; assumption)
      rw [hu, heq]
    set row_mb := pv.A_hat.val[k0.val]'(by rw [pv.A_hat.property]; exact hk_lt)
    have hrow_idx : Aeneas.Std.Mono.ha_index_usize pv.A_hat k0 = ok row_mb := by
      unfold Aeneas.Std.Mono.ha_index_usize
      obtain ⟨u, hu, heq⟩ := of_wp (e := Array.index_usize pv.A_hat k0) (P := fun u => u = row_mb) (by step; assumption)
      rw [hu, heq]
    have hrow_len : (Array.to_slice row_mb.inner).val.length = 5 := by simp [Array.to_slice, row_mb.inner.property]
    have hz_len : (Array.to_slice z_hat).val.length = 5 := by simp [Array.to_slice, z_hat.property]
    obtain ⟨np1, hdot, hnp1_can, hnp1_eq⟩ := ml_dsa_dot_minus_spec (Array.to_slice row_mb.inner) (Array.to_slice z_hat)
      (some c_hat) (some np) (by rw [hrow_len, hz_len]) (by rw [hrow_len]; decide)
      (fun s hs j hj => by
        have hs5 : s < 5 := by omega
        simpa [Array.to_slice, row_mb, MLDSA.modulus] using (hA ⟨k0.val, hk_lt⟩ ⟨s, hs5⟩ ⟨j, hj⟩).1)
      (fun s hs j hj => by
        have hs5 : s < 5 := by omega
        simpa [Array.to_slice] using hz_can ⟨s, hs5⟩ j hj)
      (fun _ h => by cases h; exact hc_can)
      (fun _ h => by cases h; exact ht1_can ⟨k0.val, hk_lt⟩)
      havx
    obtain ⟨p, hp, hp_can, hp_eq⟩ := ml_dsa_ntt_inverse_polynomial_spec np1 hnp1_can havx
    obtain ⟨⟨_, w1p_back⟩, hw1p_idx, hw1p_back⟩ := of_wp (e := Aeneas.Std.Mono.ha_index_mut_usize w1p k0)
      (P := fun q => ∀ x, (q.2 x).val = w1p.val.set k0.val x)
      (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨_, _, hb⟩; rw [hb]; simp)
    set w1p1 := w1p_back p
    have hp_vcvio : toVcvioPoly p =
        (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
          MLDSA.Concrete.concreteNTTRingOps aHat c z t1).get ⟨k0.val, hk_lt⟩ := by
      apply Vector.ext; intro j hj
      have hpj := hp_eq ⟨j, hj⟩
      have hpj := hp_eq ⟨j, hj⟩
      refine Eq.trans (Vector.getElem_ofFn (f := elemArrayToCoeffs p) hj) ?_
      rw [hpj]
      -- Match computeWApprox at row k0
      unfold MLDSA.computeWApprox; dsimp only
      rw [LatticeCrypto.TransformOps.unhatVec_get]
      have htp : ({ coeffs := Vector.ofFn (elemArrayToCoeffs np1) } : MLDSA.Tq) =
          (LatticeCrypto.TransformOps.matVecMul MLDSA.Concrete.concreteNTTRingOps aHat
              (LatticeCrypto.TransformOps.hatVec MLDSA.Concrete.concreteNTTRingOps z) -
            LatticeCrypto.TransformOps.scalarVecMul MLDSA.Concrete.concreteNTTRingOps
              (MLDSA.Concrete.concreteNTTRingOps.toHat c)
              (LatticeCrypto.TransformOps.hatVec MLDSA.Concrete.concreteNTTRingOps
                ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).power2RoundShiftVec t1))).get ⟨k0.val, hk_lt⟩ := by
        apply LatticeCrypto.TransformPoly.ext; apply Vector.ext; intro idx_n hidx_n
        have hidx256 : idx_n < 256 := hidx_n
        set idx : Fin 256 := ⟨idx_n, hidx256⟩
        dsimp only
        refine Eq.trans (Vector.getElem_ofFn (f := elemArrayToCoeffs np1) hidx256) ?_
        rw [hnp1_eq idx]
        simp only [hrow_len, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hA_c : ∀ (s : Nat) (hs : s < 5), elemArrayToCoeffs ((Array.to_slice row_mb.inner).val[s]'(by rw [hrow_len]; exact hs)) idx =
            ((aHat.get ⟨k0.val, hk_lt⟩).get ⟨s, hs⟩).coeffs.get idx := fun s hs => by
          unfold elemArrayToCoeffs; simp only [Array.to_slice, Slice.from_val]
          exact (hA ⟨k0.val, hk_lt⟩ ⟨s, hs⟩ idx).2
        have hz_c : ∀ (s : Nat) (hs : s < 5), elemArrayToCoeffs ((Array.to_slice z_hat).val[s]'(by rw [hz_len]; exact hs)) idx =
            (MLDSA.Concrete.ntt (z.get ⟨s, hs⟩)).coeffs.get idx := fun s hs => by
          simp only [Array.to_slice, Slice.from_val]
          exact hz_eq ⟨s, hs⟩ idx
        simp only [show (0 : Nat) < 5 by decide, show (1 : Nat) < 5 by decide, show (2 : Nat) < 5 by decide,
          show (3 : Nat) < 5 by decide, show (4 : Nat) < 5 by decide, ↓reduceDIte,
          hA_c 0 (by decide), hA_c 1 (by decide), hA_c 2 (by decide), hA_c 3 (by decide), hA_c 4 (by decide),
          hz_c 0 (by decide), hz_c 1 (by decide), hz_c 2 (by decide), hz_c 3 (by decide), hz_c 4 (by decide),
          hc_eq idx, np, ht1_eq ⟨k0.val, hk_lt⟩ idx]
        have hsub_c : ∀ (u v : MLDSA.Tq), (u - v).coeffs[idx_n]'hidx_n = u.coeffs[idx_n]'hidx_n - v.coeffs[idx_n]'hidx_n :=
          fun u v => Vector.getElem_zipWith hidx_n
        have hadd_c : ∀ (u v : MLDSA.Tq), (u + v).coeffs[idx_n]'hidx_n = u.coeffs[idx_n]'hidx_n + v.coeffs[idx_n]'hidx_n :=
          fun u v => Vector.getElem_zipWith hidx_n
        have hvec_sub : ∀ (u v : MLDSA.TqVec MLDSA.mldsa65.k) (i : Fin MLDSA.mldsa65.k),
            ((u - v).get i).coeffs[idx_n]'hidx_n =
              (u.get i).coeffs[idx_n]'hidx_n - (v.get i).coeffs[idx_n]'hidx_n := by
          intro u v i
          have h1 : (u - v).get i = u.get i - v.get i :=
            LatticeCrypto.Poly.get_zipWith (· - ·) u v i
          rw [h1]; exact hsub_c _ _
        refine Eq.trans ?_ (hvec_sub _ _ ⟨k0.val, hk_lt⟩).symm
        have hmul_c : ∀ (u v : MLDSA.Tq),
            (MLDSA.Concrete.concreteNTTRingOps.mulHat u v).coeffs[idx_n]'hidx_n =
              u.coeffs.get idx * v.coeffs.get idx := fun u v => by
          change (MLDSA.Concrete.multiplyNTTs u v).coeffs[idx_n]'hidx_n = _
          unfold MLDSA.Concrete.multiplyNTTs
          exact Vector.getElem_ofFn hidx_n
        have hmat_c : ((LatticeCrypto.TransformOps.matVecMul MLDSA.Concrete.concreteNTTRingOps aHat
            (LatticeCrypto.TransformOps.hatVec MLDSA.Concrete.concreteNTTRingOps z)).get ⟨k0.val, hk_lt⟩).coeffs[idx_n]'hidx_n =
            ((aHat.get ⟨k0.val, hk_lt⟩).get (0 : Fin 5)).coeffs.get idx * (MLDSA.Concrete.ntt (z.get (0 : Fin 5))).coeffs.get idx +
            ((aHat.get ⟨k0.val, hk_lt⟩).get (1 : Fin 5)).coeffs.get idx * (MLDSA.Concrete.ntt (z.get (1 : Fin 5))).coeffs.get idx +
            ((aHat.get ⟨k0.val, hk_lt⟩).get (2 : Fin 5)).coeffs.get idx * (MLDSA.Concrete.ntt (z.get (2 : Fin 5))).coeffs.get idx +
            ((aHat.get ⟨k0.val, hk_lt⟩).get (3 : Fin 5)).coeffs.get idx * (MLDSA.Concrete.ntt (z.get (3 : Fin 5))).coeffs.get idx +
            ((aHat.get ⟨k0.val, hk_lt⟩).get (4 : Fin 5)).coeffs.get idx * (MLDSA.Concrete.ntt (z.get (4 : Fin 5))).coeffs.get idx := by
          have hfold5 : ∀ (v : Vector MLDSA.Tq MLDSA.mldsa65.l),
              (v.foldl (· + ·) 0).coeffs[idx_n]'hidx_n =
                (v.get (0 : Fin 5)).coeffs[idx_n]'hidx_n + (v.get (1 : Fin 5)).coeffs[idx_n]'hidx_n +
                (v.get (2 : Fin 5)).coeffs[idx_n]'hidx_n + (v.get (3 : Fin 5)).coeffs[idx_n]'hidx_n +
                (v.get (4 : Fin 5)).coeffs[idx_n]'hidx_n := by
            intro v
            have hl : v.toList = [v.get (0 : Fin 5), v.get (1 : Fin 5), v.get (2 : Fin 5), v.get (3 : Fin 5), v.get (4 : Fin 5)] := by
              apply List.ext_getElem (by rw [Vector.length_toList]; rfl)
              intro m hm1 hm2
              have hm5 : m < 5 := by simpa using hm2
              interval_cases m <;> simp [Vector.get_eq_getElem, Vector.getElem_toList] <;> rfl
            rw [← Vector.foldl_toList, hl]
            simp only [List.foldl_cons, List.foldl_nil, hadd_c]
            have hz0 : (0 : MLDSA.Tq).coeffs[idx_n]'hidx_n = 0 := by
              change (Vector.replicate MLDSA.ringDegree (0 : MLDSA.Coeff))[idx_n]'hidx_n = 0
              exact Vector.getElem_replicate hidx_n
            rw [hz0, zero_add]
          unfold LatticeCrypto.TransformOps.matVecMul LatticeCrypto.TransformOps.hatVec
          rw [Vector.get_map]
          unfold LatticeCrypto.TransformOps.dot
          rw [hfold5]
          have hzw : ∀ s : Fin MLDSA.mldsa65.l,
              ((Vector.zipWith MLDSA.Concrete.concreteNTTRingOps.mulHat (aHat.get ⟨k0.val, hk_lt⟩)
                (Vector.map MLDSA.Concrete.concreteNTTRingOps.toHat z)).get s).coeffs[idx_n]'hidx_n =
              ((aHat.get ⟨k0.val, hk_lt⟩).get s).coeffs.get idx * (MLDSA.Concrete.ntt (z.get s)).coeffs.get idx := fun s => by
            have h1 : (Vector.zipWith MLDSA.Concrete.concreteNTTRingOps.mulHat (aHat.get ⟨k0.val, hk_lt⟩)
                (Vector.map MLDSA.Concrete.concreteNTTRingOps.toHat z)).get s =
                MLDSA.Concrete.concreteNTTRingOps.mulHat ((aHat.get ⟨k0.val, hk_lt⟩).get s)
                  ((Vector.map MLDSA.Concrete.concreteNTTRingOps.toHat z).get s) :=
              LatticeCrypto.Poly.get_zipWith _ _ _ s
            rw [h1, hmul_c, Vector.get_map]
            rfl
          simp only [hzw (0 : Fin 5), hzw (1 : Fin 5), hzw (2 : Fin 5), hzw (3 : Fin 5), hzw (4 : Fin 5)]
        have hsc_c : ((LatticeCrypto.TransformOps.scalarVecMul MLDSA.Concrete.concreteNTTRingOps
            (MLDSA.Concrete.concreteNTTRingOps.toHat c)
            (LatticeCrypto.TransformOps.hatVec MLDSA.Concrete.concreteNTTRingOps
              ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).power2RoundShiftVec t1))).get ⟨k0.val, hk_lt⟩).coeffs[idx_n]'hidx_n =
            (MLDSA.Concrete.ntt c).coeffs.get idx * (MLDSA.Concrete.ntt (MLDSA.Concrete.power2RoundShift (t1.get ⟨k0.val, hk_lt⟩))).coeffs.get idx := by
          unfold LatticeCrypto.TransformOps.scalarVecMul LatticeCrypto.TransformOps.hatVec MLDSA.Primitives.power2RoundShiftVec
          rw [Vector.get_map, Vector.get_map]
          have h1 : (Vector.map (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).power2RoundShift t1).get ⟨k0.val, hk_lt⟩ =
              MLDSA.Concrete.power2RoundShift (t1.get ⟨k0.val, hk_lt⟩) := Vector.get_map _ _ _
          rw [h1, hmul_c]; rfl
        rw [hmat_c, hsc_c]
        rfl
      rw [htp]
      exact Vector.get_eq_getElem _ ⟨j, hj⟩
    have hdone1 : ∀ r : Fin 6, r.val < k1.val →
        elemArrayCanonical (w1p1.val[r.val]'(by rw [w1p1.property]; exact r.isLt)) ∧
        toVcvioPoly (w1p1.val[r.val]'(by rw [w1p1.property]; exact r.isLt)) =
          (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
            MLDSA.Concrete.concreteNTTRingOps aHat c z t1).get r := by
      intro r hr
      by_cases heq : r.val = k0.val
      · have hget : w1p1.val[r.val]'(by rw [w1p1.property]; exact r.isLt) = p := by
          simp only [w1p1, hw1p_back, heq, List.getElem_set_self]
        rw [hget]; refine ⟨hp_can, ?_⟩
        have hr_eq : r = ⟨k0.val, hk_lt⟩ := Fin.ext heq
        rw [hr_eq]; exact hp_vcvio
      · have hget : w1p1.val[r.val]'(by rw [w1p1.property]; exact r.isLt) = w1p.val[r.val]'(by rw [w1p.property]; exact r.isLt) := by
          simp only [w1p1, hw1p_back, List.getElem_set_ne (Ne.symm heq)]
        rw [hget]; exact hdone r (by omega)
    obtain ⟨out, hout, hout_can, hout_eq⟩ := ih k1 w1p1 (by omega) hdone1
    refine ⟨out, ?_, hout_can, hout_eq⟩
    unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu_loop
    apply loop_step_cont (a' := ({ start := k1, «end» := 6#usize }, w1p1))
    · dsimp only; unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu_loop.body
      rw [hnext, bind_ok_prod]; dsimp only
      unfold module_lattice.maybe_box.MaybeBox_8.Insts.CoreOpsDerefDeref.deref
      rw [bind_ok, hnp_idx, bind_ok]
      unfold ml_dsa.algebra.NttMatrix_1UInt_9UInt_10UInt_5UTermB1B1B0UInt_23UInt_4UInt_5UTermB1B0B1.mul_sub_row
      rw [hrow_idx, bind_ok]
      unfold module_lattice.maybe_box.MaybeBox_6.Insts.CoreOpsDerefDeref.deref Aeneas.Std.Mono.ha_as_slice
      rw [bind_ok, bind_ok, bind_ok, hdot, bind_ok, hp, bind_ok, hw1p_idx, bind_ok_prod]
    · exact hout

private theorem sig_z_canonical (bytes : Slice Std.U8) (sig : ml_dsa.Signature_1)
    (h : ml_dsa_65_sig_try_from bytes = ok (some sig)) :
    ∀ r : Fin 5, elemArrayCanonical (sig.z.inner.val[r.val]'(by rw [sig.z.inner.property]; exact r.isLt)) := by
  by_cases hlen : bytes.val.length = (3309#usize).val
  · set enc : Array Std.U8 3309#usize := Array.from bytes.val hlen
    have htry : ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
        ok (core.result.Result.Ok enc) := by
      unfold ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
      rw [dite_eq_left hlen]
    set enc1 : Array Std.U8 3248#usize := Array.from (enc.val.take 3248) (by rw [List.length_take, enc.property]; decide)
    set h_arr : Array Std.U8 61#usize := Array.from (enc.val.drop 3248) (by rw [List.length_drop, enc.property]; decide)
    set c_arr : Array Std.U8 48#usize := Array.from (enc1.val.take 48) (by rw [List.length_take, enc1.property]; decide)
    set z_arr : Array Std.U8 3200#usize := Array.from (enc1.val.drop 48) (by rw [List.length_drop, enc1.property]; decide)
    have hsplit : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig enc = ok (c_arr, z_arr, h_arr) := by
      unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig
        hybrid_array.Array_5U8UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
        hybrid_array.Array_27U8UInt_86UInt_87UInt_88UInt_89UInt_90UInt_91UInt_79UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
        haSplitRef
      simp only [bind_ok]; rfl
    obtain ⟨zv, hzv, hzv_can, _⟩ := decode_z_refines_vcvio z_arr
    obtain ⟨hm_out, hhm, _⟩ := hint_bit_unpack_refines_vcvio h_arr
    obtain ⟨zn, hzn, _⟩ := vec_infinity_norm_spec zv hzv_can
    unfold ml_dsa_65_sig_try_from ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from at h
    rw [htry, bind_ok] at h; dsimp only at h
    have hgb : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524092#u32 := by
      have hbeta : ml_dsa.param.ParameterSet.BETA.default = ok 196#u32 := by
        unfold ml_dsa.param.ParameterSet.BETA.default
          ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU
          typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U32
        have hcast : (UScalar.cast .U32 49#usize : Std.U32) = 49#u32 := by
          apply UScalar.eq_of_val_eq
          change (BitVec.setWidth 32 (49#usize).bv).toNat = 49
          rw [BitVec.toNat_setWidth]; simp
        rw [hcast]; unfold lift; rw [bind_ok]
        obtain ⟨u, hu, hu_val⟩ := of_wp (e := 49#u32 * 4#u32) (P := fun u => u.val = 196) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq hu_val
      unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
        typenum.uint.UInt_101.Insts.TypenumMarker_traitsUnsigned.U32
      apply bind_step hbeta
      obtain ⟨u, hu, hu_val⟩ := of_wp (e := 524288#u32 - 196#u32) (P := fun u => u.val = 524092) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq hu_val
    have hdec : ml_dsa.Signature_1MlDsa65.decode enc =
        match hm_out with
        | none => ok none
        | some hv =>
          if zn ≥ 524092#u32 then ok none
          else ok (some { c_tilde := c_arr, z := { inner := zv }, h := hv }) := by
      unfold ml_dsa.Signature_1MlDsa65.decode
      apply bind_step hsplit
      apply bind_step (ha_clone_u8_arr c_arr)
      apply bind_step hzv
      apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new zv = ok { inner := zv })
      apply bind_step hhm
      cases hm_out with
      | none => rfl
      | some hv =>
        apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref { inner := zv } = ok zv)
        apply bind_step hzn
        apply bind_step hgb
        rfl
    simp only [hdec, bind_ok] at h
    cases hm_out with
    | none =>
      simp only [ml_dsa_extract_harness.signature.error.Error.new,
        ml_dsa_extract_harness.signature.error.Error.Insts.CoreDefaultDefault.default,
        bind_ok, core.result.Result.ok_opt, ok.injEq] at h
      cases h
    | some hv =>
      dsimp only at h
      split_ifs at h with hge
      · simp only [ml_dsa_extract_harness.signature.error.Error.new,
          ml_dsa_extract_harness.signature.error.Error.Insts.CoreDefaultDefault.default,
          bind_ok, core.result.Result.ok_opt, ok.injEq] at h
        cases h
      · simp only [bind_ok, core.result.Result.ok_opt, ok.injEq, Option.some.injEq] at h
        subst h; intro r j hj; exact hzv_can r.val r.isLt j hj
  · unfold ml_dsa_65_sig_try_from ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
      ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from at h
    rw [dite_eq_right hlen, bind_ok] at h
    simp only [ml_dsa_extract_harness.signature.error.Error.new,
      ml_dsa_extract_harness.signature.error.Error.Insts.CoreDefaultDefault.default,
      bind_ok, core.result.Result.ok_opt, ok.injEq] at h
    cases h

-- ============================================================================
-- Section 5: Main Theorem — ml_dsa_65_verify_internal_bytes refines VCVio
-- ============================================================================

/-- End-to-end refinement and panic-freedom theorem for Aeneas-extracted ML-DSA-65
    `verify_internal` on raw byte slices against VCVio's
    `MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65`. -/
theorem ml_dsa_65_verify_internal_bytes_refines_vcvio
    (pk_bytes msg sig_bytes : Slice Std.U8)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true)
    (h_expandA : ∀ rho t1,
      MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray pk_bytes) = some (rho, t1) →
      expandAWithin4096 rho)
    (h_sampleInBall : ∀ cTilde z h,
      MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray sig_bytes) = some (cTilde, z, h) →
      sampleInBallWithin4096 cTilde) :
    ml_dsa_65_verify_internal_bytes pk_bytes msg sig_bytes =
      ok (MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65
            (sliceToByteArray pk_bytes) (sliceToListByte msg) (sliceToByteArray sig_bytes)) := by
  unfold ml_dsa_65_verify_internal_bytes
  by_cases hpk_len : pk_bytes.val.length = (1952#usize).val
  · -- Valid 1952-byte public key
    set enc : Array Std.U8 1952#usize := Array.from pk_bytes.val hpk_len
    have hpk_ba : sliceToByteArray pk_bytes = arrayToByteArray enc := by
      simp [sliceToByteArray, arrayToByteArray, enc, Array.from_val]
    have hpk_sz : (sliceToByteArray pk_bytes).size = MLDSA.mldsa65.publicKeyBytes := by
      rw [sliceToByteArray_size]; exact hpk_len
    set pk := MLDSA.Concrete.pkDecode MLDSA.mldsa65 (arrayToByteArray enc)
    have hpk_chk : MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray pk_bytes) =
        some (pk.1, pk.2) := by
      rw [MLDSA.Concrete.pkDecodeChecked_eq_some_of_size_eq _ _ hpk_sz, hpk_ba]
    obtain ⟨vk, hvk_dec, hvk_rho, hvk_t1, hvk_tr, hvk_A, hvk_t1_can, hvk_t1_eq⟩ :=
      vk_decode_full_spec enc havx (h_expandA pk.1 pk.2 hpk_chk)
    have hvk_try : ml_dsa_65_vk_try_from pk_bytes = ok (some vk) := by
      unfold ml_dsa_65_vk_try_from ArrayU81952.Insts.CoreConvertTryFromSharedSliceU8.try_from
      rw [dite_eq_left hpk_len, bind_ok]
      dsimp only
      rw [hvk_dec, bind_ok]
    rw [hvk_try, bind_ok]
    dsimp only
    -- Decode signature
    obtain ⟨osig, hsig_try, hsig_some, hsig_none⟩ := ml_dsa_65_sig_try_from_refines_vcvio sig_bytes
    rw [hsig_try, bind_ok]
    cases osig with
    | none =>
      -- Signature rejected by Rust (bad length, bad hint, or ||z||_∞ ≥ γ₁ - β)
      dsimp only
      unfold MLDSA.Concrete.Shake.verifyInternalBytes
      rw [hpk_chk]
      cases hsd : MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray sig_bytes) with
      | none => rfl
      | some s =>
        rcases s with ⟨cTilde, z, h⟩
        have hge : MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta ≤ MLDSA.polyVecNorm z :=
          hsig_none.mp rfl cTilde z h hsd
        have hdec_f : decide (MLDSA.polyVecNorm z < MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta) = false :=
          decide_eq_false (by omega)
        simp [MLDSA.fipsVerify, hdec_f]
    | some sig =>
      -- Signature decoded: run verify_internal
      dsimp only
      obtain ⟨cTilde, z, h, hsd, hz_norm, hsig_vcvio⟩ := hsig_some sig rfl
      have hct_eq : arrayToBytes sig.c_tilde = cTilde := congrArg Prod.fst hsig_vcvio
      have hz_eq_v : toVcvioZ sig.z.inner = z := congrArg (fun p => p.2.1) hsig_vcvio
      have hh_eq_v : toVcvioHint sig.h = h := congrArg (fun p => p.2.2) hsig_vcvio
      -- Unfold VCVio verifyInternalBytes
      rw [MLDSA.Concrete.Shake.verifyInternalBytes_eq_fipsVerify _ _ _ _ _ hpk_chk hsd]
      unfold MLDSA.fipsVerify; dsimp only
      have hnorm_t : decide (MLDSA.polyVecNorm z < MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta) = true :=
        decide_eq_true hz_norm
      have hhw_t : decide ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hintWeight h ≤ MLDSA.mldsa65.omega) = true :=
        decide_eq_true (hintWeightVec_le_of_sigDecode _ cTilde z h hsd)
      simp only [hnorm_t, hhw_t, Bool.true_and, Bool.and_true]
      -- Now unfold Rust verify_internal and step through each operation
      unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.verify_internal
        module_lattice.maybe_box.MaybeBox_8.Insts.CoreOpsDerefDeref.deref
        Aeneas.Std.Mono.ha_as_slice lift
      rw [bind_ok, bind_ok, bind_ok]
      -- 1. mu = MuBuilder.internal tr [msg]
      obtain ⟨mu, hmu, hmu_eq⟩ := mu_builder_internal_refines_vcvio
        (Array.to_slice vk.precomputed_values.inner.tr) (Array.to_slice (Array.make 1#usize [msg]))
      rw [hmu, bind_ok]
      have hmu_vcvio : listU8ToByteArray mu.val =
          MLDSA.Concrete.vectorToByteArray ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashMessage
            ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashPublicKey pk.1 pk.2) (sliceToListByte msg)) := by
        rw [hmu_eq]
        have htr_sl : listU8ToByteArray (Array.to_slice vk.precomputed_values.inner.tr).val =
            listU8ToByteArray vk.precomputed_values.inner.tr.val := by simp [Array.to_slice, Slice.from_val]
        have hmp : (Array.to_slice (Array.make 1#usize [msg])).val.foldl
            (fun acc m => acc ++ listU8ToByteArray m.val) ByteArray.empty = ByteArray.mk (sliceToListByte msg).toArray := by
          simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val, List.foldl_cons, List.foldl_nil,
            ByteArray.empty_append, listU8ToByteArray, sliceToListByte]
          congr 1; congr 1; apply List.map_congr_left; intro x _
          exact u8ToVcvio_eq_toUInt8 x
        rw [htr_sl, hvk_tr, hmp]
        change VCVio.Algorithms.Keccak.shake256 _ 64 =
          MLDSA.Concrete.vectorToByteArray (MLDSA.Concrete.byteArrayToVector (VCVio.Algorithms.Keccak.shake256 _ 64) 0 64)
        set inp := MLDSA.Concrete.vectorToByteArray ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashPublicKey pk.1 pk.2) ++
              ByteArray.mk (sliceToListByte msg).toArray
        have hsh_sz : (VCVio.Algorithms.Keccak.shake256 inp 64).size = 64 :=
          VCVio.Algorithms.Keccak.shake256_size inp 64
        apply ByteArray.ext; apply _root_.Array.ext
        · simp [MLDSA.Concrete.vectorToByteArray, hsh_sz]
        · intro k h1 h2
          have hk : k < 64 := by simpa [MLDSA.Concrete.vectorToByteArray] using h2
          simp only [MLDSA.Concrete.vectorToByteArray, MLDSA.Concrete.byteArrayToVector, Vector.toArray_ofFn,
            _root_.Array.getElem_ofFn, Nat.zero_add, MLDSA.Concrete.getByteD]
          have hk' : k < (VCVio.Algorithms.Keccak.shake256 inp 64).data.size := by rw [ByteArray.size_data, hsh_sz]; exact hk
          change _ = ((VCVio.Algorithms.Keccak.shake256 inp 64).data[k]?).getD 0
          rw [_root_.Array.getElem?_eq_getElem hk']; rfl
      -- 2. raw_verify_mu
      unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.raw_verify_mu
        Aeneas.Std.Mono.ha_as_slice
        module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref
      rw [bind_ok]
      -- 2a. sample_in_ball
      have hct_arr : array48ToCommitHash sig.c_tilde = cTilde := by
        rw [← hct_eq]; apply Vector.ext; intro i hi
        unfold array48ToCommitHash arrayToBytes
        rw [Vector.getElem_ofFn]
        change u8ToVcvio _ = (sig.c_tilde.val.map u8ToByte).toArray[i]'(by simp [sig.c_tilde.property]; exact hi)
        rw [List.getElem_toArray, List.getElem_map]
        exact u8ToVcvio_eq_u8ToByte _
      have htau : ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU = 49#usize := by
        unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU; rfl
      obtain ⟨c, hc, hc_spec⟩ := sample_in_ball_refines_vcvio sig.c_tilde (hct_arr.symm ▸ h_sampleInBall cTilde z h hsd)
      rw [htau, hc, bind_ok, bind_ok]
      -- 2b. z_hat = Vector_1.ntt sig.z
      have hz_can : ∀ r : Fin 5, elemArrayCanonical (sig.z.inner.val[r.val]'(by rw [sig.z.inner.property]; exact r.isLt)) := by
        -- Every coefficient of decoded z is < q
        intro r j
        have := sig_z_canonical sig_bytes sig hsig_try r j
        exact this
      obtain ⟨z_hat, hz_hat, hz_hat_can, hz_hat_eq⟩ := ml_dsa_ntt_vector_1_spec sig.z.inner hz_can havx
      rw [hz_hat, bind_ok]
      -- 2c. c_hat = Polynomial.ntt c
      have hc_can : elemArrayCanonical c := fun j hj => (hc_spec ⟨j, hj⟩).1
      obtain ⟨c_hat, hc_hat, hc_hat_can, hc_hat_eq⟩ := ml_dsa_ntt_polynomial_spec c hc_can havx
      rw [hc_hat, bind_ok]
      -- 2d. raw_verify_mu_loop
      unfold module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default Aeneas.Std.Mono.range_into_iter
      have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
        unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
      have hdef6 : ∃ d : module_lattice.algebra.Vector_2, Aeneas.Std.Mono.ha_default = ok d :=
        ⟨Array.repeat 6#usize (Array.repeat 256#usize 0#u32), by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
      obtain ⟨d6, hd6⟩ := hdef6
      rw [hd6, bind_ok, bind_ok, bind_ok, h6]
      have hz_hat_v : ∀ (s : Fin 5) (j : Fin 256),
          elemArrayToCoeffs (z_hat.val[s.val]'(by rw [z_hat.property]; exact s.isLt)) j =
            (MLDSA.Concrete.ntt (z.get s)).coeffs.get j := fun s j => by
        rw [hz_hat_eq s j, ← hz_eq_v]
        apply congrArg (fun p => (MLDSA.Concrete.ntt p).coeffs.get j)
        apply Vector.ext; intro k hk
        have hk256 : k < 256 := hk
        refine Eq.trans (Vector.getElem_ofFn (f := elemArrayToCoeffs (sig.z.inner.val[s.val]'_)) hk256) ?_
        have h1 : (toVcvioZ sig.z.inner).get s = toVcvioPoly (sig.z.inner.val[s.val]'(by rw [sig.z.inner.property]; exact s.isLt)) :=
          Vector.get_ofFn _ _
        rw [h1]
        exact (Vector.getElem_ofFn hk256).symm
      have hc_hat_v : ∀ j : Fin 256,
          elemArrayToCoeffs c_hat j =
            (MLDSA.Concrete.ntt ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde)).coeffs.get j := fun j => by
        rw [hc_hat_eq j]
        apply congrArg (fun p => (MLDSA.Concrete.ntt p).coeffs.get j)
        apply Vector.ext; intro k hk
        have hk256 : k < 256 := hk
        refine Eq.trans (Vector.getElem_ofFn (f := elemArrayToCoeffs c) hk256) ?_
        have hck := (hc_spec ⟨k, hk256⟩).2
        rw [hct_arr] at hck; exact hck
      obtain ⟨w1p1, hw1p1, hw1p1_can, hw1p1_eq⟩ :=
        raw_verify_mu_loop_spec vk z_hat c_hat
          ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
          z ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) pk.2
          hvk_A hz_hat_can hz_hat_v hc_hat_can hc_hat_v hvk_t1_can hvk_t1_eq havx
          6 0#usize d6 (by decide) (fun _ h => by have : (0#usize).val = 0 := rfl; omega)
      rw [hw1p1, bind_ok]
      -- 2e. use_hint
      obtain ⟨w1p2, hw1p2, hw1p2_lt, hw1p2_eq⟩ := hint_use_hint_refines_vcvio sig.h w1p1 hw1p1_can
      rw [hw1p2, bind_ok]
      -- 2f. encode_w1
      obtain ⟨w1p_tilde, hw1p_tilde, hw1p_tilde_eq⟩ := encode_w1_refines_vcvio w1p2
      rw [hw1p_tilde, bind_ok]
      have hw1p_isW1 : isW1Vec65 w1p2 := fun i hi j hj => hw1p2_lt i hi j hj
      have hw1p_ba : listU8ToByteArray (Array.to_slice w1p_tilde).val =
          ByteArray.mk ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).w1Encode
            ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).useHintVec h
              (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
                MLDSA.Concrete.concreteNTTRingOps ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
                ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) z pk.2))).toArray := by
        have hw1_vec : vecToHigh65 w1p2 =
            (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).useHintVec h
              (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
                MLDSA.Concrete.concreteNTTRingOps ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
                ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) z pk.2) := by
          change toVcvioVec6 w1p2 = _
          rw [hw1p2_eq, hh_eq_v, hw1p1_eq]
          generalize MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
            MLDSA.Concrete.concreteNTTRingOps ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
            ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) z pk.2 = wA
          apply Vector.ext; intro i hi
          have h1 : (Vector.ofFn fun i : Fin MLDSA.mldsa65.k => MLDSA.Concrete.useHint MLDSA.mldsa65 (h.get i) (wA.get i))[i]'hi =
              MLDSA.Concrete.useHint MLDSA.mldsa65 (h.get ⟨i, hi⟩) (wA.get ⟨i, hi⟩) := Vector.getElem_ofFn hi
          rw [h1]
          unfold MLDSA.Primitives.useHintVec
          exact (Vector.getElem_zipWith hi).symm
        rw [← hw1_vec]
        have henc_w1 := hw1p_tilde_eq hw1p_isW1
        have hw1_sz := w1EncodeBytes_mldsa65_sz (vecToHigh65 w1p2)
        apply ByteArray.ext; apply _root_.Array.ext
        · simp only [listU8ToByteArray, Array.to_slice, Slice.from_val, List.size_toArray, List.length_map, w1p_tilde.property]
          change 768 = (MLDSA.Concrete.w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1p2)).data.toList.length
          rw [_root_.Array.length_toList, ByteArray.size_data, hw1_sz]
        · intro idx h1 h2
          have hidx : idx < 768 := by simpa [listU8ToByteArray, Array.to_slice, Slice.from_val, w1p_tilde.property] using h1
          have hb := henc_w1 idx hidx
          simp only [listU8ToByteArray, Array.to_slice, Slice.from_val, List.getElem_toArray, List.getElem_map]
          apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          change (u8ToVcvio (w1p_tilde.val[idx]'(by rw [w1p_tilde.property]; exact hidx))).toNat =
            ((MLDSA.Concrete.w1EncodeBytes MLDSA.mldsa65 (vecToHigh65 w1p2))[idx]'(by rw [hw1_sz]; exact hidx)).toNat
          rw [u8ToVcvio_eq_u8ToByte]
          exact hb
      -- 2g. SHAKE256(mu || w1p_tilde, 48)
      obtain ⟨ss0, hss0, hss0_inv⟩ := shake256_default_spec
      obtain ⟨ss1, hss1, hss1_inv⟩ := shake256_absorb_spec hss0_inv (Array.to_slice mu)
      obtain ⟨ss2, hss2, hss2_inv⟩ := shake256_absorb_spec hss1_inv (Array.to_slice w1p_tilde)
      obtain ⟨cp_tilde, ss3, hcp, hcp_eq⟩ := shake256_squeeze_new_48_spec hss2_inv
      rw [hss0, bind_ok, bind_ok, hss1, bind_ok, bind_ok, hss2, bind_ok, hcp, bind_ok_prod]
      -- 2h. ha_eq sig.c_tilde cp_tilde = decide (cTildeRecomputed = cTilde)
      have hcp_vcvio : array48ToCommitHash cp_tilde =
          (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashCommitment
            ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashMessage
              ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashPublicKey pk.1 pk.2) (sliceToListByte msg))
            ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).w1Encode
              ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).useHintVec h
                (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
                  MLDSA.Concrete.concreteNTTRingOps ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
                  ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) z pk.2))) := by
        apply Vector.ext; intro idx hidx
        have hmu_sl : ByteArray.empty ++ listU8ToByteArray (Array.to_slice mu).val = listU8ToByteArray mu.val := by
          apply ByteArray.ext; apply _root_.Array.ext <;> simp [listU8ToByteArray, Array.to_slice, Slice.from_val]
        rw [hmu_sl, hmu_vcvio, hw1p_ba] at hcp_eq
        set inp2 := MLDSA.Concrete.vectorToByteArray ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashMessage
              ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).hashPublicKey pk.1 pk.2) (sliceToListByte msg)) ++
            ByteArray.mk ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).w1Encode
              ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).useHintVec h
                (MLDSA.computeWApprox MLDSA.mldsa65 (MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65)
                  MLDSA.Concrete.concreteNTTRingOps ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).expandA pk.1)
                  ((MLDSA.Concrete.pureShake.primitives MLDSA.mldsa65).sampleInBall cTilde) z pk.2))).toArray
        have hsh_sz : (VCVio.Algorithms.Keccak.shake256 inp2 48).size = 48 := VCVio.Algorithms.Keccak.shake256_size inp2 48
        simp only [array48ToCommitHash, Vector.getElem_ofFn]
        change u8ToVcvio (cp_tilde.val[idx]'(by rw [cp_tilde.property]; exact hidx)) =
          (MLDSA.Concrete.byteArrayToVector (VCVio.Algorithms.Keccak.shake256 inp2 48) 0 48)[idx]
        have hcp_opt : ((listU8ToByteArray cp_tilde.val).data[idx]?).getD 0 =
            ((VCVio.Algorithms.Keccak.shake256 inp2 48).data[idx]?).getD 0 :=
          congrArg (fun b : ByteArray => (b.data[idx]?).getD 0) hcp_eq
        simp only [MLDSA.Concrete.byteArrayToVector, Vector.getElem_ofFn, Nat.zero_add, MLDSA.Concrete.getByteD]
        change u8ToVcvio (cp_tilde.val[idx]'(by rw [cp_tilde.property]; exact hidx)) =
          ((VCVio.Algorithms.Keccak.shake256 inp2 48).data[idx]?).getD 0
        rw [← hcp_opt]
        have hk1 : idx < (listU8ToByteArray cp_tilde.val).data.size := by simp [listU8ToByteArray, cp_tilde.property]; exact hidx
        rw [_root_.Array.getElem?_eq_getElem hk1, Option.getD_some]
        simp [listU8ToByteArray]
      rw [ha_eq_u8_arr]
      apply congrArg ok
      have hiff : sig.c_tilde = cp_tilde ↔ array48ToCommitHash cp_tilde = array48ToCommitHash sig.c_tilde := by
        constructor
        · intro heq; rw [heq]
        · intro heq; apply array_ext_val; apply List.ext_getElem (by rw [sig.c_tilde.property, cp_tilde.property])
          intro i h1 h2
          have hi48 : i < 48 := by rwa [sig.c_tilde.property] at h1
          have hv := congrArg (fun v : MLDSA.CommitHashBytes MLDSA.mldsa65 => v[i]'hi48) heq
          simp only [array48ToCommitHash, Vector.getElem_ofFn, u8ToVcvio] at hv
          apply UScalar.eq_of_val_eq
          have hnat := congrArg UInt8.toNat hv
          simp only [UInt8.toNat_ofBitVec] at hnat
          exact hnat.symm
      exact (decide_eq_decide.mpr hiff).trans (decide_eq_of_eq hcp_vcvio hct_arr)
  · -- Invalid public key length ≠ 1952
    have hvk_bad := ml_dsa_65_vk_try_from_bad_len pk_bytes hpk_len
    rw [hvk_bad.1, bind_ok]
    have hne : (sliceToByteArray pk_bytes).size ≠ MLDSA.mldsa65.publicKeyBytes := by
      rw [sliceToByteArray_size]; exact hpk_len
    rw [MLDSA.Concrete.Shake.verifyInternalBytes_eq_false_of_publicKey_size_ne _ _ _ _ _ hne]

/-- Corollary: `ml_dsa_65_verify_internal_bytes` never panics on any input
    (under `havx` and the two 4096-byte rejection-sampling stream-sufficiency predicates). -/
theorem ml_dsa_65_verify_internal_bytes_panic_free
    (pk_bytes msg sig_bytes : Slice Std.U8)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true)
    (h_expandA : ∀ rho t1,
      MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray pk_bytes) = some (rho, t1) →
      expandAWithin4096 rho)
    (h_sampleInBall : ∀ cTilde z h,
      MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray sig_bytes) = some (cTilde, z, h) →
      sampleInBallWithin4096 cTilde) :
    ∃ b : Bool, ml_dsa_65_verify_internal_bytes pk_bytes msg sig_bytes = ok b :=
  ⟨_, ml_dsa_65_verify_internal_bytes_refines_vcvio pk_bytes msg sig_bytes havx h_expandA h_sampleInBall⟩

/-- Corollary: if `ml_dsa_65_verify_internal_bytes` returns `ok b`, then `b` equals VCVio's
    `MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65`. -/
theorem ml_dsa_65_verify_internal_bytes_sound
    (pk_bytes msg sig_bytes : Slice Std.U8) (b : Bool)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true)
    (h_expandA : ∀ rho t1,
      MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray pk_bytes) = some (rho, t1) →
      expandAWithin4096 rho)
    (h_sampleInBall : ∀ cTilde z h,
      MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray sig_bytes) = some (cTilde, z, h) →
      sampleInBallWithin4096 cTilde)
    (h : ml_dsa_65_verify_internal_bytes pk_bytes msg sig_bytes = ok b) :
    MLDSA.Concrete.pureShake.verifyInternalBytes MLDSA.mldsa65
      (sliceToByteArray pk_bytes) (sliceToListByte msg) (sliceToByteArray sig_bytes) = b := by
  rw [ml_dsa_65_verify_internal_bytes_refines_vcvio pk_bytes msg sig_bytes havx h_expandA h_sampleInBall] at h
  simp only [ok.injEq] at h; exact h

end MlDsaExtracted.VerifyInternalSpec

