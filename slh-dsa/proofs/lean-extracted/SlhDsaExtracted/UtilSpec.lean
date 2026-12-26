import SlhDsaExtracted.HashSuiteSpec
import HashSig.SLHDSA.Position

set_option maxHeartbeats 800000
set_option linter.internalConstructors false

namespace SlhDsaExtracted.UtilSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.HashSuiteSpec
open SLHDSA SLHDSA.Concrete

/-! ## Local helpers -/

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type _} (x : α) (y : β) (z : γ) (f : α → β → γ → Result δ) :
    (do let (a, b, c) ← (ok (x, y, z) : Result (α × β × γ)); f a b c) = f x y z := by
  rw [bind_ok]; rfl

private theorem loop_step_done {α β : Type _} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type _} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem range_next_usize_lt (a b : Usize) (h : a.val < b.val) :
    Aeneas.Std.Mono.range_next_usize { start := a, «end» := b } =
      ok (some a, { start := ⟨BitVec.ofNat System.Platform.numBits (a.val + 1)⟩, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  rw [ite_eq_left (show a < b from h)]
  have hadd : (a + 1#usize : Result Usize) = ok ⟨BitVec.ofNat System.Platform.numBits (a.val + 1)⟩ := by
    change UScalar.add a 1#usize = ok _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
    have hcb : decide (a.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true := by
      simp only [decide_eq_true_eq]
      have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.hBounds
      have h1 : (1#usize).val = 1 := rfl
      omega
    rw [dite_eq_left hcb]; dsimp only
    congr 1; apply UScalar.eq_of_val_eq
    simp only [UScalar.ofNatCore_val_eq]
    have h1 : (1#usize).val = 1 := rfl
    have hlt_nb : a.val + 1 < 2 ^ System.Platform.numBits := by
      have hb : b.val < 2 ^ System.Platform.numBits := b.hBounds; omega
    change a.val + (1#usize).val = (BitVec.ofNat System.Platform.numBits (a.val + 1)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, h1]
  rw [hadd, bind_ok]

private theorem range_next_usize_ge (a b : Usize) (h : b.val ≤ a.val) :
    Aeneas.Std.Mono.range_next_usize { start := a, «end» := b } =
      ok (none, { start := a, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  rw [ite_eq_right (show ¬ (a < b) by change ¬ (a.val < b.val); omega)]

/-! ## Address serialization against VCVio `shakeAddress` -/

private theorem ok_inj {α : Type _} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  have h1 : Aeneas.Std.WP.spec (ok x : Result α) (fun v => v = x) := (Aeneas.Std.WP.spec_ok x).mpr rfl
  rw [h] at h1
  exact ((Aeneas.Std.WP.spec_ok y).mp h1).symm

private theorem u8_mk_toByte (n : Nat) :
    u8ToVcvio (⟨BitVec.ofNat 8 n⟩ : Std.U8) = UInt8.ofNat n := by
  rw [u8ToVcvio_eq_u8ToByte]
  unfold u8ToByte
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  simp [UInt8.ofNat]

private theorem natToBytesBE_4 (n : Nat) (_hn : n < 2 ^ 32) :
    VCVio.Algorithms.Encoding.natToBytesBE n 4 =
      [UInt8.ofNat (n / 16777216), UInt8.ofNat ((n / 65536) % 256),
       UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)] := by
  apply List.ext_getElem (by simp [VCVio.Algorithms.Encoding.natToBytesBE])
  intro i hi1 hi2
  have hi4 : i < 4 := by simpa [VCVio.Algorithms.Encoding.natToBytesBE] using hi1
  interval_cases i <;>
    (simp only [VCVio.Algorithms.Encoding.natToBytesBE, List.getElem_cons_zero, List.getElem_cons_succ];
     apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp [UInt8.ofNat])

private theorem natToBytesBE_8 (n : Nat) (_hn : n < 2 ^ 64) :
    VCVio.Algorithms.Encoding.natToBytesBE n 8 =
      [UInt8.ofNat (n / 72057594037927936), UInt8.ofNat ((n / 281474976710656) % 256),
       UInt8.ofNat ((n / 1099511627776) % 256), UInt8.ofNat ((n / 4294967296) % 256),
       UInt8.ofNat ((n / 16777216) % 256), UInt8.ofNat ((n / 65536) % 256),
       UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)] := by
  apply List.ext_getElem (by simp [VCVio.Algorithms.Encoding.natToBytesBE])
  intro i hi1 hi2
  have hi8 : i < 8 := by simpa [VCVio.Algorithms.Encoding.natToBytesBE] using hi1
  interval_cases i <;>
    (simp only [VCVio.Algorithms.Encoding.natToBytesBE, List.getElem_cons_zero, List.getElem_cons_succ];
     apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp [UInt8.ofNat])

private theorem natToBytesBE_12_of_lt64 (n : Nat) (hn : n < 2 ^ 64) :
    VCVio.Algorithms.Encoding.natToBytesBE n 12 =
      [0, 0, 0, 0] ++ VCVio.Algorithms.Encoding.natToBytesBE n 8 := by
  unfold VCVio.Algorithms.Encoding.natToBytesBE
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi12 : i < 12 := by simpa using hi1
  interval_cases i <;>
    (simp; first | done | (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp [UInt8.ofNat]; omega))

theorem u32ToBeBytes_map_eq (x : Std.U32) :
    (u32ToBeBytes x).map u8ToVcvio = Adrs.toBytesBE x.val 4 := by
  unfold u32ToBeBytes Adrs.toBytesBE toByte
  rw [natToBytesBE_4 x.val x.hBounds]
  simp [u8_mk_toByte]

theorem u64ToBeBytes_map_eq (x : Std.U64) :
    (u64ToBeBytes x).map u8ToVcvio = Adrs.toBytesBE x.val 8 := by
  unfold u64ToBeBytes Adrs.toBytesBE toByte
  rw [natToBytesBE_8 x.val x.hBounds]
  simp [u8_mk_toByte]

theorem treeToBeBytes_map_eq (x : Std.U64) :
    (u32ToBeBytes 0#u32 ++ u64ToBeBytes x).map u8ToVcvio = Adrs.toBytesBE x.val 12 := by
  rw [List.map_append, u32ToBeBytes_map_eq, u64ToBeBytes_map_eq]
  unfold Adrs.toBytesBE toByte
  rw [natToBytesBE_12_of_lt64 x.val x.hBounds]
  have h0 : VCVio.Algorithms.Encoding.natToBytesBE (0#u32).val 4 = [0, 0, 0, 0] := by decide
  rw [h0]

theorem adrs_fors_tree_refines_vcvio (a : slh_dsa.address.ForsTree) (v : Adrs)
    (hlayer : a.layer_adrs.val.val = v.layer)
    (htree_hi : a.tree_adrs_high.val = 0#u32)
    (htree_lo : a.tree_adrs_low.val.val = v.tree)
    (htype : a.type_const.val.val = v.type)
    (hkp : a.key_pair_adrs.val.val = v.word1)
    (hht : a.tree_height.val.val = v.word2)
    (hidx : a.tree_index.val.val = v.word3) :
    ∀ s, zerocopy.IntoBytes.as_bytes_1.default a = ok s →
      listU8ToByteArray s.val = shakeAddress v := by
  intro s hs
  unfold zerocopy.IntoBytes.as_bytes_1.default mkAdrsSlice at hs
  have hs' := ok_inj hs
  subst hs'
  unfold listU8ToByteArray shakeAddress Adrs.toBytes
  congr 1; congr 1
  simp only [Slice.from_val, List.append_assoc, List.map_append]
  rw [htree_hi]
  have htree := treeToBeBytes_map_eq a.tree_adrs_low.val
  rw [List.map_append] at htree
  rw [u32ToBeBytes_map_eq, ← List.append_assoc (List.map u8ToVcvio (u32ToBeBytes 0#u32)),
    htree, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq]
  rw [hlayer, htree_lo, htype, hkp, hht, hidx]

theorem adrs_fors_roots_refines_vcvio (a : slh_dsa.address.ForsRoots) (v : Adrs)
    (hlayer : a.layer_adrs.val.val = v.layer)
    (htree_hi : a.tree_adrs_high.val = 0#u32)
    (htree_lo : a.tree_adrs_low.val.val = v.tree)
    (htype : a.type_const.val.val = v.type)
    (hkp : a.key_pair_adrs.val.val = v.word1)
    (hpad : a.padding.val = 0#u64) (hw2 : v.word2 = 0) (hw3 : v.word3 = 0) :
    ∀ s, zerocopy.IntoBytes.as_bytes.default a = ok s →
      listU8ToByteArray s.val = shakeAddress v := by
  intro s hs
  unfold zerocopy.IntoBytes.as_bytes.default mkAdrsSlice at hs
  have hs' := ok_inj hs
  subst hs'
  unfold listU8ToByteArray shakeAddress Adrs.toBytes
  congr 1; congr 1
  simp only [Slice.from_val, List.append_assoc, List.map_append]
  rw [htree_hi, hpad]
  have htree := treeToBeBytes_map_eq a.tree_adrs_low.val
  rw [List.map_append] at htree
  have hp0 : (u64ToBeBytes 0#u64).map u8ToVcvio = Adrs.toBytesBE 0 4 ++ Adrs.toBytesBE 0 4 := by decide
  rw [u32ToBeBytes_map_eq, ← List.append_assoc (List.map u8ToVcvio (u32ToBeBytes 0#u32)),
    htree, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, hp0]
  rw [hlayer, htree_lo, htype, hkp, hw2, hw3]

theorem adrs_wots_pk_refines_vcvio (a : slh_dsa.address.WotsPk) (v : Adrs)
    (hlayer : a.layer_adrs.val.val = v.layer)
    (htree_hi : a.tree_adrs_high.val = 0#u32)
    (htree_lo : a.tree_adrs_low.val.val = v.tree)
    (htype : a.type_const.val.val = v.type)
    (hkp : a.key_pair_adrs.val.val = v.word1)
    (hpad : a.padding.val = 0#u64) (hw2 : v.word2 = 0) (hw3 : v.word3 = 0) :
    ∀ s, zerocopy.IntoBytes.as_bytes_2.default a = ok s →
      listU8ToByteArray s.val = shakeAddress v := by
  intro s hs
  unfold zerocopy.IntoBytes.as_bytes_2.default mkAdrsSlice at hs
  have hs' := ok_inj hs
  subst hs'
  unfold listU8ToByteArray shakeAddress Adrs.toBytes
  congr 1; congr 1
  simp only [Slice.from_val, List.append_assoc, List.map_append]
  rw [htree_hi, hpad]
  have htree := treeToBeBytes_map_eq a.tree_adrs_low.val
  rw [List.map_append] at htree
  have hp0 : (u64ToBeBytes 0#u64).map u8ToVcvio = Adrs.toBytesBE 0 4 ++ Adrs.toBytesBE 0 4 := by decide
  rw [u32ToBeBytes_map_eq, ← List.append_assoc (List.map u8ToVcvio (u32ToBeBytes 0#u32)),
    htree, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, hp0]
  rw [hlayer, htree_lo, htype, hkp, hw2, hw3]

theorem adrs_hash_tree_refines_vcvio (a : slh_dsa.address.HashTree) (v : Adrs)
    (hlayer : a.layer_adrs.val.val = v.layer)
    (htree_hi : a.tree_adrs_high.val = 0#u32)
    (htree_lo : a.tree_adrs_low.val.val = v.tree)
    (htype : a.type_const.val.val = v.type)
    (hpad : a.padding.val.val = v.word1)
    (hht : a.tree_height.val.val = v.word2)
    (hidx : a.tree_index.val.val = v.word3) :
    ∀ s, zerocopy.IntoBytes.as_bytes_3.default a = ok s →
      listU8ToByteArray s.val = shakeAddress v := by
  intro s hs
  unfold zerocopy.IntoBytes.as_bytes_3.default mkAdrsSlice at hs
  have hs' := ok_inj hs
  subst hs'
  unfold listU8ToByteArray shakeAddress Adrs.toBytes
  congr 1; congr 1
  simp only [Slice.from_val, List.append_assoc, List.map_append]
  rw [htree_hi]
  have htree := treeToBeBytes_map_eq a.tree_adrs_low.val
  rw [List.map_append] at htree
  rw [u32ToBeBytes_map_eq, ← List.append_assoc (List.map u8ToVcvio (u32ToBeBytes 0#u32)),
    htree, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq]
  rw [hlayer, htree_lo, htype, hpad, hht, hidx]

theorem adrs_wots_hash_refines_vcvio (a : slh_dsa.address.WotsHash) (v : Adrs)
    (hlayer : a.layer_adrs.val.val = v.layer)
    (htree_hi : a.tree_adrs_high.val = 0#u32)
    (htree_lo : a.tree_adrs_low.val.val = v.tree)
    (htype : a.type_const.val.val = v.type)
    (hkp : a.key_pair_adrs.val.val = v.word1)
    (hch : a.chain_adrs.val.val = v.word2)
    (hha : a.hash_adrs.val.val = v.word3) :
    ∀ s, zerocopy.IntoBytes.as_bytes_4.default a = ok s →
      listU8ToByteArray s.val = shakeAddress v := by
  intro s hs
  unfold zerocopy.IntoBytes.as_bytes_4.default mkAdrsSlice at hs
  have hs' := ok_inj hs
  subst hs'
  unfold listU8ToByteArray shakeAddress Adrs.toBytes
  congr 1; congr 1
  simp only [Slice.from_val, List.append_assoc, List.map_append]
  rw [htree_hi]
  have htree := treeToBeBytes_map_eq a.tree_adrs_low.val
  rw [List.map_append] at htree
  rw [u32ToBeBytes_map_eq, ← List.append_assoc (List.map u8ToVcvio (u32ToBeBytes 0#u32)),
    htree, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq, u32ToBeBytes_map_eq]
  rw [hlayer, htree_lo, htype, hkp, hch, hha]

/-! ## `split_digest` refinement against VCVio `SLHDSA.splitDigest` -/

private theorem bv_and_toNat {w : Nat} (x y : BitVec w) :
    (BitVec.and x y).toNat = x.toNat &&& y.toNat :=
  BitVec.toNat_and (x := x) (y := y)

private theorem nat_or_shl_eq_add (x y k : Nat) (hx : x < 2 ^ k) :
    (x ||| (y <<< k)) = x + y * 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hdiv : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have h1 := ih (x / 2) hdiv
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hsucc : Nat.testBit (x + y * 2 ^ (k + 1)) (i + 1) = Nat.testBit (x / 2 + y * 2 ^ k) i := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by omega)]
      rw [hsucc, ← h1, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_succ]
      simp [Nat.succ_sub_succ]

private theorem fromLEBytes_toNat_eq (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + acc * 256) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b bs ih =>
    simp only [BitVec.fromLEBytes, List.foldr_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, List.length_cons]
    have hlt_b : b.toNat < 2 ^ (8 * (bs.length + 1)) :=
      lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_bs : (BitVec.fromLEBytes bs).toNat * 256 < 2 ^ (8 * (bs.length + 1)) := by
      have h1 := (BitVec.fromLEBytes bs).isLt
      rw [Nat.mul_add, Nat.pow_add]; norm_num; omega
    have hmod_bs : (BitVec.fromLEBytes bs).toNat < 2 ^ (8 * (bs.length + 1)) := by omega
    rw [Nat.mod_eq_of_lt hlt_b, Nat.mod_eq_of_lt hmod_bs, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simpa using hlt_bs), ← Nat.shiftLeft_eq,
      nat_or_shl_eq_add b.toNat _ 8 b.isLt, ih]
    rfl

private theorem fromBEBytes_toNat_eq (l : List Std.U8) :
    (BitVec.fromBEBytes (l.map U8.bv)).toNat = toInt (l.map u8ToByte) := by
  unfold BitVec.fromBEBytes toInt
  rw [BitVec.toNat_cast, fromLEBytes_toNat_eq, List.foldr_reverse]
  have hfold : ∀ (xs : List Std.U8) (acc : Nat),
      xs.foldl (fun a b => b.bv.toNat + a * 256) acc =
      (xs.map u8ToByte).foldl (fun a b => a * 256 + b.toNat) acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons]
      have hx : (u8ToByte x).toNat = x.bv.toNat := by unfold u8ToByte; rfl
      rw [hx, Nat.add_comm (x.bv.toNat) (acc * 256)]
      exact ih _
  simpa [List.foldl_map] using hfold l 0

private theorem u64_from_be_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = toInt (a.val.map u8ToByte) := by
  unfold core.num.U64.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val

private theorem u32_from_be_bytes_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = toInt (a.val.map u8ToByte) := by
  unfold core.num.U32.from_be_bytes
  simpa [UScalar.val] using fromBEBytes_toNat_eq a.val

theorem split_digest_refines_vcvio (digest : Array Std.U8 30#usize) :
    ∃ md idx_tree idx_leaf,
      slh_dsa.util.split_digest digest = ok (md, idx_tree, idx_leaf) ∧
      let parts := splitDigest FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest)
      arrayToBytes md = parts.md ∧
      idx_tree.val = parts.idxTree.val ∧
      idx_leaf.val = parts.idxLeaf.val := by
  have h21 : typenum.uint.UInt_25.Insts.TypenumMarker_traitsUnsigned.USIZE = 21#usize := by
    unfold typenum.uint.UInt_25.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63u : typenum.uint.UInt_30.Insts.TypenumMarker_traitsUnsigned.USIZE = 63#usize := by
    unfold typenum.uint.UInt_30.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h63_32 : typenum.uint.UInt_30.Insts.TypenumMarker_traitsUnsigned.U32 = 63#u32 := by
    unfold typenum.uint.UInt_30.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  have h9u : typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE = 9#usize := by
    unfold typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h9_32 : typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U32 = 9#u32 := by
    unfold typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  -- Step 1: md = digest[0..21]
  obtain ⟨s_md, hs_md, hs_md_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range_to digest { «end» := 21#usize })
    (P := fun s => s.val = digest.val.take 21)
    (by
      unfold Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  have hmd_len : s_md.val.length = (21#usize).val := by rw [hs_md_val, List.length_take, digest.property]; decide
  set md : Array Std.U8 21#usize := Array.from s_md.val hmd_len
  have hfrom_md : hybrid_array.Array_11U8UInt_25UInt_26UInt_27UInt_3UInt_4UTermB1B0B1B0B1.from_slice s_md = ok md := by
    unfold hybrid_array.Array_11U8UInt_25UInt_26UInt_27UInt_3UInt_4UTermB1B0B1B0B1.from_slice
    rw [dite_eq_left hmd_len]
  -- Arithmetic constants
  have hsub54 : (63#usize - 9#usize : Result Usize) = ok 54#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 63#usize - 9#usize) (P := fun u => u.val = 54) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc7 : core.num.Usize.div_ceil 54#usize 8#usize = ok 7#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 54#usize 8#usize) (P := fun u => u.val = 7) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc2 : core.num.Usize.div_ceil 9#usize 8#usize = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 9#usize 8#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub1 : (8#usize - 7#usize : Result Usize) = ok 1#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 8#usize - 7#usize) (P := fun u => u.val = 1) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hadd28 : (21#usize + 7#usize : Result Usize) = ok 28#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 21#usize + 7#usize) (P := fun u => u.val = 28) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub2 : (4#usize - 2#usize : Result Usize) = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 4#usize - 2#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hadd30 : (28#usize + 2#usize : Result Usize) = ok 30#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 28#usize + 2#usize) (P := fun u => u.val = 30) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hsub54_32 : (63#u32 - 9#u32 : Result U32) = ok 54#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 63#u32 - 9#u32) (P := fun u => u.val = 54) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  -- Step 2: idx_tree_bytes[1..8] := digest[21..28]
  set tree0 : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8
  obtain ⟨⟨s1, back1⟩, hs1, hs1_len, hback1⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_mut_range_from tree0 { start := 1#usize })
    (P := fun q => q.1.val.length = 7 ∧ ∀ x : Slice Std.U8, x.val.length = 7 → (q.2 x).val = 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen8 : (wb x).val.length = (8#usize).val := by
        rw [hw]; simp [List.length_setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen8]
      simp [Array.from_val, hw, List.setSlice!, tree0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s2, hs2, hs2_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range digest { start := 21#usize, «end» := 28#usize })
    (P := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s3, hs3, hs3_val⟩ := of_wp
    (e := Aeneas.Std.Mono.slice_copy_from_slice s1 s2)
    (P := fun s => s.val = (digest.val.drop 21).take 7)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs2_len : s2.length = 7 := by simp [Slice.length, hs2_val, digest.property]
      have hs1_l : s1.length = 7 := by simp [Slice.length, hs1_len]
      step as ⟨u, hu⟩; simp [hu, hs2_val])
  -- Step 3: idx_leaf_bytes[2..4] := digest[28..30]
  set leaf0 : Array Std.U8 4#usize := Array.repeat 4#usize 0#u8
  obtain ⟨⟨s4, back2⟩, hs4, hs4_len, hback2⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_mut_range_from leaf0 { start := 2#usize })
    (P := fun q => q.1.val.length = 2 ∧ ∀ x : Slice Std.U8, x.val.length = 2 → (q.2 x).val = 0#u8 :: 0#u8 :: x.val)
    (by
      unfold Aeneas.Std.Mono.array_index_mut_range_from Aeneas.Std.Mono.slice_index_mut_range_from Array.to_slice_mut
      step as ⟨sub, wb, hsub, hsub_len, hwb⟩
      refine ⟨by simpa using hsub_len, fun x hx => ?_⟩
      have hw := hwb x
      have hlen4 : (wb x).val.length = (4#usize).val := by
        rw [hw]; simp [List.length_setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, Array.from_val]
      unfold Array.from_slice; rw [dite_eq_left hlen4]
      simp [Array.from_val, hw, List.setSlice!, leaf0, Array.to_slice, Slice.from_val, Array.repeat, hx])
  obtain ⟨s5, hs5, hs5_val⟩ := of_wp
    (e := Aeneas.Std.Mono.array_index_range digest { start := 28#usize, «end» := 30#usize })
    (P := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range
      step as ⟨u, hu⟩; simp [hu, List.slice, Array.to_slice, Slice.from_val])
  obtain ⟨s6, hs6, hs6_val⟩ := of_wp
    (e := Aeneas.Std.Mono.slice_copy_from_slice s4 s5)
    (P := fun s => s.val = (digest.val.drop 28).take 2)
    (by
      unfold Aeneas.Std.Mono.slice_copy_from_slice
      have hs5_len : s5.length = 2 := by simp [Slice.length, hs5_val, digest.property]
      have hs4_l : s4.length = 2 := by simp [Slice.length, hs4_len]
      step as ⟨u, hu⟩; simp [hu, hs5_val])
  -- Masks
  have hshl54 : core.num.U64.checked_shl 1#u64 54#u32 = some (18014398509481984#u64) := by decide
  have hmask : core.num.U64.wrapping_sub (core.option.Option.unwrap_or (some 18014398509481984#u64) 0#u64) 1#u64 =
      18014398509481983#u64 := by decide
  have hshl9 : (1#u32 <<< 9#usize : Result U32) = ok 512#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 1#u32 <<< 9#usize) (P := fun u => u.val = 512)
      (by step as ⟨u, hu, _⟩; rw [hu]; simp [U32.size, U32.numBits])
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hmask9 : (512#u32 - 1#u32 : Result U32) = ok 511#u32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 512#u32 - 1#u32) (P := fun u => u.val = 511) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  set idx_tree_bytes1 := back1 s3
  set idx_leaf_bytes1 := back2 s6
  set idx_tree : U64 := core.num.U64.from_be_bytes idx_tree_bytes1 &&& 18014398509481983#u64
  set idx_leaf : U32 := core.num.U32.from_be_bytes idx_leaf_bytes1 &&& 511#u32
  refine ⟨md, idx_tree, idx_leaf, ?_, ?_, ?_, ?_⟩
  · unfold slh_dsa.util.split_digest
    rw [h21, h63u, h63_32, h9u, h9_32]
    rw [hs_md, bind_ok, hfrom_md, bind_ok, hsub54, bind_ok, hdc7, bind_ok, hdc2, bind_ok]
    rw [hsub1, bind_ok, hs1, bind_ok_pair, hadd28, bind_ok, hs2, bind_ok, hs3, bind_ok]
    rw [hsub2, bind_ok, hs4, bind_ok_pair, hadd30, bind_ok, hs5, bind_ok, hs6, bind_ok]
    rw [hsub54_32, bind_ok, hshl54]
    unfold lift; rw [bind_ok, bind_ok, hmask, bind_ok, bind_ok, bind_ok, bind_ok]
    rw [hshl9, bind_ok, hmask9, bind_ok, bind_ok]
  · -- arrayToBytes md = parts.md
    apply Vector.ext; intro i hi
    have h1 := (splitDigest_md_toList FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest))
    have hmd_list : (arrayToBytes md).toList = (splitDigest FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest)).md.toList := by
      rw [h1]
      simp [md, arrayToBytes, Array.from_val, hs_md_val, List.map_take]
      rfl
    have := congrArg (fun l => l[i]?) hmd_list
    rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem?_eq_getElem (by simp; exact hi)] at this
    have h2 := Option.some.inj this
    simp only [Vector.getElem_toList] at h2; exact h2
  · -- idx_tree.val = parts.idxTree.val
    have hs3_len : s3.val.length = 7 := by rw [hs3_val, List.length_take, List.length_drop, digest.property]; decide
    have htb : idx_tree_bytes1.val = 0#u8 :: (digest.val.drop 21).take 7 := by
      rw [hback1 s3 hs3_len, hs3_val]
    have hbe := u64_from_be_bytes_val idx_tree_bytes1
    rw [htb, List.map_cons] at hbe
    have htoInt0 : toInt (u8ToByte 0#u8 :: List.map u8ToByte ((digest.val.drop 21).take 7)) =
        toInt (List.map u8ToByte ((digest.val.drop 21).take 7)) := by
      unfold toInt; simp [u8ToByte]
    rw [htoInt0] at hbe
    have hand : idx_tree.val = (core.num.U64.from_be_bytes idx_tree_bytes1).val % 2 ^ 54 := by
      change (BitVec.and (core.num.U64.from_be_bytes idx_tree_bytes1).bv (18014398509481983#u64).bv).toNat = _
      rw [bv_and_toNat, show (18014398509481983#u64).bv.toNat = 2 ^ 54 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 54
    rw [hand, hbe]
    dsimp only [splitDigest]
    have hdt := digestTreeBytes_toList FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest)
    rw [hdt]
    have hmap : List.map u8ToByte ((digest.val.drop 21).take 7) =
        ((arrayToBytes digest).toList.drop 21).take 7 := by
      simp [arrayToBytes, List.map_take, List.map_drop]
    rw [hmap]; rfl
  · -- idx_leaf.val = parts.idxLeaf.val
    have hs6_len : s6.val.length = 2 := by rw [hs6_val, List.length_take, List.length_drop, digest.property]; decide
    have hlb : idx_leaf_bytes1.val = 0#u8 :: 0#u8 :: (digest.val.drop 28).take 2 := by
      rw [hback2 s6 hs6_len, hs6_val]
    have hbe := u32_from_be_bytes_val idx_leaf_bytes1
    rw [hlb, List.map_cons, List.map_cons] at hbe
    have htoInt0 : toInt (u8ToByte 0#u8 :: u8ToByte 0#u8 :: List.map u8ToByte ((digest.val.drop 28).take 2)) =
        toInt (List.map u8ToByte ((digest.val.drop 28).take 2)) := by
      unfold toInt; simp [u8ToByte]
    rw [htoInt0] at hbe
    have hand : idx_leaf.val = (core.num.U32.from_be_bytes idx_leaf_bytes1).val % 2 ^ 9 := by
      change (BitVec.and (core.num.U32.from_be_bytes idx_leaf_bytes1).bv (511#u32).bv).toNat = _
      rw [bv_and_toNat, show (511#u32).bv.toNat = 2 ^ 9 - 1 from by decide]
      exact Nat.and_two_pow_sub_one_eq_mod _ 9
    rw [hand, hbe]
    dsimp only [splitDigest]
    have hdl := digestLeafBytes_toList FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest)
    rw [hdl]
    have hmap : List.map u8ToByte ((digest.val.drop 28).take 2) =
        ((arrayToBytes digest).toList.drop 28).take 2 := by
      simp [arrayToBytes, List.map_take, List.map_drop]
    rw [hmap]; rfl

/-! ## `base_2b`, `base_2b_1`, `base_2b_2` refinement against VCVio `SLHDSA.base2b` -/

private theorem mod_pow2_mul_add (t b_bits byte : Nat) :
    ((t % 2 ^ b_bits) * 256 + byte) % 2 ^ (b_bits + 8) = (t * 256 + byte) % 2 ^ (b_bits + 8) := by
  have hpow : 2 ^ (b_bits + 8) = 2 ^ b_bits * 256 := by rw [Nat.pow_add]
  rw [hpow, Nat.add_mod, Nat.mul_mod_mul_right, Nat.mod_mod, ← Nat.mul_mod_mul_right, ← Nat.add_mod]

private theorem mod_pow2_div_mod (t bits2 b : Nat) :
    ((t % 2 ^ (bits2 + b)) / 2 ^ bits2) % 2 ^ b = (t / 2 ^ bits2) % 2 ^ b := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem mod_pow2_mod (t bits2 b : Nat) :
    (t % 2 ^ (bits2 + b)) % 2 ^ bits2 = t % 2 ^ bits2 := by
  rw [Nat.pow_add, Nat.mod_mul_right_mod]

private theorem u8ToByte_toNat (x : Std.U8) : (u8ToByte x).toNat = x.val := by
  unfold u8ToByte; simp [UInt8.toNat]

/-- Generic inner fill loop lemma for `base_2b` (b = 12 or b = 4). -/
private theorem base2bFill_spec (x : Slice Std.U8) (b : Nat) (hb : b ≤ 12)
    (bits i total : Usize) (tv : Nat)
    (hbits_lt : bits.val < 8)
    (hi_le : i.val ≤ x.val.length)
    (htot : total.val = tv % 2 ^ bits.val)
    (hrem : (b - bits.val + 7) / 8 ≤ x.val.length - i.val) :
    ∃ (bits1 i1 total1 : Usize),
      let r := base2bFill b ((x.val.map u8ToByte).drop i.val) tv bits.val
      bits1.val = r.2.2 ∧
      bits1.val ≥ b ∧
      bits1.val < b + 8 ∧
      i1.val ≤ x.val.length ∧
      r.1 = (x.val.map u8ToByte).drop i1.val ∧
      total1.val = r.2.1 % 2 ^ bits1.val ∧
      (b = 12 → slh_dsa.util.base_2b_loop0_loop0 x bits i total = ok (bits1, i1, total1)) ∧
      (b = 4 → slh_dsa.util.base_2b_1_loop0_loop0 x bits i total = ok (bits1, i1, total1) ∧
               slh_dsa.util.base_2b_2_loop0_loop0 x bits i total = ok (bits1, i1, total1)) := by
  have hlt32 : ∀ n, n < 2 ^ 28 → n < 2 ^ System.Platform.numBits := fun n hn => by
    rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega
  have hstep : ∀ (bits' i' total' : Usize) (tv' : Nat)
      (hblt : bits'.val < b) (hilt : i'.val < x.val.length),
      total'.val = tv' % 2 ^ bits'.val →
      ∃ (bits'' i'' total'' : Usize),
        bits''.val = bits'.val + 8 ∧
        i''.val = i'.val + 1 ∧
        total''.val = (tv' * 256 + (u8ToByte (x.val[i'.val]'hilt)).toNat) % 2 ^ (bits'.val + 8) ∧
        (b = 12 → slh_dsa.util.base_2b_loop0_loop0.body x bits' i' total' = ok (cont (bits'', i'', total''))) ∧
        (b = 4 → slh_dsa.util.base_2b_1_loop0_loop0.body x bits' i' total' = ok (cont (bits'', i'', total'')) ∧
                 slh_dsa.util.base_2b_2_loop0_loop0.body x bits' i' total' = ok (cont (bits'', i'', total''))) := by
    intro bits' i' total' tv' hblt hilt htot'
    have ht_lt : total'.val < 2 ^ bits'.val := by rw [htot']; exact Nat.mod_lt _ (by positivity)
    have hpow_le : 2 ^ bits'.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨sh, hsh, hsh_val⟩ := of_wp (e := total' <<< 8#i32)
      (P := fun u => u.val = total'.val * 256)
      (by
        step as ⟨u, hu, _⟩
        · rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> decide
        · rw [hu, Nat.shiftLeft_eq]
          have husz : Usize.size = 2 ^ System.Platform.numBits := by simp [Usize.size, Usize.numBits]
          have hlt_sz : total'.val * 2 ^ 8 < Usize.size := by rw [husz]; exact hlt32 _ (by omega)
          rw [Nat.mod_eq_of_lt hlt_sz]; ring)
    obtain ⟨bx, hbx, hbx_eq⟩ := of_wp (e := Slice.index_usize x i')
      (P := fun u => u = x.val[i'.val]'hilt) (by step; assumption)
    set b_us : Usize := UScalar.cast .Usize bx
    have hbx_lt : bx.val < 256 := bx.hBounds
    have hb_us_val : b_us.val = bx.val := by
      simp only [b_us, UScalar.cast_val_eq]
      have : bx.val < 2 ^ System.Platform.numBits := hlt32 _ (by omega)
      exact Nat.mod_eq_of_lt this
    obtain ⟨tot1, htot1, htot1_val⟩ := of_wp (e := sh + b_us)
      (P := fun u => u.val = total'.val * 256 + bx.val)
      (by
        have : sh.val + b_us.val < 2 ^ System.Platform.numBits := hlt32 _ (by omega)
        step; omega)
    obtain ⟨bits1, hbits1, hbits1_val⟩ := of_wp (e := bits' + 8#usize)
      (P := fun u => u.val = bits'.val + 8)
      (by have : bits'.val + 8 < 2 ^ System.Platform.numBits := hlt32 _ (by omega); step; omega)
    obtain ⟨i1, hi1, hi1_val⟩ := of_wp (e := i' + 1#usize)
      (P := fun u => u.val = i'.val + 1)
      (by have := x.property; step; omega)
    refine ⟨bits1, i1, tot1, hbits1_val, hi1_val, ?_, ?_, ?_⟩
    · rw [htot1_val, hbx_eq, u8ToByte_toNat, htot']
      have hlt_pow : (tv' % 2 ^ bits'.val) * 256 + (x.val[i'.val]'hilt).val < 2 ^ (bits'.val + 8) := by
        have h1 : tv' % 2 ^ bits'.val < 2 ^ bits'.val := Nat.mod_lt _ (by positivity)
        have h2 : (x.val[i'.val]'hilt).val < 256 := (x.val[i'.val]'hilt).hBounds
        rw [Nat.pow_add]; norm_num; omega
      rw [← Nat.mod_eq_of_lt hlt_pow]
      exact mod_pow2_mul_add tv' bits'.val _
    · intro hb12; subst hb12
      unfold slh_dsa.util.base_2b_loop0_loop0.body
      have h12 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 12#usize := by
        unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
      rw [h12, ite_eq_left (show bits' < 12#usize from hblt)]
      rw [hsh, bind_ok, hbx, bind_ok]; unfold lift; rw [bind_ok, htot1, bind_ok, hbits1, bind_ok, hi1, bind_ok]
    · intro hb4; subst hb4
      have h4 : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
        unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
      constructor
      · unfold slh_dsa.util.base_2b_1_loop0_loop0.body
        rw [h4, ite_eq_left (show bits' < 4#usize from hblt)]
        rw [hsh, bind_ok, hbx, bind_ok]; unfold lift; rw [bind_ok, htot1, bind_ok, hbits1, bind_ok, hi1, bind_ok]
      · unfold slh_dsa.util.base_2b_2_loop0_loop0.body
        rw [h4, ite_eq_left (show bits' < 4#usize from hblt)]
        rw [hsh, bind_ok, hbx, bind_ok]; unfold lift; rw [bind_ok, htot1, bind_ok, hbits1, bind_ok, hi1, bind_ok]
  have hdone : ∀ (bits' i' total' : Usize), b ≤ bits'.val →
      (b = 12 → slh_dsa.util.base_2b_loop0_loop0 x bits' i' total' = ok (bits', i', total')) ∧
      (b = 4 → slh_dsa.util.base_2b_1_loop0_loop0 x bits' i' total' = ok (bits', i', total') ∧
               slh_dsa.util.base_2b_2_loop0_loop0 x bits' i' total' = ok (bits', i', total')) := by
    intro bits' i' total' hge
    constructor
    · intro hb12; subst hb12
      unfold slh_dsa.util.base_2b_loop0_loop0
      apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_loop0_loop0.body
      have h12 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 12#usize := by
        unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
      rw [h12, ite_eq_right (show ¬ (bits' < 12#usize) by change ¬ (bits'.val < 12); omega)]
    · intro hb4; subst hb4
      have h4 : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
        unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
      constructor
      · unfold slh_dsa.util.base_2b_1_loop0_loop0
        apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_1_loop0_loop0.body
        rw [h4, ite_eq_right (show ¬ (bits' < 4#usize) by change ¬ (bits'.val < 4); omega)]
      · unfold slh_dsa.util.base_2b_2_loop0_loop0
        apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_2_loop0_loop0.body
        rw [h4, ite_eq_right (show ¬ (bits' < 4#usize) by change ¬ (bits'.val < 4); omega)]
  by_cases h1 : b ≤ bits.val
  · refine ⟨bits, i, total, ?_, h1, by omega, hi_le, ?_, ?_, (hdone bits i total h1).1, (hdone bits i total h1).2⟩
    · cases hdrop : (x.val.map u8ToByte).drop i.val <;> simp [base2bFill, h1]
    · cases hdrop : (x.val.map u8ToByte).drop i.val <;> simp [base2bFill, h1]
    · cases hdrop : (x.val.map u8ToByte).drop i.val <;> simp [base2bFill, h1, htot]
  · have hilt1 : i.val < x.val.length := by omega
    obtain ⟨b1, i1, t1, hb1, hi1, ht1, hs1_12, hs1_4⟩ := hstep bits i total tv (by omega) hilt1 htot
    have hdrop1 : (x.val.map u8ToByte).drop i.val =
        u8ToByte (x.val[i.val]'hilt1) :: (x.val.map u8ToByte).drop i1.val := by
      have h := List.drop_eq_getElem_cons (by simp [hilt1] : i.val < (x.val.map u8ToByte).length)
      rw [List.getElem_map] at h; rw [hi1]; exact h
    set tv1 := tv * 256 + (u8ToByte (x.val[i.val]'hilt1)).toNat
    have hfill1 : base2bFill b ((x.val.map u8ToByte).drop i.val) tv bits.val =
        base2bFill b ((x.val.map u8ToByte).drop i1.val) tv1 b1.val := by
      conv_lhs => rw [hdrop1]; unfold base2bFill; rw [ite_eq_right h1, ← hb1]
    by_cases h2 : b ≤ b1.val
    · refine ⟨b1, i1, t1, ?_, h2, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hfill1]; cases hdrop : (x.val.map u8ToByte).drop i1.val <;> simp [base2bFill, h2]
      · rw [hfill1]; cases hdrop : (x.val.map u8ToByte).drop i1.val <;> simp [base2bFill, h2]
      · rw [hfill1]; cases hdrop : (x.val.map u8ToByte).drop i1.val
        · simp only [base2bFill]; rw [ht1, hb1]
        · simp only [base2bFill]; rw [ite_eq_left h2, ht1, hb1]
      · intro hb12; unfold slh_dsa.util.base_2b_loop0_loop0
        exact loop_step_cont (hs1_12 hb12) ((hdone b1 i1 t1 h2).1 hb12)
      · intro hb4; constructor
        · unfold slh_dsa.util.base_2b_1_loop0_loop0
          exact loop_step_cont (hs1_4 hb4).1 ((hdone b1 i1 t1 h2).2 hb4).1
        · unfold slh_dsa.util.base_2b_2_loop0_loop0
          exact loop_step_cont (hs1_4 hb4).2 ((hdone b1 i1 t1 h2).2 hb4).2
    · have hilt2 : i1.val < x.val.length := by omega
      obtain ⟨b2, i2, t2, hb2, hi2, ht2, hs2_12, hs2_4⟩ := hstep b1 i1 t1 tv1 (by omega) hilt2 (by rw [hb1]; exact ht1)
      have hdrop2 : (x.val.map u8ToByte).drop i1.val =
          u8ToByte (x.val[i1.val]'hilt2) :: (x.val.map u8ToByte).drop i2.val := by
        have h := List.drop_eq_getElem_cons (by simp [hilt2] : i1.val < (x.val.map u8ToByte).length)
        rw [List.getElem_map] at h; rw [hi2]; exact h
      set tv2 := tv1 * 256 + (u8ToByte (x.val[i1.val]'hilt2)).toNat
      have hge2 : b ≤ b2.val := by omega
      have hfill2 : base2bFill b ((x.val.map u8ToByte).drop i.val) tv bits.val =
          base2bFill b ((x.val.map u8ToByte).drop i2.val) tv2 b2.val := by
        rw [hfill1]; conv_lhs => rw [hdrop2]; unfold base2bFill; rw [ite_eq_right h2, ← hb2]
      refine ⟨b2, i2, t2, ?_, hge2, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hfill2]; cases hdrop : (x.val.map u8ToByte).drop i2.val <;> simp [base2bFill, hge2]
      · rw [hfill2]; cases hdrop : (x.val.map u8ToByte).drop i2.val <;> simp [base2bFill, hge2]
      · rw [hfill2]; cases hdrop : (x.val.map u8ToByte).drop i2.val
        · simp only [base2bFill]; rw [ht2, hb2]
        · simp only [base2bFill]; rw [ite_eq_left hge2, ht2, hb2]
      · intro hb12; unfold slh_dsa.util.base_2b_loop0_loop0
        exact loop_step_cont (hs1_12 hb12) (loop_step_cont (hs2_12 hb12) ((hdone b2 i2 t2 hge2).1 hb12))
      · intro hb4; constructor
        · unfold slh_dsa.util.base_2b_1_loop0_loop0
          exact loop_step_cont (hs1_4 hb4).1 (loop_step_cont (hs2_4 hb4).1 ((hdone b2 i2 t2 hge2).2 hb4).1)
        · unfold slh_dsa.util.base_2b_2_loop0_loop0
          exact loop_step_cont (hs1_4 hb4).2 (loop_step_cont (hs2_4 hb4).2 ((hdone b2 i2 t2 hge2).2 hb4).2)

private theorem base2b_extract_bind {α : Type} (b : Nat) (b_us : Usize) (b_u8 : U8)
    (hb : b = 12 ∨ b = 4) (hb_us : b_us.val = b) (hb_u8 : b_u8.val = b)
    (bits1 total1 : Usize) (tv1 : Nat)
    (hge : b ≤ bits1.val) (hlt : bits1.val < b + 8)
    (htot : total1.val = tv1 % 2 ^ bits1.val)
    (k : Usize → Usize → U16 → Result α) :
    ∃ (bits2 total2 : Usize) (out16 : U16),
      bits2.val = bits1.val - b ∧
      bits2.val < 8 ∧
      out16.val = (tv1 >>> (bits1.val - b)) % 2 ^ b ∧
      total2.val = tv1 % 2 ^ bits2.val ∧
      (do
        let bits2' ← bits1 - b_us
        let i2 ← total1 >>> bits2'
        let i3 ← 1#usize <<< b_u8
        let i4 ← i3 - 1#usize
        let out ← lift (i2 &&& i4)
        let i5 ← 1#usize <<< bits2'
        let i6 ← i5 - 1#usize
        let total2' ← lift (total1 &&& i6)
        let r ← Usize.Insts.CoreConvertTryIntoU16.try_into out
        let i7 ← Aeneas.Std.Mono.result_expect r (toStr "B is less than 16")
        k bits2' total2' i7) = k bits2 total2 out16 := by
  have hnb : 2 ^ System.Platform.numBits ≥ 2 ^ 32 := by
    rcases System.Platform.numBits_eq with hnb | hnb
    · rw [hnb]
    · rw [hnb]; decide
  obtain ⟨bits2, hbits2, hbits2_val⟩ := of_wp (e := bits1 - b_us)
    (P := fun u => u.val = bits1.val - b) (by step; omega)
  obtain ⟨i2, hi2, hi2_val⟩ := of_wp (e := total1 >>> bits2)
    (P := fun u => u.val = total1.val / 2 ^ bits2.val)
    (by
      step as ⟨u, hu, _⟩
      · rcases System.Platform.numBits_eq with hnb' | hnb' <;> rw [hnb'] <;> omega
      · rw [hu, Nat.shiftRight_eq_div_pow])
  obtain ⟨i3, hi3, hi3_val⟩ := of_wp (e := 1#usize <<< b_u8)
    (P := fun u => u.val = 2 ^ b)
    (by
      have hb_lt : b_u8.val < System.Platform.numBits := by
        rw [hb_u8]; rcases hb with rfl | rfl <;> (rcases System.Platform.numBits_eq with hnb' | hnb' <;> rw [hnb'] <;> decide)
      step as ⟨u, hu, _⟩
      have husz : Usize.size = 2 ^ System.Platform.numBits := by simp [Usize.size, Usize.numBits]
      rw [hu, hb_u8, Nat.shiftLeft_eq, Nat.one_mul, husz]
      exact Nat.mod_eq_of_lt (by rcases hb with rfl | rfl <;> omega))
  obtain ⟨i4, hi4, hi4_val⟩ := of_wp (e := i3 - 1#usize)
    (P := fun u => u.val = 2 ^ b - 1)
    (by have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega); step; omega)
  set out : Usize := i2 &&& i4
  have hout_val : out.val = (tv1 >>> (bits1.val - b)) % 2 ^ b := by
    change (BitVec.and i2.bv i4.bv).toNat = _
    rw [bv_and_toNat, show i4.bv.toNat = 2 ^ b - 1 from hi4_val, Nat.and_two_pow_sub_one_eq_mod,
      show i2.bv.toNat = total1.val / 2 ^ bits2.val from hi2_val, htot, hbits2_val]
    have hsplit : bits1.val = (bits1.val - b) + b := by omega
    rw [hsplit]
    have hsub : (bits1.val - b) + b - b = bits1.val - b := by omega
    rw [hsub, mod_pow2_div_mod, Nat.shiftRight_eq_div_pow]
  obtain ⟨i5, hi5, hi5_val⟩ := of_wp (e := 1#usize <<< bits2)
    (P := fun u => u.val = 2 ^ bits2.val)
    (by
      have hlt8 : bits2.val < 8 := by omega
      have hpow : 2 ^ bits2.val < 2 ^ System.Platform.numBits := by
        have : 2 ^ bits2.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); omega
      step as ⟨u, hu, _⟩
      · rcases System.Platform.numBits_eq with hnb' | hnb' <;> rw [hnb'] <;> omega
      · have husz : Usize.size = 2 ^ System.Platform.numBits := by simp [Usize.size, Usize.numBits]
        rw [hu, Nat.shiftLeft_eq, Nat.one_mul, husz, Nat.mod_eq_of_lt hpow])
  obtain ⟨i6, hi6, hi6_val⟩ := of_wp (e := i5 - 1#usize)
    (P := fun u => u.val = 2 ^ bits2.val - 1)
    (by have : 1 ≤ 2 ^ bits2.val := Nat.one_le_pow _ _ (by omega); step; omega)
  set total2 : Usize := total1 &&& i6
  have htot2_val : total2.val = tv1 % 2 ^ bits2.val := by
    change (BitVec.and total1.bv i6.bv).toNat = _
    rw [bv_and_toNat, show i6.bv.toNat = 2 ^ bits2.val - 1 from hi6_val, Nat.and_two_pow_sub_one_eq_mod,
      show total1.bv.toNat = total1.val from rfl, htot,
      show bits1.val = bits2.val + b by omega, mod_pow2_mod]
  have hout_lt65536 : out.val < 65536 := by
    rw [hout_val]; have : (tv1 >>> (bits1.val - b)) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
    rcases hb with rfl | rfl <;> omega
  have hout_le : out.val ≤ UScalar.max .U16 := by scalar_tac
  set out16 : U16 := ⟨BitVec.ofNat 16 out.val⟩
  have hout16_val : out16.val = (tv1 >>> (bits1.val - b)) % 2 ^ b := by
    change (BitVec.ofNat 16 out.val).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt65536, hout_val]
  refine ⟨bits2, total2, out16, hbits2_val, by omega, hout16_val, htot2_val, ?_⟩
  rw [hbits2, bind_ok, hi2, bind_ok, hi3, bind_ok, hi4, bind_ok]
  unfold lift; rw [bind_ok, hi5, bind_ok, hi6, bind_ok, bind_ok]
  unfold Usize.Insts.CoreConvertTryIntoU16.try_into
  rw [ite_eq_left hout_le, bind_ok]
  unfold Aeneas.Std.Mono.result_expect; rw [bind_ok]

private theorem base2bFill_conserves (b : Nat) (l : List SLHDSA.Byte) (t bs : Nat) :
    (base2bFill b l t bs).1.length * 8 + (base2bFill b l t bs).2.2 = l.length * 8 + bs := by
  induction l generalizing t bs with
  | nil => simp [base2bFill]
  | cons y ys ih =>
    unfold base2bFill; split
    · rfl
    · rw [ih]; simp; omega

theorem base_2b_refines_vcvio (x : Slice Std.U8) (hx : x.val.length ≥ 21) :
    ∃ out : Array Std.U16 14#usize,
      slh_dsa.util.base_2b x = ok out ∧
      out.val.map (fun u => u.val) = base2b (x.val.map u8ToByte) 12 14 := by
  have h14 : typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
    unfold typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h12u : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 12#usize := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h12_8 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U8 = 12#u8 := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U8; rfl
  have hloop : ∀ (rem : Nat) (k bits i total : Usize) (tv : Nat) (res : Array Std.U16 14#usize),
      k.val + rem = 14 → bits.val < 8 → i.val ≤ x.val.length → total.val = tv % 2 ^ bits.val →
      rem * 12 ≤ bits.val + (x.val.length - i.val) * 8 →
      ∃ out : Array Std.U16 14#usize,
        slh_dsa.util.base_2b_loop0 { start := k, «end» := 14#usize } x bits i total res = ok out ∧
        out.val.take k.val = res.val.take k.val ∧
        (out.val.drop k.val).map (fun u => u.val) = base2bGo 12 rem ((x.val.map u8ToByte).drop i.val) tv bits.val := by
    intro rem; induction rem with
    | zero =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      refine ⟨res, ?_, rfl, ?_⟩
      · unfold slh_dsa.util.base_2b_loop0
        apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_loop0.body
        rw [range_next_usize_ge k 14#usize (by show 14 ≤ k.val; omega), bind_ok_pair]
      · have : res.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by rw [res.property]; show 14 ≤ k.val; omega)
        simp [this, base2bGo]
    | succ rem ih =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      have hrem_cap : (12 - bits.val + 7) / 8 ≤ x.val.length - i.val := by omega
      obtain ⟨bits1, i1, total1, hfb, hge12, hlt20, hi1_le, hdrop1, htot1, hfill, _⟩ :=
        base2bFill_spec x 12 (by omega) bits i total tv hbits hi_le htot hrem_cap
      set r := base2bFill 12 ((x.val.map u8ToByte).drop i.val) tv bits.val
      set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩
      have hk1_val : k1.val = k.val + 1 := by
        change (BitVec.ofNat System.Platform.numBits (k.val + 1)).toNat = k.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega)]
      obtain ⟨bits2, total2, out16, hbits2, hbits2_lt, hout16, htot2, hextr⟩ :=
        base2b_extract_bind 12 12#usize 12#u8 (Or.inl rfl) rfl rfl bits1 total1 r.2.1 hge12 hlt20 htot1
          (fun b2 t2 o16 => do
            let (_, ha_index_mut_usize_back) ← Aeneas.Std.Mono.ha_index_mut_usize res k
            ok (cont (({ start := k1, «end» := 14#usize } : core.ops.range.Range Usize), b2, i1, t2, ha_index_mut_usize_back o16)))
      obtain ⟨⟨_, wb⟩, hmut, hwb⟩ := of_wp
        (e := Aeneas.Std.Mono.ha_index_mut_usize res k)
        (P := fun q => ∀ v, (q.2 v).val = res.val.set k.val v)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨q, hq1, hq2⟩; rw [hq2]; simp)
      set res1 := wb out16
      have hcap1 : rem * 12 ≤ bits2.val + (x.val.length - i1.val) * 8 := by
        have hlen_r1 : r.1.length = x.val.length - i1.val := by rw [hdrop1]; simp
        have hcons := base2bFill_conserves 12 ((x.val.map u8ToByte).drop i.val) tv bits.val
        change r.1.length * 8 + r.2.2 = ((x.val.map u8ToByte).drop i.val).length * 8 + bits.val at hcons
        rw [hlen_r1, ← hfb] at hcons; simp at hcons; omega
      obtain ⟨out, hout, htake, hdrop⟩ := ih k1 bits2 i1 total2 r.2.1 res1 (by omega) hbits2_lt hi1_le htot2 hcap1
      refine ⟨out, ?_, ?_, ?_⟩
      · unfold slh_dsa.util.base_2b_loop0
        apply loop_step_cont (a' := ({ start := k1, «end» := 14#usize }, bits2, i1, total2, res1))
        · dsimp only; unfold slh_dsa.util.base_2b_loop0.body
          rw [range_next_usize_lt k 14#usize (by show k.val < 14; omega), bind_ok_pair]; dsimp only
          rw [hfill rfl, bind_ok_triple, h12u, h12_8, hextr, hmut, bind_ok_pair]
        · exact hout
      · have htk : out.val.take k.val = (out.val.take k1.val).take k.val := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [htk, htake, hwb, List.take_take, Nat.min_eq_left (by omega), List.take_set_of_le (by omega)]
      · have hout_len : out.val.length = 14 := out.property
        have hres_len : res.val.length = 14 := res.property
        have hlt_out : k.val < out.val.length := by omega
        rw [List.drop_eq_getElem_cons hlt_out, List.map_cons, base2bGo]
        have helem : out.val[k.val]'hlt_out = out16 := by
          have hk_lt_k1 : k.val < (out.val.take k1.val).length := by rw [List.length_take]; omega
          have h1 : (out.val.take k1.val)[k.val]? = (res1.val.take k1.val)[k.val]? := congrArg (fun l => l[k.val]?) htake
          rw [List.getElem?_eq_getElem hk_lt_k1, List.getElem_take] at h1
          have hk_lt_r1 : k.val < (res1.val.take k1.val).length := by rw [List.length_take, hwb, List.length_set]; omega
          rw [List.getElem?_eq_getElem hk_lt_r1, List.getElem_take] at h1
          have h2 := Option.some.inj h1
          have h3 : res1.val[k.val]'(by rw [hwb, List.length_set]; omega) = out16 := by
            have heq : res1.val = res.val.set k.val out16 := hwb out16
            simp only [heq]; exact List.getElem_set_self (by rw [List.length_set]; omega)
          exact h2.trans h3
        rw [helem, hout16, hfb]
        congr 1
        rw [← hk1_val, hdrop, hdrop1, hbits2, hfb]
  unfold slh_dsa.util.base_2b
  rw [h14, h12u]
  have hmul : (14#usize * 12#usize : Result Usize) = ok 168#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 14#usize * 12#usize) (P := fun u => u.val = 168) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc : core.num.Usize.div_ceil 168#usize 8#usize = ok 21#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 168#usize 8#usize) (P := fun u => u.val = 21) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hge21 : decide (Slice.len x ≥ 21#usize) = true := by
    simp only [decide_eq_true_eq]; change 21 ≤ x.val.length; exact hx
  have hle16 : decide (12#usize ≤ 16#usize) = true := by decide
  have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U16 14#usize)) = ok (Array.repeat 14#usize 0#u16) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]
  obtain ⟨out, hout, _, hdrop⟩ := hloop 14 0#usize 0#usize 0#usize 0#usize 0 (Array.repeat 14#usize 0#u16)
    (by decide) (by decide) (by show 0 ≤ x.val.length; omega) (by decide) (by show 14 * 12 ≤ 0 + (x.val.length - 0) * 8; omega)
  refine ⟨out, ?_, ?_⟩
  · rw [hmul, bind_ok, hdc, bind_ok]
    unfold massert; rw [hge21, ite_eq_left rfl, bind_ok, hle16, ite_eq_left rfl, bind_ok, hdef, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok, hout]
  · simpa [base2b] using hdrop

theorem base_2b_1_refines_vcvio (x : Slice Std.U8) (hx : x.val.length ≥ 16) :
    ∃ out : Array Std.U16 32#usize,
      slh_dsa.util.base_2b_1 x = ok out ∧
      out.val.map (fun u => u.val) = base2b (x.val.map u8ToByte) 4 32 := by
  have h32 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 32#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h4u : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
    unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h4_8 : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8 = 4#u8 := by
    unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8; rfl
  have hloop : ∀ (rem : Nat) (k bits i total : Usize) (tv : Nat) (res : Array Std.U16 32#usize),
      k.val + rem = 32 → bits.val < 8 → i.val ≤ x.val.length → total.val = tv % 2 ^ bits.val →
      rem * 4 ≤ bits.val + (x.val.length - i.val) * 8 →
      ∃ out : Array Std.U16 32#usize,
        slh_dsa.util.base_2b_1_loop0 { start := k, «end» := 32#usize } x bits i total res = ok out ∧
        out.val.take k.val = res.val.take k.val ∧
        (out.val.drop k.val).map (fun u => u.val) = base2bGo 4 rem ((x.val.map u8ToByte).drop i.val) tv bits.val := by
    intro rem; induction rem with
    | zero =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      refine ⟨res, ?_, rfl, ?_⟩
      · unfold slh_dsa.util.base_2b_1_loop0
        apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_1_loop0.body
        rw [range_next_usize_ge k 32#usize (by show 32 ≤ k.val; omega), bind_ok_pair]
      · have : res.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by rw [res.property]; show 32 ≤ k.val; omega)
        simp [this, base2bGo]
    | succ rem ih =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      have hrem_cap : (4 - bits.val + 7) / 8 ≤ x.val.length - i.val := by omega
      obtain ⟨bits1, i1, total1, hfb, hge4, hlt12, hi1_le, hdrop1, htot1, _, hfill4⟩ :=
        base2bFill_spec x 4 (by omega) bits i total tv hbits hi_le htot hrem_cap
      set r := base2bFill 4 ((x.val.map u8ToByte).drop i.val) tv bits.val
      set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩
      have hk1_val : k1.val = k.val + 1 := by
        change (BitVec.ofNat System.Platform.numBits (k.val + 1)).toNat = k.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega)]
      obtain ⟨bits2, total2, out16, hbits2, hbits2_lt, hout16, htot2, hextr⟩ :=
        base2b_extract_bind 4 4#usize 4#u8 (Or.inr rfl) rfl rfl bits1 total1 r.2.1 hge4 hlt12 htot1
          (fun b2 t2 o16 => do
            let (_, ha_index_mut_usize_back) ← Aeneas.Std.Mono.ha_index_mut_usize res k
            ok (cont (({ start := k1, «end» := 32#usize } : core.ops.range.Range Usize), b2, i1, t2, ha_index_mut_usize_back o16)))
      obtain ⟨⟨_, wb⟩, hmut, hwb⟩ := of_wp
        (e := Aeneas.Std.Mono.ha_index_mut_usize res k)
        (P := fun q => ∀ v, (q.2 v).val = res.val.set k.val v)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨q, hq1, hq2⟩; rw [hq2]; simp)
      set res1 := wb out16
      have hcap1 : rem * 4 ≤ bits2.val + (x.val.length - i1.val) * 8 := by
        have hlen_r1 : r.1.length = x.val.length - i1.val := by rw [hdrop1]; simp
        have hcons := base2bFill_conserves 4 ((x.val.map u8ToByte).drop i.val) tv bits.val
        change r.1.length * 8 + r.2.2 = ((x.val.map u8ToByte).drop i.val).length * 8 + bits.val at hcons
        rw [hlen_r1, ← hfb] at hcons; simp at hcons; omega
      obtain ⟨out, hout, htake, hdrop⟩ := ih k1 bits2 i1 total2 r.2.1 res1 (by omega) hbits2_lt hi1_le htot2 hcap1
      refine ⟨out, ?_, ?_, ?_⟩
      · unfold slh_dsa.util.base_2b_1_loop0
        apply loop_step_cont (a' := ({ start := k1, «end» := 32#usize }, bits2, i1, total2, res1))
        · dsimp only; unfold slh_dsa.util.base_2b_1_loop0.body
          rw [range_next_usize_lt k 32#usize (by show k.val < 32; omega), bind_ok_pair]; dsimp only
          rw [(hfill4 rfl).1, bind_ok_triple, h4u, h4_8, hextr, hmut, bind_ok_pair]
        · exact hout
      · have htk : out.val.take k.val = (out.val.take k1.val).take k.val := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [htk, htake, hwb, List.take_take, Nat.min_eq_left (by omega), List.take_set_of_le (by omega)]
      · have hout_len : out.val.length = 32 := out.property
        have hres_len : res.val.length = 32 := res.property
        have hlt_out : k.val < out.val.length := by omega
        rw [List.drop_eq_getElem_cons hlt_out, List.map_cons, base2bGo]
        have helem : out.val[k.val]'hlt_out = out16 := by
          have hk_lt_k1 : k.val < (out.val.take k1.val).length := by rw [List.length_take]; omega
          have h1 : (out.val.take k1.val)[k.val]? = (res1.val.take k1.val)[k.val]? := congrArg (fun l => l[k.val]?) htake
          rw [List.getElem?_eq_getElem hk_lt_k1, List.getElem_take] at h1
          have hk_lt_r1 : k.val < (res1.val.take k1.val).length := by rw [List.length_take, hwb, List.length_set]; omega
          rw [List.getElem?_eq_getElem hk_lt_r1, List.getElem_take] at h1
          have h2 := Option.some.inj h1
          have h3 : res1.val[k.val]'(by rw [hwb, List.length_set]; omega) = out16 := by
            have heq : res1.val = res.val.set k.val out16 := hwb out16
            simp only [heq]; exact List.getElem_set_self (by rw [List.length_set]; omega)
          exact h2.trans h3
        rw [helem, hout16, hfb]
        congr 1
        rw [← hk1_val, hdrop, hdrop1, hbits2, hfb]
  unfold slh_dsa.util.base_2b_1
  rw [h32, h4u]
  have hmul : (32#usize * 4#usize : Result Usize) = ok 128#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 32#usize * 4#usize) (P := fun u => u.val = 128) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc : core.num.Usize.div_ceil 128#usize 8#usize = ok 16#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 128#usize 8#usize) (P := fun u => u.val = 16) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hge16 : decide (Slice.len x ≥ 16#usize) = true := by
    simp only [decide_eq_true_eq]; change 16 ≤ x.val.length; exact hx
  have hle16 : decide (4#usize ≤ 16#usize) = true := by decide
  have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U16 32#usize)) = ok (Array.repeat 32#usize 0#u16) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]
  obtain ⟨out, hout, _, hdrop⟩ := hloop 32 0#usize 0#usize 0#usize 0#usize 0 (Array.repeat 32#usize 0#u16)
    (by decide) (by decide) (by show 0 ≤ x.val.length; omega) (by decide) (by show 32 * 4 ≤ 0 + (x.val.length - 0) * 8; omega)
  refine ⟨out, ?_, ?_⟩
  · rw [hmul, bind_ok, hdc, bind_ok]
    unfold massert; rw [hge16, ite_eq_left rfl, bind_ok, hle16, ite_eq_left rfl, bind_ok, hdef, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok, hout]
  · simpa [base2b] using hdrop

theorem base_2b_2_refines_vcvio (x : Slice Std.U8) (hx : x.val.length ≥ 2) :
    ∃ out : Array Std.U16 3#usize,
      slh_dsa.util.base_2b_2 x = ok out ∧
      out.val.map (fun u => u.val) = base2b (x.val.map u8ToByte) 4 3 := by
  have h3 : typenum.uint.UInt_8.Insts.TypenumMarker_traitsUnsigned.USIZE = 3#usize := by
    unfold typenum.uint.UInt_8.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h4u : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
    unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h4_8 : typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8 = 4#u8 := by
    unfold typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8; rfl
  have hloop : ∀ (rem : Nat) (k bits i total : Usize) (tv : Nat) (res : Array Std.U16 3#usize),
      k.val + rem = 3 → bits.val < 8 → i.val ≤ x.val.length → total.val = tv % 2 ^ bits.val →
      rem * 4 ≤ bits.val + (x.val.length - i.val) * 8 →
      ∃ out : Array Std.U16 3#usize,
        slh_dsa.util.base_2b_2_loop0 { start := k, «end» := 3#usize } x bits i total res = ok out ∧
        out.val.take k.val = res.val.take k.val ∧
        (out.val.drop k.val).map (fun u => u.val) = base2bGo 4 rem ((x.val.map u8ToByte).drop i.val) tv bits.val := by
    intro rem; induction rem with
    | zero =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      refine ⟨res, ?_, rfl, ?_⟩
      · unfold slh_dsa.util.base_2b_2_loop0
        apply loop_step_done; dsimp only; unfold slh_dsa.util.base_2b_2_loop0.body
        rw [range_next_usize_ge k 3#usize (by show 3 ≤ k.val; omega), bind_ok_pair]
      · have : res.val.drop k.val = [] := List.drop_eq_nil_iff.mpr (by rw [res.property]; show 3 ≤ k.val; omega)
        simp [this, base2bGo]
    | succ rem ih =>
      intro k bits i total tv res hk hbits hi_le htot hcap
      have hrem_cap : (4 - bits.val + 7) / 8 ≤ x.val.length - i.val := by omega
      obtain ⟨bits1, i1, total1, hfb, hge4, hlt12, hi1_le, hdrop1, htot1, _, hfill4⟩ :=
        base2bFill_spec x 4 (by omega) bits i total tv hbits hi_le htot hrem_cap
      set r := base2bFill 4 ((x.val.map u8ToByte).drop i.val) tv bits.val
      set k1 : Usize := ⟨BitVec.ofNat System.Platform.numBits (k.val + 1)⟩
      have hk1_val : k1.val = k.val + 1 := by
        change (BitVec.ofNat System.Platform.numBits (k.val + 1)).toNat = k.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with hnb | hnb <;> rw [hnb] <;> omega)]
      obtain ⟨bits2, total2, out16, hbits2, hbits2_lt, hout16, htot2, hextr⟩ :=
        base2b_extract_bind 4 4#usize 4#u8 (Or.inr rfl) rfl rfl bits1 total1 r.2.1 hge4 hlt12 htot1
          (fun b2 t2 o16 => do
            let (_, ha_index_mut_usize_back) ← Aeneas.Std.Mono.ha_index_mut_usize res k
            ok (cont (({ start := k1, «end» := 3#usize } : core.ops.range.Range Usize), b2, i1, t2, ha_index_mut_usize_back o16)))
      obtain ⟨⟨_, wb⟩, hmut, hwb⟩ := of_wp
        (e := Aeneas.Std.Mono.ha_index_mut_usize res k)
        (P := fun q => ∀ v, (q.2 v).val = res.val.set k.val v)
        (by unfold Aeneas.Std.Mono.ha_index_mut_usize; step as ⟨q, hq1, hq2⟩; rw [hq2]; simp)
      set res1 := wb out16
      have hcap1 : rem * 4 ≤ bits2.val + (x.val.length - i1.val) * 8 := by
        have hlen_r1 : r.1.length = x.val.length - i1.val := by rw [hdrop1]; simp
        have hcons := base2bFill_conserves 4 ((x.val.map u8ToByte).drop i.val) tv bits.val
        change r.1.length * 8 + r.2.2 = ((x.val.map u8ToByte).drop i.val).length * 8 + bits.val at hcons
        rw [hlen_r1, ← hfb] at hcons; simp at hcons; omega
      obtain ⟨out, hout, htake, hdrop⟩ := ih k1 bits2 i1 total2 r.2.1 res1 (by omega) hbits2_lt hi1_le htot2 hcap1
      refine ⟨out, ?_, ?_, ?_⟩
      · unfold slh_dsa.util.base_2b_2_loop0
        apply loop_step_cont (a' := ({ start := k1, «end» := 3#usize }, bits2, i1, total2, res1))
        · dsimp only; unfold slh_dsa.util.base_2b_2_loop0.body
          rw [range_next_usize_lt k 3#usize (by show k.val < 3; omega), bind_ok_pair]; dsimp only
          rw [(hfill4 rfl).2, bind_ok_triple, h4u, h4_8, hextr, hmut, bind_ok_pair]
        · exact hout
      · have htk : out.val.take k.val = (out.val.take k1.val).take k.val := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [htk, htake, hwb, List.take_take, Nat.min_eq_left (by omega), List.take_set_of_le (by omega)]
      · have hout_len : out.val.length = 3 := out.property
        have hres_len : res.val.length = 3 := res.property
        have hlt_out : k.val < out.val.length := by omega
        rw [List.drop_eq_getElem_cons hlt_out, List.map_cons, base2bGo]
        have helem : out.val[k.val]'hlt_out = out16 := by
          have hk_lt_k1 : k.val < (out.val.take k1.val).length := by rw [List.length_take]; omega
          have h1 : (out.val.take k1.val)[k.val]? = (res1.val.take k1.val)[k.val]? := congrArg (fun l => l[k.val]?) htake
          rw [List.getElem?_eq_getElem hk_lt_k1, List.getElem_take] at h1
          have hk_lt_r1 : k.val < (res1.val.take k1.val).length := by rw [List.length_take, hwb, List.length_set]; omega
          rw [List.getElem?_eq_getElem hk_lt_r1, List.getElem_take] at h1
          have h2 := Option.some.inj h1
          have h3 : res1.val[k.val]'(by rw [hwb, List.length_set]; omega) = out16 := by
            have heq : res1.val = res.val.set k.val out16 := hwb out16
            simp only [heq]; exact List.getElem_set_self (by rw [List.length_set]; omega)
          exact h2.trans h3
        rw [helem, hout16, hfb]
        congr 1
        rw [← hk1_val, hdrop, hdrop1, hbits2, hfb]
  unfold slh_dsa.util.base_2b_2
  rw [h3, h4u]
  have hmul : (3#usize * 4#usize : Result Usize) = ok 12#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 3#usize * 4#usize) (P := fun u => u.val = 12) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hdc : core.num.Usize.div_ceil 12#usize 8#usize = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := core.num.Usize.div_ceil 12#usize 8#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hge2 : decide (Slice.len x ≥ 2#usize) = true := by
    simp only [decide_eq_true_eq]; change 2 ≤ x.val.length; exact hx
  have hle16 : decide (4#usize ≤ 16#usize) = true := by decide
  have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U16 3#usize)) = ok (Array.repeat 3#usize 0#u16) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]
  obtain ⟨out, hout, _, hdrop⟩ := hloop 3 0#usize 0#usize 0#usize 0#usize 0 (Array.repeat 3#usize 0#u16)
    (by decide) (by decide) (by show 0 ≤ x.val.length; omega) (by decide) (by show 3 * 4 ≤ 0 + (x.val.length - 0) * 8; omega)
  refine ⟨out, ?_, ?_⟩
  · rw [hmul, bind_ok, hdc, bind_ok]
    unfold massert; rw [hge2, ite_eq_left rfl, bind_ok, hle16, ite_eq_left rfl, bind_ok, hdef, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok, hout]
  · simpa [base2b] using hdrop

end SlhDsaExtracted.UtilSpec

