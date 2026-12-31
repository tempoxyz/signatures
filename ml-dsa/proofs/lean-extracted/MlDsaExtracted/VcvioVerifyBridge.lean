module
public import LatticeCrypto.MLDSA.Concrete.Encoding
public import LatticeCrypto.MLDSA.Concrete.Instance
import all LatticeCrypto.MLDSA.Concrete.Encoding

public section

namespace MlDsaExtracted.VcvioVerifyBridge

open MLDSA MLDSA.Concrete

private theorem bitOf_lt_two (b : UInt8) (j : Nat) : bitOf b j < 2 := by
  unfold bitOf
  have h : ((b >>> j.toUInt8) &&& 1).toNat = ((b >>> j.toUInt8).toNat &&& 1) := rfl
  rw [h, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)

private theorem getByteD_eq_data (bytes : ByteArray) (i : Nat) (hi : i < bytes.data.size) :
    getByteD bytes i = bytes.data[i]'hi := by
  unfold getByteD
  change (bytes.data[i]?).getD 0 = bytes.data[i]'hi
  rw [Array.getElem?_eq_getElem hi]; rfl

private theorem polyT1Pack_polyT1Unpack (bytes : ByteArray) (hsz : bytes.size = 320) :
    polyT1Pack (polyT1Unpack bytes) = bytes := by
  have hw : simpleWidth (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1) = 10 := by decide
  have h1024 : 2 ^ 10 < modulus := by decide
  unfold polyT1Pack polyT1Unpack simpleBitPackPoly simpleBitUnpackPoly
  simp only [hw]
  rw [packNatArray_eq]
  set vals : Array Nat := Array.ofFn fun i : Fin ringDegree =>
    ((Vector.ofFn fun j : Fin ringDegree => ((unpackNatArray ringDegree 10 bytes).getD j.val 0 : Coeff)).get i).val
  have hvals_sz : vals.size = 256 := by simp only [vals, Array.size_ofFn]; rfl
  have hvals_get : ∀ i : Nat, i < 256 →
      vals.getD i 0 = Nat.ofDigits 2 (List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD (i * 10 + j.val) 0) := by
    intro i hi
    have hi_v : i < vals.size := by rw [hvals_sz]; exact hi
    rw [array_getD_eq_getElem _ _ hi_v]
    simp only [vals, Array.getElem_ofFn, Vector.get_ofFn]
    have hi_u : i < (unpackNatArray ringDegree 10 bytes).size := by rw [unpackNatArray_size]; exact hi
    rw [array_getD_eq_getElem _ _ hi_u, unpackNatArray_getElem]
    have hlt_q : Nat.ofDigits 2 (List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD (i * 10 + j.val) 0) < modulus := by
      have hlt2 : Nat.ofDigits 2 (List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD (i * 10 + j.val) 0) < 2 ^ 10 := by
        have h := Nat.ofDigits_lt_base_pow_length (b := 2) (by decide)
          (l := List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD (i * 10 + j.val) 0)
          (fun d hd => by
            rw [List.mem_ofFn] at hd; obtain ⟨j, rfl⟩ := hd
            have hbit : i * 10 + j.val < (bytesToBits bytes).size := by
              rw [bytesToBits_size, hsz]; omega
            rw [array_getD_eq_getElem _ _ hbit, bytesToBits_getElem]
            exact bitOf_lt_two _ _)
        simpa using h
      exact Nat.lt_trans hlt2 h1024
    exact ZMod.val_natCast_of_lt hlt_q
  have hbits_eq : Array.mk (packBitsList vals 10) = bytesToBits bytes := by
    have hgen : ∀ (v : Array Nat), v.size = 256 →
        (∀ i : Nat, i < 256 →
          v.getD i 0 = Nat.ofDigits 2 (List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD (i * 10 + j.val) 0)) →
        Array.mk (packBitsList v 10) = bytesToBits bytes := by
      intro v hv_sz hv_get
      apply Array.ext
      · simp [packBitsList_length, hv_sz, bytesToBits_size, hsz]
      · intro idx h1 h2
        have hidx_lt : idx < 2560 := by simpa [bytesToBits_size, hsz] using h2
        have hi_lt : idx / 10 < 256 := by omega
        have hj_lt : idx % 10 < 10 := Nat.mod_lt _ (by decide)
        have hlen_p : idx < (packBitsList v 10).length := by rw [packBitsList_length, hv_sz]; exact hidx_lt
        have hget : (packBitsList v 10)[idx]'hlen_p =
            (v.getD (idx / 10) 0 / 2 ^ (idx % 10)) % 2 := by
          have h := packBitsList_getD v 10 (idx / 10) (idx % 10) (by rw [hv_sz]; exact hi_lt) hj_lt
          have hidx_eq : idx / 10 * 10 + idx % 10 = idx := by omega
          rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_p] at h
          exact h
        have hmk : (Array.mk (packBitsList v 10))[idx]'h1 = (packBitsList v 10)[idx]'hlen_p := rfl
        rw [hmk, hget, hv_get (idx / 10) hi_lt]
        have hbit_dig : (Nat.ofDigits 2 (List.ofFn fun j : Fin 10 => (bytesToBits bytes).getD ((idx / 10) * 10 + j.val) 0) /
            2 ^ (idx % 10)) % 2 = (bytesToBits bytes).getD ((idx / 10) * 10 + idx % 10) 0 := by
          have hbd : ∀ j : Fin 10, (bytesToBits bytes).getD ((idx / 10) * 10 + j.val) 0 < 2 := fun j => by
            have hb : (idx / 10) * 10 + j.val < (bytesToBits bytes).size := by rw [bytesToBits_size, hsz]; omega
            rw [array_getD_eq_getElem _ _ hb, bytesToBits_getElem]; exact bitOf_lt_two _ _
          have hdiv : ∀ (w : Nat) (f : Fin w → Nat) (k : Nat) (hk : k < w),
              (∀ j : Fin w, f j < 2) →
              (Nat.ofDigits 2 (List.ofFn f) / 2 ^ k) % 2 = f ⟨k, hk⟩ := by
            intro w
            induction w with
            | zero => intro _ _ hk _; omega
            | succ w ih =>
              intro f k hk hf
              rw [List.ofFn_succ, Nat.ofDigits_cons]
              cases k with
              | zero =>
                simp only [pow_zero, Nat.div_one]
                have h0 := hf 0
                have hz : (⟨0, hk⟩ : Fin (w + 1)) = 0 := rfl
                rw [hz]; omega
              | succ k =>
                have h0 := hf 0
                have hdiv2 : (f 0 + 2 * Nat.ofDigits 2 (List.ofFn fun i : Fin w => f i.succ)) / 2 ^ (k + 1) =
                    Nat.ofDigits 2 (List.ofFn fun i : Fin w => f i.succ) / 2 ^ k := by
                  have hhalf : (f 0 + 2 * Nat.ofDigits 2 (List.ofFn fun i : Fin w => f i.succ)) / 2 =
                      Nat.ofDigits 2 (List.ofFn fun i : Fin w => f i.succ) := by omega
                  rw [pow_succ', ← Nat.div_div_eq_div_mul, hhalf]
                rw [hdiv2]
                exact ih (fun i => f i.succ) k (by omega) (fun i => hf i.succ)
          exact hdiv 10 _ (idx % 10) hj_lt hbd
        rw [hbit_dig]
        have hidx_eq : (idx / 10) * 10 + idx % 10 = idx := by omega
        rw [hidx_eq, array_getD_eq_getElem _ _ h2]
    exact hgen vals hvals_sz hvals_get
  rw [hbits_eq]
  apply ByteArray.ext; apply Array.ext
  · have hmod : (bytesToBits bytes).size % 8 = 0 := by rw [bytesToBits_size]; omega
    change (bitsToBytes (bytesToBits bytes)).size = bytes.size
    rw [bitsToBytes_size_of_mod _ hmod, bytesToBits_size]; omega
  · intro i hi1 hi2
    have hi_sz : i < bytes.size := hi2
    have hbyte_lt : i < ((bytesToBits bytes).size + 7) / 8 := by rw [bytesToBits_size]; omega
    change (bitsToBytes (bytesToBits bytes)).data[i]'hi1 = bytes.data[i]'hi2
    rw [← getByteD_eq_data _ i hi1, ← getByteD_eq_data _ i hi2, getByteD_bitsToBytes _ i hbyte_lt]
    have hbit_eq : ∀ (x y : UInt8), (∀ b : Fin 8, bitOf x b.val = bitOf y b.val) → x = y := by
      intro x y hxy
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
      have h1 : ∀ u : UInt8, u.toBitVec.getLsbD b = decide (bitOf u b = 1) := by
        intro u; unfold bitOf
        have hshr : ((u >>> b.toUInt8) &&& 1).toNat = (u.toNat / 2 ^ b) % 2 := by
          have hmod8 : b % 8 = b := Nat.mod_eq_of_lt hb
          have hlt256 : b < 256 := by omega
          have hnat : (u >>> b.toUInt8).toNat = u.toNat >>> b := by
            rw [UInt8.toNat_shiftRight]
            have hb_nat : b.toUInt8.toNat % 8 = b := by
              simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt256, hmod8]
            rw [hb_nat]
          rw [UInt8.toNat_and, hnat, show (1 : UInt8).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        rw [hshr, ← BitVec.testBit_toNat, UInt8.toNat_toBitVec]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        cases Nat.mod_two_eq_zero_or_one (u.toNat / 2 ^ b) with
        | inl h0 => simp [h0]
        | inr h1 => simp [h1]
      rw [h1 x, h1 y, hxy ⟨b, hb⟩]
    apply hbit_eq; intro b
    have hpack := bitOf_packByte_fin
      (fun j : Fin 8 => ⟨(bytesToBits bytes).getD (8 * i + j.val) 0, by
        have hlt : 8 * i + j.val < (bytesToBits bytes).size := by rw [bytesToBits_size]; omega
        rw [array_getD_eq_getElem _ _ hlt, bytesToBits_getElem]; exact bitOf_lt_two _ _⟩)
      b
    simp only at hpack
    rw [hpack]
    have hlt : 8 * i + b.val < (bytesToBits bytes).size := by rw [bytesToBits_size]; omega
    rw [array_getD_eq_getElem _ _ hlt, bytesToBits_getElem]
    have hd : (8 * i + b.val) / 8 = i := by omega
    have hm : (8 * i + b.val) % 8 = b.val := by omega
    rw [hd, hm]

private theorem sliceByteArray_data_size (b : ByteArray) (off len : Nat) :
    (sliceByteArray b off len).data.size = len := by
  simp only [sliceByteArray, Array.size_ofFn]

private theorem sliceByteArray_size (b : ByteArray) (off len : Nat) :
    (sliceByteArray b off len).size = len :=
  sliceByteArray_data_size b off len

private theorem sliceByteArray_getElem (b : ByteArray) (off len k : Nat) (hk : k < len) :
    (sliceByteArray b off len).data[k]'(by rw [sliceByteArray_data_size]; exact hk) = getByteD b (off + k) := by
  simp only [sliceByteArray, Array.getElem_ofFn]; rfl

theorem pkEncode_pkDecode_mldsa65 (bytes : ByteArray) (hsz : bytes.size = 1952) :
    pkEncode MLDSA.mldsa65 (pkDecode MLDSA.mldsa65 bytes).1 (pkDecode MLDSA.mldsa65 bytes).2 = bytes := by
  have ht1_len : polyT1PackedBytes = 320 := by decide
  have hk_val : MLDSA.mldsa65.k = 6 := rfl
  unfold pkEncode pkDecode
  dsimp only
  have hpack_gen : ∀ (t1Bytes : ByteArray), t1Bytes.data.size = 1920 →
      packPolyVector (unpackPolyVector MLDSA.mldsa65.k polyT1PackedBytes t1Bytes polyT1Unpack)
        polyT1Pack = t1Bytes := by
    intro t1Bytes ht1_sz
    unfold packPolyVector unpackPolyVector concatByteArrays
    have hitem : ∀ i : Fin 6,
        polyT1Pack (polyT1Unpack (sliceByteArray t1Bytes (i.val * 320) 320)) =
          sliceByteArray t1Bytes (i.val * 320) 320 := fun i =>
      polyT1Pack_polyT1Unpack _ (sliceByteArray_size _ _ _)
    have hfold : ∀ (n : Nat) (hn : n ≤ 6),
        ((List.finRange 6).take n).foldl
          (fun acc (i : Fin 6) => acc ++ sliceByteArray t1Bytes (i.val * 320) 320)
          (ByteArray.mk #[]) = sliceByteArray t1Bytes 0 (n * 320) := by
      intro n
      induction n with
      | zero =>
        intro _; apply ByteArray.ext; apply Array.ext
        · simp only [List.take_zero, List.foldl_nil, sliceByteArray_data_size]; rfl
        · intro k h1 _; exact absurd h1 (by simp)
      | succ n ih =>
        intro hn
        have htake : (List.finRange 6).take (n + 1) = (List.finRange 6).take n ++ [⟨n, hn⟩] := by
          apply List.ext_getElem (by simp; omega)
          intro k h1 h2
          by_cases hk : k < n
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · have hkn : k = n := by simp at h1; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp [hkn]
        rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        apply ByteArray.ext; apply Array.ext
        · simp only [ByteArray.data_append, Array.size_append, sliceByteArray_data_size]; omega
        · intro k h1 h2
          have hk_lt : k < (n + 1) * 320 := by rwa [sliceByteArray_data_size] at h2
          change ((sliceByteArray t1Bytes 0 (n * 320) ++ sliceByteArray t1Bytes (n * 320) 320).data[k]'h1) =
            (sliceByteArray t1Bytes 0 ((n + 1) * 320)).data[k]'h2
          simp only [ByteArray.data_append]
          by_cases hk : k < n * 320
          · rw [Array.getElem_append_left (by rw [sliceByteArray_data_size]; exact hk)]
            rw [sliceByteArray_getElem _ _ _ _ hk, sliceByteArray_getElem _ _ _ _ hk_lt]
          · rw [Array.getElem_append_right (by rw [sliceByteArray_data_size]; omega)]
            simp only [sliceByteArray_data_size]
            rw [sliceByteArray_getElem _ _ _ _ (by omega), sliceByteArray_getElem _ _ _ _ hk_lt]
            congr 1; omega
    have hvec : (Vector.ofFn fun i : Fin MLDSA.mldsa65.k =>
        polyT1Unpack (sliceByteArray t1Bytes (i.val * polyT1PackedBytes) polyT1PackedBytes)).toList =
        (List.finRange 6).map fun i : Fin 6 =>
          polyT1Unpack (sliceByteArray t1Bytes (i.val * 320) 320) := by
      rw [Vector.toList_ofFn, List.ofFn_eq_map]; simp only [ht1_len]; rfl
    rw [hvec, List.map_map, List.foldl_map]
    simp only [Function.comp_apply]
    have hcongr : List.foldl (fun acc (i : Fin 6) =>
        acc ++ polyT1Pack (polyT1Unpack (sliceByteArray t1Bytes (i.val * 320) 320)))
        (ByteArray.mk #[]) (List.finRange 6) =
      List.foldl (fun acc (i : Fin 6) =>
        acc ++ sliceByteArray t1Bytes (i.val * 320) 320)
        (ByteArray.mk #[]) (List.finRange 6) := by
      exact congrFun (congrFun (congrArg List.foldl (funext fun acc => funext fun i => by rw [hitem i])) _) _
    rw [hcongr]
    have h6_take : (List.finRange 6).take 6 = List.finRange 6 := by simp
    have hslice_id : ∀ (len : Nat) (b : ByteArray), b.data.size = len → sliceByteArray b 0 len = b := by
      intro len b hbsz
      apply ByteArray.ext; apply Array.ext
      · rw [sliceByteArray_data_size, hbsz]
      · intro k h1 h2
        have hk_lt : k < len := by rwa [hbsz] at h2
        exact (sliceByteArray_getElem b 0 len k hk_lt).trans (by rw [Nat.zero_add]; exact getByteD_eq_data b k h2)
    have h6_eq := hfold 6 (le_refl _)
    rw [h6_take] at h6_eq
    exact h6_eq.trans (hslice_id (6 * 320) t1Bytes ht1_sz)
  have h6 : MLDSA.mldsa65.k * polyT1PackedBytes = 1920 := by rw [hk_val, ht1_len]
  have hsz' : bytes.data.size = 1952 := hsz
  rw [h6, hpack_gen _ (sliceByteArray_data_size bytes 32 1920)]
  have happ : ∀ (a b : ByteArray) (ha : a.data.size = 32) (hb : b.data.size = 1920),
      (∀ k (hk : k < 32), a.data[k]'(by omega) = bytes.data[k]'(by omega)) →
      (∀ k (hk : k < 1920), b.data[k]'(by omega) = bytes.data[32 + k]'(by omega)) →
      a ++ b = bytes := by
    intro a b ha hb ha_get hb_get
    apply ByteArray.ext; apply Array.ext
    · simp only [ByteArray.data_append, Array.size_append, ha, hb]; exact hsz'.symm
    · intro k h1 h2
      simp only [ByteArray.data_append]
      by_cases hk : k < 32
      · rw [Array.getElem_append_left (by omega)]; exact ha_get k hk
      · rw [Array.getElem_append_right (by omega)]
        have hk2 : k - a.data.size < 1920 := by omega
        rw [hb_get (k - a.data.size) hk2]
        congr 1; omega
  exact happ _ _ (by simp only [vectorToByteArray, Vector.size_toArray]) (sliceByteArray_data_size bytes 32 1920)
    (fun k hk => by
      simp only [vectorToByteArray, byteArrayToVector, Vector.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
      exact getByteD_eq_data bytes k (by omega))
    (fun k hk => by
      rw [sliceByteArray_getElem bytes 32 1920 k hk]
      exact getByteD_eq_data bytes (32 + k) (by omega))

end MlDsaExtracted.VcvioVerifyBridge
