import MlDsaExtracted.Funs
import MlDsaExtracted.Proofs
import MlDsaExtracted.VcvioEncodingBridge
import LatticeCrypto.MLDSA.Concrete.Encoding
import LatticeCrypto.MLDSA.Concrete.VerifyBytes
import LatticeCrypto.MLDSA.Concrete.Pure

/-!
# ML-DSA-65 Decoding Agreement Against VCVio (FIPS 204)

Proves exact decoding agreement between Aeneas-extracted Rust MIR for ML-DSA-65
(`ml_dsa_65_vk_try_from`, `VerifyingKey_1MlDsa65.decode`, `ml_dsa_65_sig_try_from`,
`Signature_1MlDsa65.decode`, `Hint_1MlDsa65.bit_unpack`) and VCVio's FIPS 204
specification (`MLDSA.Concrete.pkDecodeChecked`, `MLDSA.Concrete.sigDecode`,
`MLDSA.Concrete.hintBitUnpack`, and `MLDSA.polyVecNorm`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/

namespace MlDsaExtracted.DecodeSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MLDSA MLDSA.Concrete

/-! ## Byte and algebraic bridges between Aeneas extracted types and VCVio -/

/-- Convert an Aeneas `Std.U8` to a VCVio `UInt8` (`Byte`). -/
def u8ToByte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

/-- Convert an Aeneas `Slice Std.U8` to a VCVio `ByteArray`. -/
def sliceToByteArray (s : Slice Std.U8) : ByteArray :=
  ByteArray.mk (s.val.map u8ToByte).toArray

/-- Convert an Aeneas `Array Std.U8 N` to a VCVio `ByteArray`. -/
def arrayToByteArray {N : Usize} (a : Array Std.U8 N) : ByteArray :=
  ByteArray.mk (a.val.map u8ToByte).toArray

/-- Convert an Aeneas `Array Std.U8 N` to a VCVio `Bytes N.val`. -/
def arrayToBytes {N : Usize} (a : Array Std.U8 N) : Bytes N.val :=
  ⟨(a.val.map u8ToByte).toArray, by simp [a.property]⟩

/-- Convert an extracted `Polynomial` (256 `U32` residues) to VCVio's `Rq` (`Vector Coeff 256`). -/
def toVcvioPoly (p : module_lattice.algebra.Polynomial) : Rq :=
  Vector.ofFn fun i : Fin 256 =>
    ((p.val[i.val]'(by rw [p.property]; exact i.isLt)).val : Coeff)

/-- Convert an extracted `Vector_2` (6 polynomials, `t1`) to VCVio's `Vector Power2High 6`. -/
def toVcvioT1 (v : module_lattice.algebra.Vector_2) : Vector Power2High MLDSA.mldsa65.k :=
  Vector.ofFn fun i : Fin 6 =>
    toVcvioPoly (v.val[i.val]'(by rw [v.property]; exact i.isLt))

/-- Convert an extracted `Vector_1` (5 polynomials, `z`) to VCVio's `RqVec 5`. -/
def toVcvioZ (v : module_lattice.algebra.Vector_1) : RqVec MLDSA.mldsa65.l :=
  Vector.ofFn fun i : Fin 5 =>
    toVcvioPoly (v.val[i.val]'(by rw [v.property]; exact i.isLt))

/-- Convert an extracted `Hint_1` (6 × 256 `Bool`) to VCVio's `Vector Hint 6`. -/
def toVcvioHint (h : ml_dsa.hint.Hint_1) : Vector Hint MLDSA.mldsa65.k :=
  Vector.ofFn fun i : Fin 6 =>
    Vector.ofFn fun j : Fin 256 =>
      let poly := h.inner.val[i.val]'(by rw [h.inner.property]; exact i.isLt)
      poly.val[j.val]'(by rw [poly.property]; exact j.isLt)

/-- Convert an extracted `Signature_1` to VCVio's `sigDecode` triple `(cTilde, z, h)`. -/
def toVcvioSig (sig : ml_dsa.Signature_1) :
    CommitHashBytes MLDSA.mldsa65 × RqVec MLDSA.mldsa65.l × Vector Hint MLDSA.mldsa65.k :=
  (arrayToBytes sig.c_tilde, toVcvioZ sig.z.inner, toVcvioHint sig.h)

theorem u8ToByte_toNat (b : Std.U8) : (u8ToByte b).toNat = b.val := rfl

theorem sliceToByteArray_size (s : Slice Std.U8) :
    (sliceToByteArray s).size = s.val.length := by
  simp [sliceToByteArray, ByteArray.size]

theorem arrayToByteArray_size {N : Usize} (a : Array Std.U8 N) :
    (arrayToByteArray a).size = N.val := by
  simp [arrayToByteArray, ByteArray.size, a.property]

theorem getByteD_arrayToByteArray {N : Usize} (a : Array Std.U8 N) (i : Nat) (hi : i < N.val) :
    getByteD (arrayToByteArray a) i = u8ToByte (a.val[i]'(by rw [a.property]; exact hi)) := by
  unfold getByteD arrayToByteArray
  have hlen : i < (ByteArray.mk (a.val.map u8ToByte).toArray).size := by
    simp [ByteArray.size, a.property, hi]
  rw [getElem?_pos _ i hlen, Option.getD_some, ByteArray.getElem_eq_getElem_data]
  simp

theorem getByteD_sliceToByteArray (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    getByteD (sliceToByteArray s) i = u8ToByte (s.val[i]'hi) := by
  unfold getByteD sliceToByteArray
  have hlen : i < (ByteArray.mk (s.val.map u8ToByte).toArray).size := by
    simp [ByteArray.size, hi]
  rw [getElem?_pos _ i hlen, Option.getD_some, ByteArray.getElem_eq_getElem_data]
  simp

theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b : Result Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

theorem usize_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, (a * b : Result Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val * b.val) = ok c ∧ c.val = a.val * b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val * b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val * b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

theorem range_next_lt (lo hi : Usize) (h : lo.val < hi.val) :
    ∃ lo' : Usize,
      Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
        ok (some lo, { start := lo', «end» := hi }) ∧
      lo'.val = lo.val + 1 := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : lo < hi := h
  obtain ⟨lo', hadd, hval⟩ := usize_add_ok lo 1#usize (by scalar_tac)
  refine ⟨lo', ?_, hval⟩
  simp only [hlt, ↓reduceIte, hadd, bind_ok]

theorem range_next_ge (lo hi : Usize) (h : ¬ lo.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
      ok (none, { start := lo, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hge : ¬ lo < hi := h
  simp only [hge, ↓reduceIte]

/-! ## Bit-level arithmetic lemmas linking little-endian byte loading to VCVio's `unpackNatArray` -/

/-- `Nat.ofDigits 2` of `w` bits of `n` starting at bit `shift` equals `(n / 2^shift) % 2^w`. -/
theorem ofDigits_two_bits (n shift w : Nat) :
    Nat.ofDigits 2 (List.ofFn fun j : Fin w => (n / 2 ^ (shift + j.val)) % 2) =
      (n / 2 ^ shift) % 2 ^ w := by
  induction w generalizing shift with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons]
    have hshift : (fun j : Fin k => (n / 2 ^ (shift + j.succ.val)) % 2) =
        (fun j : Fin k => (n / 2 ^ ((shift + 1) + j.val)) % 2) := by
      funext j; simp only [Fin.val_succ]; congr 3; omega
    rw [hshift, ih (shift + 1)]
    have hdiv : n / 2 ^ (shift + 1) = (n / 2 ^ shift) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.pow_succ]
    simp only [Fin.val_zero, Nat.add_zero]
    have h1 := Nat.div_add_mod ((n / 2 ^ shift) % (2 ^ k * 2)) 2
    have h2 : ((n / 2 ^ shift) % (2 ^ k * 2)) % 2 = (n / 2 ^ shift) % 2 := by
      rw [Nat.mul_comm, Nat.mod_mul_right_mod]
    have h3 : ((n / 2 ^ shift) % (2 ^ k * 2)) / 2 = ((n / 2 ^ shift) / 2) % 2 ^ k := by
      rw [Nat.mod_mul_left_div_self]
    omega

/-- Little-endian value of a list of `Std.U8` bytes as a `Nat`. -/
def leBytesNat : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leBytesNat bs

theorem leBytesNat_append (l1 l2 : List Std.U8) :
    leBytesNat (l1 ++ l2) = leBytesNat l1 + 2 ^ (8 * l1.length) * leBytesNat l2 := by
  induction l1 with
  | nil => simp [leBytesNat]
  | cons b bs ih =>
    simp only [List.cons_append, leBytesNat, ih, List.length_cons]
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    rw [hpow]; ring

private theorem leBytesNat_replicate_zero (k : Nat) :
    leBytesNat (List.replicate k 0#u8) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, leBytesNat, ih]

theorem leBytesNat_lt (l : List Std.U8) : leBytesNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBytesNat]
  | cons b bs ih =>
    simp only [leBytesNat, List.length_cons]
    have hb : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    rw [hpow]; omega

/-- Bit `pos` of `leBytesNat l` is bit `pos % 8` of byte `l[pos / 8]`. -/
theorem leBytesNat_bit (l : List Std.U8) (pos : Nat) (h : pos / 8 < l.length) :
    (leBytesNat l / 2 ^ pos) % 2 = ((l[pos / 8]'h).val / 2 ^ (pos % 8)) % 2 := by
  have hsplit : l = l.take (pos / 8) ++ (l[pos / 8]'h) :: l.drop (pos / 8 + 1) := by
    have := List.take_append_drop (pos / 8) l
    rw [List.drop_eq_getElem_cons h] at this
    exact this.symm
  conv_lhs => rw [hsplit]
  rw [leBytesNat_append]
  have htake_len : (l.take (pos / 8)).length = pos / 8 := List.length_take_of_le (by omega)
  rw [htake_len]
  have hpos : pos = 8 * (pos / 8) + pos % 8 := by omega
  have hpow : 2 ^ pos = 2 ^ (8 * (pos / 8)) * 2 ^ (pos % 8) := by
    conv_lhs => rw [hpos, Nat.pow_add]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hlt : leBytesNat (l.take (pos / 8)) < 2 ^ (8 * (pos / 8)) := by
    simpa [htake_len] using leBytesNat_lt (l.take (pos / 8))
  have hdiv1 : (leBytesNat (l.take (pos / 8)) + 2 ^ (8 * (pos / 8)) * leBytesNat ((l[pos / 8]'h) :: l.drop (pos / 8 + 1))) /
      2 ^ (8 * (pos / 8)) = leBytesNat ((l[pos / 8]'h) :: l.drop (pos / 8 + 1)) := by
    rw [Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [hdiv1]
  simp only [leBytesNat]
  have hrem : pos % 8 < 8 := Nat.mod_lt _ (by omega)
  have h256 : 256 = 2 ^ (pos % 8) * 2 ^ (8 - pos % 8) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have h256_mul : 256 * leBytesNat (l.drop (pos / 8 + 1)) =
      2 ^ (pos % 8) * (2 ^ (8 - pos % 8) * leBytesNat (l.drop (pos / 8 + 1))) := by
    rw [h256, Nat.mul_assoc]
  rw [h256_mul, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _)]
  have heven : 2 ∣ 2 ^ (8 - pos % 8) := by
    have : 8 - pos % 8 = (7 - pos % 8) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  obtain ⟨m, hm⟩ := heven
  rw [hm, Nat.mul_assoc, Nat.mul_add_mod]

theorem nat_lor_shift8 (a b : Nat) (ha : a < 256) : a ||| (b * 256) = a + 256 * b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : b * 256 = b <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
      have h256 : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [h256, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_comm]
    have heven : 2 ∣ 2 ^ (8 - i) := by
      have : 8 - i = (7 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hge : 8 ≤ i := by omega
    have ha_bit : a.testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 256 ≤ 2 ^ i := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp only [ha_bit, hge, decide_true, Bool.true_and, Bool.false_or]
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        have : 256 = 2 ^ 8 := by norm_num
        rw [this, ← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt ha, Nat.add_zero]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- `BitVec.fromLEBytes` on a list of `Std.U8` has `.toNat = leBytesNat`. -/
private theorem bitvec_fromLEBytes_toNat (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = leBytesNat l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons]
    unfold BitVec.fromLEBytes
    simp only [leBytesNat, BitVec.toNat_or, BitVec.toNat_setWidth,
               BitVec.toNat_shiftLeft, List.length_cons, List.length_map]
    rw [ih]
    have hb : b.bv.toNat = b.val := rfl
    have hb_lt : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    have hblt : b.val < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; have := Nat.two_pow_pos (8 * bs.length); nlinarith
    have hbslt : leBytesNat bs < 2 ^ (8 * bs.length) := leBytesNat_lt bs
    have hbslt' : leBytesNat bs < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    have hshlt : leBytesNat bs * 256 < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    rw [hb, Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hbslt', Nat.shiftLeft_eq]
    change b.val ||| (leBytesNat bs * 256) % 2 ^ (8 * (bs.length + 1)) = b.val + 256 * leBytesNat bs
    rw [Nat.mod_eq_of_lt hshlt, nat_lor_shift8 _ _ hb_lt]

private theorem u128_from_le_bytes_val (a : Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes a).val = leBytesNat a.val := by
  unfold core.num.U128.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat]

theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leBytesNat a.val := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat]

/-! ## Section 2: ML-DSA-65 `t1` unpacking and VerifyingKey decoding -/

private theorem simple_bit_unpack_inner_spec (x : Std.U128) (v_off : Usize)
    (hv : v_off.val + 4 ≤ 256) (lo : Usize) (hlo : lo.val ≤ 4)
    (poly : module_lattice.algebra.Polynomial)
    (hpre : ∀ j, (hj : j < lo.val) →
      (poly.val[v_off.val + j]'(by rw [poly.property]; change v_off.val + j < 256; omega)).val = (x.val / 2 ^ (10 * j)) % 1024) :
    ∃ res : module_lattice.algebra.Polynomial,
      ml_dsa.encode.simple_bit_unpack_loop0_loop0 { start := lo, «end» := 4#usize }
        1023#u128 poly v_off x = ok res ∧
      (∀ k, (hk : k < 256) →
        if v_off.val ≤ k ∧ k < v_off.val + 4 then
          (res.val[k]'(by rw [res.property]; exact hk)).val = (x.val / 2 ^ (10 * (k - v_off.val))) % 1024
        else
          res.val[k]'(by rw [res.property]; exact hk) = poly.val[k]'(by rw [poly.property]; exact hk)) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = 4 - lo.val) (hlo : lo.val ≤ 4)
      (poly : module_lattice.algebra.Polynomial),
      ∃ res : module_lattice.algebra.Polynomial,
        ml_dsa.encode.simple_bit_unpack_loop0_loop0 { start := lo, «end» := 4#usize }
          1023#u128 poly v_off x = ok res ∧
        (∀ k, (hk : k < 256) →
          if v_off.val + lo.val ≤ k ∧ k < v_off.val + 4 then
            (res.val[k]'(by rw [res.property]; exact hk)).val = (x.val / 2 ^ (10 * (k - v_off.val))) % 1024
          else
            res.val[k]'(by rw [res.property]; exact hk) = poly.val[k]'(by rw [poly.property]; exact hk)) by
    obtain ⟨res, hloop, hget⟩ := this (4 - lo.val) lo rfl hlo poly
    refine ⟨res, hloop, fun k hk => ?_⟩
    have := hget k hk
    split_ifs at this ⊢ with h1 h2 h3
    · exact this
    · have hj : k - v_off.val < lo.val := by omega
      have hidx : v_off.val + (k - v_off.val) = k := by omega
      rw [this]
      simpa [hidx] using hpre (k - v_off.val) hj
    · omega
    · exact this
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo poly
    have hge : ¬ lo.val < (4#usize).val := by change ¬ lo.val < 4; omega
    refine ⟨poly, ?_, fun k hk => by split_ifs <;> [omega; rfl]⟩
    unfold ml_dsa.encode.simple_bit_unpack_loop0_loop0
    rw [loop]
    unfold ml_dsa.encode.simple_bit_unpack_loop0_loop0.body
    simp [range_next_ge lo 4#usize hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo poly
    have hlt : lo.val < (4#usize).val := by change lo.val < 4; omega
    have h10 : typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.USIZE = 10#usize := by
      unfold typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 4#usize hlt
    obtain ⟨sh, hsh, hsh_val⟩ := usize_mul_ok 10#usize lo (by scalar_tac)
    have hsh_lt : sh.val < 128 := by scalar_tac
    let shifted : Std.U128 := ⟨x.bv >>> sh.val⟩
    have hshr : (x >>> sh : Result Std.U128) = ok shifted := by
      change UScalar.shiftRight_UScalar x sh = ok shifted
      unfold UScalar.shiftRight_UScalar UScalar.shiftRight
      simp [hsh_lt, shifted]
    let masked : Std.U128 := shifted &&& 1023#u128
    let val32 : Std.U32 := UScalar.cast .U32 masked
    obtain ⟨idx, hidx_ok, hidx_val⟩ := usize_add_ok v_off lo (by scalar_tac)
    have hidx_lt : idx.val < poly.val.length := by rw [poly.property]; change idx.val < 256; omega
    have hmut : Aeneas.Std.Mono.ha_index_mut_usize poly idx =
        ok (poly.val[idx.val]'hidx_lt, fun v => poly.set idx v) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hidx_lt]
    let poly1 : module_lattice.algebra.Polynomial := poly.set idx val32
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) poly1
    refine ⟨res, ?_, ?_⟩
    · have hstep : ml_dsa.encode.simple_bit_unpack_loop0_loop0.body 1023#u128 v_off x
          { start := lo, «end» := 4#usize } poly = ok (cont ({ start := lo', «end» := 4#usize }, poly1)) := by
        unfold ml_dsa.encode.simple_bit_unpack_loop0_loop0.body
        simp [hnext, h10, hsh, hshr, bind_ok, lift, module_lattice.algebra.ElemBaseField.new,
              hidx_ok, hmut, poly1, val32, masked]
      unfold ml_dsa.encode.simple_bit_unpack_loop0_loop0
      rw [loop]
      dsimp only
      rw [hstep, bind_ok]
      exact hloop
    · intro k hk
      have hval32 : val32.val = (x.val / 2 ^ (10 * lo.val)) % 1024 := by
        have h1023 : (1023#u128).val = 2 ^ 10 - 1 := rfl
        have hmask_val : masked.val = (x.val / 2 ^ sh.val) % 2 ^ 10 := by
          have h1 : masked.val = shifted.val &&& (1023#u128).val :=
            BitVec.toNat_and shifted.bv (1023#u128).bv
          have hsh_nat : shifted.val = x.val / 2 ^ sh.val := by
            change (x.bv >>> sh.val).toNat = x.bv.toNat / 2 ^ sh.val
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          rw [h1, hsh_nat, h1023, Nat.and_two_pow_sub_one_eq_mod]
        have hcast : val32.val = masked.val % 2 ^ 32 := by
          change (masked.bv.setWidth 32).toNat = masked.bv.toNat % 2 ^ 32
          exact BitVec.toNat_setWidth 32 masked.bv
        have hlt32 : masked.val < 2 ^ 32 := by rw [hmask_val]; exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by norm_num)
        rw [hcast, Nat.mod_eq_of_lt hlt32, hmask_val, hsh_val]; rfl
      have hres := hget k hk
      split_ifs at hres ⊢ with h1 h2 h3
      · exact hres
      · have hkeq : k = idx.val := by omega
        rw [hres]
        have hset : poly1.val[k]'(by rw [poly1.property]; exact hk) = val32 := by
          simp [poly1, hkeq, List.getElem_set_self]
        rw [hset, hval32]
        have hdiff : k - v_off.val = lo.val := by omega
        rw [hdiff]
      · omega
      · rw [hres]
        have hkne : idx.val ≠ k := by omega
        simp [poly1, List.getElem_set_ne hkne]

theorem array_index_range_ok {N : Usize} (a : Array Std.U8 N) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ N.val) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.array_index_range a { start := lo, «end» := hi } = ok sub ∧
      sub.val = (a.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  have hhi' : hi.val ≤ (a.to_slice).length := by
    simp [Array.to_slice, Slice.length, Slice.from_val, a.property]; exact hhi
  simp only [hle', hhi', and_self, ↓reduceIte]
  exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice]⟩

private theorem array_index_mut_range_to_ok {N : Usize} (a : Array Std.U8 N) (k : Usize)
    (hk : k.val ≤ N.val) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Array Std.U8 N),
      Aeneas.Std.Mono.array_index_mut_range_to a { «end» := k } = ok (s, back) ∧
      s.val.length = k.val ∧
      (∀ sub : Slice Std.U8, sub.val.length = k.val →
        Aeneas.Std.Mono.slice_copy_from_slice s sub = ok sub ∧
        (back sub).val = sub.val ++ a.val.drop k.val) := by
  have hkle : k.val ≤ a.to_slice.length := by
    simp [Array.to_slice, Slice.length, Slice.from_val, a.property]; exact hk
  have hslice_len : (List.slice 0 k.val a.val).length ≤ Usize.max := by
    have : (List.slice 0 k.val a.val).length ≤ a.val.length := by
      unfold List.slice; simp [List.length_take]
    rw [a.property] at this; scalar_tac
  refine ⟨Slice.from (List.slice 0 k.val a.val) hslice_len,
    fun s' => a.from_slice (Slice.from (a.val.setSlice! 0 s'.val) (by
      have : (a.val.setSlice! 0 s'.val).length = a.val.length := by simp
      rw [this, a.property]; scalar_tac)), ?_, ?_, ?_⟩
  · have hsub : Aeneas.Std.Mono.slice_index_mut_range_to a.to_slice { «end» := k } =
        ok (Slice.from (List.slice 0 k.val a.val) hslice_len,
            fun (s' : Slice Std.U8) => Slice.from (a.val.setSlice! 0 s'.val) (by
              have : (a.val.setSlice! 0 s'.val).length = a.val.length := by simp
              rw [this, a.property]; scalar_tac)) := by
      unfold Aeneas.Std.Mono.slice_index_mut_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      simp only [hkle, ↓reduceIte]
      simp [Array.to_slice, Slice.from_val]
    unfold Aeneas.Std.Mono.array_index_mut_range_to Array.to_slice_mut
    change (do
      let (sub, back) ← Aeneas.Std.Mono.slice_index_mut_range_to a.to_slice { «end» := k }
      ok (sub, fun sub' => a.from_slice (back sub'))) = _
    rw [hsub]; exact bind_ok _ _
  · simp only [Slice.from_val]
    unfold List.slice
    simp [a.property, Nat.min_eq_left hk]
  · intro sub hlen
    constructor
    · unfold Aeneas.Std.Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
      have hlen_eq : (Slice.from (List.slice 0 k.val a.val) hslice_len).len = sub.len := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len, Slice.from_val]
        unfold List.slice
        simp [a.property, hlen, Nat.min_eq_left hk]
      simp only [hlen_eq, ↓reduceIte]
    · dsimp only
      unfold Array.from_slice
      have hset_len : (a.val.setSlice! 0 sub.val).length = N.val := by
        simp [a.property]
      split_ifs with h'
      · simp only [Array.from_val, Slice.from_val, List.setSlice!, Nat.zero_add, List.take_zero,
                   List.nil_append, List.drop_zero, List.length_drop, Nat.sub_zero, a.property,
                   hlen, Nat.min_eq_left hk]
        rw [List.take_of_length_le (by omega)]
      · exact absurd (by simpa [Slice.from_val] using hset_len) h'

private theorem simple_bit_unpack_outer_spec (bytes : Array Std.U8 320#usize)
    (lo : Usize) (hlo : lo.val ≤ 64) (poly : module_lattice.algebra.Polynomial) :
    ∃ res : module_lattice.algebra.Polynomial,
      ml_dsa.encode.simple_bit_unpack_loop0 { start := lo, «end» := 64#usize }
        bytes 4#usize 5#usize 1023#u128 poly = ok res ∧
      (∀ k, (hk : k < 256) →
        if lo.val * 4 ≤ k then
          (res.val[k]'(by rw [res.property]; exact hk)).val =
            (leBytesNat ((bytes.val.drop ((k / 4) * 5)).take 5) / 2 ^ (10 * (k % 4))) % 1024
        else
          res.val[k]'(by rw [res.property]; exact hk) = poly.val[k]'(by rw [poly.property]; exact hk)) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = 64 - lo.val) (hlo : lo.val ≤ 64)
      (poly : module_lattice.algebra.Polynomial),
      ∃ res : module_lattice.algebra.Polynomial,
        ml_dsa.encode.simple_bit_unpack_loop0 { start := lo, «end» := 64#usize }
          bytes 4#usize 5#usize 1023#u128 poly = ok res ∧
        (∀ k, (hk : k < 256) →
          if lo.val * 4 ≤ k then
            (res.val[k]'(by rw [res.property]; exact hk)).val =
              (leBytesNat ((bytes.val.drop ((k / 4) * 5)).take 5) / 2 ^ (10 * (k % 4))) % 1024
          else
            res.val[k]'(by rw [res.property]; exact hk) = poly.val[k]'(by rw [poly.property]; exact hk)) by
    exact this (64 - lo.val) lo rfl hlo poly
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo poly
    have hge : ¬ lo.val < (64#usize).val := by change ¬ lo.val < 64; omega
    refine ⟨poly, ?_, fun k hk => by split_ifs <;> [omega; rfl]⟩
    unfold ml_dsa.encode.simple_bit_unpack_loop0
    rw [loop]
    unfold ml_dsa.encode.simple_bit_unpack_loop0.body
    simp [range_next_ge lo 64#usize hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo poly
    have hlt : lo.val < (64#usize).val := by change lo.val < 64; omega
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 64#usize hlt
    obtain ⟨v_off, hv_ok, hv_val⟩ := usize_mul_ok lo 4#usize (by scalar_tac)
    obtain ⟨b_off, hb_ok, hb_val⟩ := usize_mul_ok lo 5#usize (by scalar_tac)
    obtain ⟨b_end, hbe_ok, hbe_val⟩ := usize_add_ok b_off 5#usize (by scalar_tac)
    have h4 : (4#usize).val = 4 := rfl
    have h5 : (5#usize).val = 5 := rfl
    rw [h4] at hv_val; rw [h5] at hb_val hbe_val
    obtain ⟨sub, hsub, hsub_val⟩ := array_index_range_ok bytes b_off b_end (by omega) (by change b_end.val ≤ 320; omega)
    have hsub_len : sub.val.length = 5 := by
      rw [hsub_val, List.length_take, List.length_drop, bytes.property]; change min (b_end.val - b_off.val) (320 - b_off.val) = 5; omega
    let xb0 : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
    obtain ⟨s_dst, back, hmut, _, hcopy_fn⟩ := array_index_mut_range_to_ok xb0 5#usize (by decide)
    obtain ⟨hcopy_s, hxb1_val⟩ := hcopy_fn sub (by simpa [h5] using hsub_len)
    let xb1 : Array Std.U8 16#usize := back sub
    let x : Std.U128 := core.num.U128.from_le_bytes xb1
    have hx_val : x.val = leBytesNat ((bytes.val.drop (lo.val * 5)).take 5) := by
      rw [u128_from_le_bytes_val, hxb1_val, leBytesNat_append]
      have hdrop_rep : xb0.val.drop (5#usize).val = List.replicate 11 0#u8 := by
        simp [xb0, Array.repeat]
      rw [hdrop_rep, leBytesNat_replicate_zero, Nat.mul_zero, Nat.add_zero, hsub_val, hb_val]
      have hdiff : b_end.val - lo.val * 5 = 5 := by omega
      rw [hdiff]
    obtain ⟨poly1, hinner, hpoly1⟩ :=
      simple_bit_unpack_inner_spec x v_off (by omega) 0#usize (by decide) poly (fun j hj => by simp at hj)
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) poly1
    refine ⟨res, ?_, ?_⟩
    · have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Std.Usize) =
          ok { start := 0#usize, «end» := 4#usize } := rfl
      have hstep : ml_dsa.encode.simple_bit_unpack_loop0.body bytes 4#usize 5#usize 1023#u128
          { start := lo, «end» := 64#usize } poly = ok (cont ({ start := lo', «end» := 64#usize }, poly1)) := by
        have bind_step : ∀ {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β},
            m = ok a → f a = r → (m >>= f) = r := fun hm hf => by rw [hm]; exact (bind_ok _ _).trans hf
        unfold ml_dsa.encode.simple_bit_unpack_loop0.body
        apply bind_step hnext
        apply bind_step hv_ok
        apply bind_step hb_ok
        apply bind_step hmut
        apply bind_step hbe_ok
        apply bind_step hsub
        apply bind_step hcopy_s
        apply bind_step (show lift (core.num.U128.from_le_bytes xb1) = ok x from rfl)
        apply bind_step hiter
        apply bind_step hinner
        rfl
      unfold ml_dsa.encode.simple_bit_unpack_loop0
      rw [loop]
      dsimp only
      rw [hstep, bind_ok]
      exact hloop
    · intro k hk
      have hres := hget k hk
      split_ifs at hres ⊢ with h1 h2 h3
      · exact hres
      · have hk_range : v_off.val ≤ k ∧ k < v_off.val + 4 := by omega
        have hp1 := hpoly1 k hk
        simp only [hk_range, ↓reduceIte] at hp1
        rw [hres, hp1, hx_val]
        have hdiv : k / 4 = lo.val := by omega
        have hmod : k - v_off.val = k % 4 := by omega
        rw [hdiv, hmod]
      · omega
      · have hk_nrange : ¬ (v_off.val ≤ k ∧ k < v_off.val + 4) := by omega
        have hp1 := hpoly1 k hk
        simp only [hk_nrange, ↓reduceIte] at hp1
        rw [hres, hp1]

/-- Extracted `simple_bit_unpack` (10-bit, ML-DSA `t1`) agrees coefficient-by-coefficient with
    VCVio's `MLDSA.Concrete.polyT1Unpack`. -/
theorem simple_bit_unpack_refines_vcvio (bytes : Array Std.U8 320#usize) :
    ∃ p : module_lattice.algebra.Polynomial,
      ml_dsa.encode.simple_bit_unpack bytes = ok p ∧
      toVcvioPoly p = MLDSA.Concrete.polyT1Unpack (arrayToByteArray bytes) ∧
      (∀ k, (hk : k < 256) → (p.val[k]'(by rw [p.property]; exact hk)).val < 1024) := by
  have h10_u : typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.USIZE = 10#usize := by
    unfold typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h10_32 : typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.U32 = 10#u32 := by
    unfold typenum.uint.UInt_80.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  have h4_u : typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE = 4#usize := by
    unfold typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hpoly0 : ∃ p0 : module_lattice.algebra.Polynomial,
      module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default = ok p0 := by
    unfold module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default
    exact ⟨Array.repeat 256#usize 0#u32, by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨p0, hp0⟩ := hpoly0
  obtain ⟨p, hloop, hp_get⟩ := simple_bit_unpack_outer_spec bytes 0#usize (by decide) p0
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold ml_dsa.encode.simple_bit_unpack
    rw [h10_u, h10_32, h4_u]
    have hmul : (10#usize * 4#usize : Result Std.Usize) = ok 40#usize := by
      obtain ⟨r, hr, hrv⟩ := usize_mul_ok 10#usize 4#usize (by scalar_tac)
      have : r = 40#usize := UScalar.eq_of_val_eq (by simpa using hrv)
      simpa [this] using hr
    have hdiv_ok : ∀ (a b : Std.Usize), b.val ≠ 0 → ∃ r, (a / b : Result Std.Usize) = ok r ∧ r.val = a.val / b.val := by
      intro a b hb
      change ∃ r, UScalar.div a b = ok r ∧ r.val = a.val / b.val
      unfold UScalar.div
      split_ifs with h0
      · exact ⟨_, rfl, by change (a.bv.udiv b.bv).toNat = a.bv.toNat / b.bv.toNat; exact BitVec.toNat_udiv⟩
      · exfalso; apply hb
        have hbeq : b.bv = 0 := by simpa using h0
        change b.bv.toNat = 0; rw [hbeq]; rfl
    have hdiv1 : (40#usize / 8#usize : Result Std.Usize) = ok 5#usize := by
      obtain ⟨r, hr, hrv⟩ := hdiv_ok 40#usize 8#usize (by decide)
      have : r = 5#usize := UScalar.eq_of_val_eq (by simpa using hrv)
      simpa [this] using hr
    have hdiv2 : (256#usize / 4#usize : Result Std.Usize) = ok 64#usize := by
      obtain ⟨r, hr, hrv⟩ := hdiv_ok 256#usize 4#usize (by decide)
      have : r = 64#usize := UScalar.eq_of_val_eq (by simpa using hrv)
      simpa [this] using hr
    have hshl : (1#u128 <<< 10#u32 : Result Std.U128) = ok 1024#u128 := by
      change UScalar.shiftLeft_UScalar 1#u128 10#u32 = ok 1024#u128
      unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft; simp; apply UScalar.eq_of_val_eq; decide
    have hsub : (1024#u128 - 1#u128 : Result Std.U128) = ok 1023#u128 := by
      change UScalar.sub 1024#u128 1#u128 = ok 1023#u128
      unfold UScalar.sub; simp; apply UScalar.eq_of_val_eq; decide
    have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 64#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 64#usize } := rfl
    simp only [hmul, hdiv1, hdiv2, hshl, hsub, hp0, hiter, bind_ok]
    exact hloop
  · apply Vector.ext
    intro i hi
    have hpi := hp_get i hi
    have h0 : (0#usize).val = 0 := rfl
    rw [h0] at hpi
    simp only [Nat.zero_mul, Nat.zero_le, ↓reduceIte] at hpi
    have hwidth : simpleWidth (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1) = 10 := by decide
    have hlen_bits : (i + 1) * simpleWidth (2 ^ (Nat.log2 (modulus - 1) + 1 - droppedBits) - 1) ≤
        (arrayToByteArray bytes).size * 8 := by
      rw [hwidth, arrayToByteArray_size]
      have hi256 : i < 256 := hi
      change (i + 1) * 10 ≤ 320 * 8; omega
    change (toVcvioPoly p).get ⟨i, hi⟩ = (polyT1Unpack (arrayToByteArray bytes)).get ⟨i, hi⟩
    have hlhs : (toVcvioPoly p).get ⟨i, hi⟩ = ((p.val[i]'(by rw [p.property]; exact hi)).val : Coeff) := by
      unfold toVcvioPoly; exact Vector.get_ofFn _ ⟨i, hi⟩
    rw [hlhs, MLDSA.Concrete.polyT1Unpack,
        MlDsaExtracted.VcvioEncodingBridge.simpleBitUnpackPoly_get _ _ ⟨i, hi⟩ hlen_bits]
    apply congrArg (fun n : Nat => (n : Coeff))
    rw [hpi, show (1024 : Nat) = 2 ^ 10 from by norm_num, ← ofDigits_two_bits]
    rw [hwidth]
    apply congrArg (Nat.ofDigits 2)
    apply congrArg List.ofFn
    funext ⟨j, hj10⟩
    have hi256 : i < 256 := hi
    have hbyte_idx : (i * 10 + j) / 8 < 320 := by omega
    rw [getByteD_arrayToByteArray bytes ((i * 10 + j) / 8) hbyte_idx]
    have hbit_pos : (10 * (i % 4) + j) / 8 < ((bytes.val.drop ((i / 4) * 5)).take 5).length := by
      rw [List.length_take, List.length_drop, bytes.property]; change (10 * (i % 4) + j) / 8 < min 5 (320 - i / 4 * 5); omega
    rw [leBytesNat_bit _ _ hbit_pos]
    have hidx_eq : (i / 4) * 5 + (10 * (i % 4) + j) / 8 = (i * 10 + j) / 8 := by omega
    have hrem_eq : (10 * (i % 4) + j) % 8 = (i * 10 + j) % 8 := by omega
    have hget_eq : ((bytes.val.drop ((i / 4) * 5)).take 5)[(10 * (i % 4) + j) / 8]'hbit_pos =
        bytes.val[(i * 10 + j) / 8]'(by rw [bytes.property]; exact hbyte_idx) := by
      simp [List.getElem_take, List.getElem_drop, hidx_eq]
    rw [hget_eq, hrem_eq]
    unfold MlDsaExtracted.VcvioEncodingBridge.byteBit
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, u8ToByte_toNat]
    have hsh : ((i * 10 + j) % 8).toUInt8.toNat % 8 = (i * 10 + j) % 8 := by
      have hm : (i * 10 + j) % 8 < 8 := Nat.mod_lt _ (by omega)
      have hto : ((i * 10 + j) % 8).toUInt8.toNat = (i * 10 + j) % 8 := by
        rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hto, Nat.mod_eq_of_lt hm]
    rw [hsh, Nat.shiftRight_eq_div_pow, show (1 : UInt8).toNat = 1 from rfl,
        show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · intro k hk
    have hpk := hp_get k hk
    have h0 : (0#usize).val = 0 := rfl
    rw [h0] at hpk
    simp only [Nat.zero_mul, Nat.zero_le, ↓reduceIte] at hpk
    rw [hpk]
    exact Nat.mod_lt _ (by omega)

/-! ## Public key decoding (`decode_t1`, `ml_dsa_65_vk_try_from`) -/

theorem bind_step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hm : m = ok a) (hf : f a = r) : (m >>= f) = r := by
  rw [hm]; exact (bind_ok a f).trans hf

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  unfold Result ok at h
  exact Data.Coinductive.ret_inj.mp h

theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  unfold Result at m f h ⊢
  unfold ok at h ⊢
  change Data.Coinductive.ITree.bind m f = Data.Coinductive.ITree.ret y at h
  rw [Data.Coinductive.ITree.bind.eq_def] at h
  split at h
  · rename_i r hr
    refine ⟨r, ?_, h⟩
    have hm : m = Data.Coinductive.ITree.fold (Data.Coinductive.ITree.unfold m) :=
      (Data.Coinductive.ITree.unfold_fold m).symm
    rw [hm, hr]; rfl
  · exact absurd h.symm Data.Coinductive.not_ret_div
  · exact absurd h.symm Data.Coinductive.not_vis_ret

private theorem cloneListLen_ok {α : Type} (l : List α) :
    Aeneas.Std.Mono.cloneListLen (fun x : α => ok x) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    unfold Aeneas.Std.Mono.cloneListLen
    rw [bind_ok, ih, bind_ok]

theorem ha_clone_u8_ok {N : Usize} (a : Array Std.U8 N) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  simp only [Aeneas.Std.Mono.ha_clone, Aeneas.Std.Mono.MonoClone.clone]
  rw [cloneListLen_ok, bind_ok]
  congr 1
  apply (Array.eq_iff _ _).mpr
  exact Array.from_val _ _

theorem ha_as_mut_slice_copy_ok {N : Usize} (a : Array Std.U8 N) (sub : Slice Std.U8)
    (hlen : sub.val.length = N.val) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Array Std.U8 N),
      Aeneas.Std.Mono.ha_as_mut_slice a = ok (s, back) ∧
      Aeneas.Std.Mono.slice_copy_from_slice s sub = ok sub ∧
      (back sub).val = sub.val := by
  refine ⟨a.to_slice, a.from_slice, rfl, ?_, ?_⟩
  · unfold Aeneas.Std.Mono.slice_copy_from_slice core.slice.Slice.copy_from_slice
    have hlen_eq : a.to_slice.len = sub.len := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, Slice.from_val, a.property, hlen]
    simp only [hlen_eq, ↓reduceIte]
  · unfold Array.from_slice
    rw [dif_pos hlen]
    exact Array.from_val _ _

theorem sliceByteArray_arrayToByteArray {N M : Usize} (a : Array Std.U8 N)
    (off : Nat) (hbound : off + M.val ≤ N.val) :
    sliceByteArray (arrayToByteArray a) off M.val =
      arrayToByteArray (Array.from ((a.val.drop off).take M.val) (by
        rw [List.length_take, List.length_drop, a.property]; omega) : Array Std.U8 M) := by
  unfold sliceByteArray arrayToByteArray
  congr 1
  apply _root_.Array.ext
  · simp [List.length_take, List.length_drop, a.property]; omega
  · intro j hj1 hj2
    have hj : j < M.val := by simpa using hj1
    simp only [_root_.Array.getElem_ofFn, Array.from_val]
    have hidx : off + j < (ByteArray.mk (a.val.map u8ToByte).toArray).size := by
      simp [ByteArray.size, a.property]; omega
    have hget : (ByteArray.mk (a.val.map u8ToByte).toArray)[off + j]? =
        some (u8ToByte (a.val[off + j]'(by rw [a.property]; omega))) := by
      have hsz : off + j < (a.val.map u8ToByte).toArray.size := by simp [a.property]; omega
      change (ByteArray.mk (a.val.map u8ToByte).toArray).data[off + j]? = _
      rw [_root_.Array.getElem?_eq_getElem hsz]
      simp
    rw [hget]
    simp [List.getElem_take, List.getElem_drop]

private theorem simple_bit_unpack_vec_loop_spec (enc : Array Std.U8 1920#usize)
    (lo : Usize) (hlo : lo.val ≤ 6) (out : module_lattice.algebra.Vector_2) :
    ∃ res : module_lattice.algebra.Vector_2,
      ml_dsa.encode.simple_bit_unpack_vec_loop { start := lo, «end» := 6#usize } enc 320#usize out = ok res ∧
      (∀ i, (hi : i < 6) →
        if lo.val ≤ i then
          toVcvioPoly (res.val[i]'(by rw [res.property]; exact hi)) =
            MLDSA.Concrete.polyT1Unpack (sliceByteArray (arrayToByteArray enc) (i * 320) 320) ∧
          (∀ k (hk : k < 256), ((res.val[i]'(by rw [res.property]; exact hi)).val[k]'(by rw [(res.val[i]'_).property]; exact hk)).val < 1024)
        else
          res.val[i]'(by rw [res.property]; exact hi) = out.val[i]'(by rw [out.property]; exact hi)) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = 6 - lo.val) (hlo : lo.val ≤ 6)
      (out : module_lattice.algebra.Vector_2),
      ∃ res : module_lattice.algebra.Vector_2,
        ml_dsa.encode.simple_bit_unpack_vec_loop { start := lo, «end» := 6#usize } enc 320#usize out = ok res ∧
        (∀ i, (hi : i < 6) →
          if lo.val ≤ i then
            toVcvioPoly (res.val[i]'(by rw [res.property]; exact hi)) =
              MLDSA.Concrete.polyT1Unpack (sliceByteArray (arrayToByteArray enc) (i * 320) 320) ∧
            (∀ k (hk : k < 256), ((res.val[i]'(by rw [res.property]; exact hi)).val[k]'(by rw [(res.val[i]'_).property]; exact hk)).val < 1024)
          else
            res.val[i]'(by rw [res.property]; exact hi) = out.val[i]'(by rw [out.property]; exact hi)) by
    exact this (6 - lo.val) lo rfl hlo out
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo out
    have hge : ¬ lo.val < (6#usize).val := by change ¬ lo.val < 6; omega
    refine ⟨out, ?_, fun i hi => by split_ifs <;> [omega; rfl]⟩
    unfold ml_dsa.encode.simple_bit_unpack_vec_loop
    rw [loop]
    unfold ml_dsa.encode.simple_bit_unpack_vec_loop.body
    simp [range_next_ge lo 6#usize hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo out
    have hlt : lo.val < (6#usize).val := by change lo.val < 6; omega
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 6#usize hlt
    obtain ⟨off, hoff_ok, hoff_val⟩ := usize_mul_ok lo 320#usize (by scalar_tac)
    obtain ⟨off_end, hoe_ok, hoe_val⟩ := usize_add_ok off 320#usize (by scalar_tac)
    have h320 : (320#usize).val = 320 := rfl
    rw [h320] at hoff_val hoe_val
    let pe0 : Array Std.U8 320#usize := Array.repeat 320#usize 0#u8
    have hdef : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 320#usize)) = ok pe0 := by
      simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, pe0]
    obtain ⟨sub, hsub, hsub_val⟩ := array_index_range_ok enc off off_end (by omega) (by change off_end.val ≤ 1920; omega)
    have hsub_len : sub.val.length = (320#usize).val := by
      rw [hsub_val, List.length_take, List.length_drop, enc.property]
      change min (off_end.val - off.val) (1920 - off.val) = 320; omega
    obtain ⟨s_dst, back, hmut, hcopy_s, hback_val⟩ := ha_as_mut_slice_copy_ok pe0 sub hsub_len
    let pe1 : Array Std.U8 320#usize := back sub
    obtain ⟨p, hp_ok, hp_eq, hp_lt⟩ := simple_bit_unpack_refines_vcvio pe1
    have hlo6 : lo.val < out.val.length := by rw [out.property]; change lo.val < 6; omega
    let out1 : module_lattice.algebra.Vector_2 :=
      Array.from (out.val.set lo.val p) (by rw [List.length_set]; exact out.property)
    have hidx_mut : Aeneas.Std.Mono.ha_index_mut_usize out lo =
        ok (out.val[lo.val]'hlo6, fun v => Array.from (out.val.set lo.val v) (by rw [List.length_set]; exact out.property)) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      have hget' : out[lo]? = some (out.val[lo.val]'hlo6) := by
        change out.val[lo.val]? = _; exact List.getElem?_eq_getElem hlo6
      rw [hget']
      exact (bind_ok _ _).trans (by
        apply congrArg ok
        apply Prod.ext rfl
        funext v; apply (Array.eq_iff _ _).mpr; simp [Array.set, Array.from_val])
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) out1
    refine ⟨res, ?_, ?_⟩
    · have hstep : ml_dsa.encode.simple_bit_unpack_vec_loop.body enc 320#usize
          { start := lo, «end» := 6#usize } out = ok (cont ({ start := lo', «end» := 6#usize }, out1)) := by
        unfold ml_dsa.encode.simple_bit_unpack_vec_loop.body
        apply bind_step hnext
        apply bind_step hoff_ok
        apply bind_step hdef
        apply bind_step hmut
        apply bind_step hoe_ok
        apply bind_step hsub
        apply bind_step hcopy_s
        apply bind_step hp_ok
        apply bind_step hidx_mut
        rfl
      unfold ml_dsa.encode.simple_bit_unpack_vec_loop
      rw [loop]
      dsimp only
      rw [hstep, bind_ok]
      exact hloop
    · intro i hi
      have hres := hget i hi
      split_ifs at hres ⊢ with h1 h2 h3
      · exact hres
      · have hieq : i = lo.val := by omega
        rw [hres]
        have hset : out1.val[i]'(by rw [out1.property]; exact hi) = p := by
          simp [out1, hieq, List.getElem_set_self]
        rw [hset]
        refine ⟨?_, hp_lt⟩
        rw [hp_eq, hieq]
        apply congrArg MLDSA.Concrete.polyT1Unpack
        rw [show sliceByteArray (arrayToByteArray enc) (lo.val * 320) 320 =
              sliceByteArray (arrayToByteArray enc) (lo.val * 320) (320#usize).val from rfl,
            sliceByteArray_arrayToByteArray (M := 320#usize) enc (lo.val * 320) (by change lo.val * 320 + 320 ≤ 1920; omega)]
        apply congrArg arrayToByteArray
        apply (Array.eq_iff _ _).mpr
        rw [hback_val, hsub_val, hoff_val, Array.from_val]
        have hdiff : off_end.val - lo.val * 320 = 320 := by omega
        rw [hdiff]; rfl
      · omega
      · rw [hres]
        have hne : lo.val ≠ i := by omega
        simp [out1, List.getElem_set_ne hne]

/-- Extracted `decode_t1` for ML-DSA-65 agrees with VCVio's polynomial vector unpacking. -/
theorem decode_t1_refines_vcvio (enc : Array Std.U8 1920#usize) :
    ∃ t1 : module_lattice.algebra.Vector_2,
      ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t1 ∧
      toVcvioT1 t1 = Vector.ofFn (fun i : Fin MLDSA.mldsa65.k =>
        MLDSA.Concrete.polyT1Unpack (sliceByteArray (arrayToByteArray enc)
          (i.val * MLDSA.Concrete.polyT1PackedBytes) MLDSA.Concrete.polyT1PackedBytes)) := by
  have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h320 : typenum.uint.UInt_109.Insts.TypenumMarker_traitsUnsigned.USIZE = 320#usize := by
    unfold typenum.uint.UInt_109.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hout0 : ∃ v0 : module_lattice.algebra.Vector_2,
      module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default = ok v0 := by
    unfold module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default
    exact ⟨Array.repeat 6#usize (Array.repeat 256#usize 0#u32),
      by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨v0, hv0⟩ := hout0
  obtain ⟨t1, hloop, ht1_get⟩ := simple_bit_unpack_vec_loop_spec enc 0#usize (by decide) v0
  refine ⟨t1, ?_, ?_⟩
  · unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1
      ml_dsa.encode.simple_bit_unpack_vec
    rw [h6, h320]
    have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 6#usize } := rfl
    apply bind_step hv0
    apply bind_step hiter
    exact hloop
  · apply Vector.ext
    intro i hi
    have hi6 : i < 6 := hi
    have hti := ht1_get i hi6
    have h0 : (0#usize).val = 0 := rfl
    rw [h0] at hti
    simp only [Nat.zero_le, ↓reduceIte] at hti
    change (toVcvioT1 t1).get ⟨i, hi⟩ =
      (Vector.ofFn (fun j : Fin MLDSA.mldsa65.k =>
        MLDSA.Concrete.polyT1Unpack (sliceByteArray (arrayToByteArray enc)
          (j.val * MLDSA.Concrete.polyT1PackedBytes) MLDSA.Concrete.polyT1PackedBytes))).get ⟨i, hi⟩
    have hlhs : (toVcvioT1 t1).get ⟨i, hi⟩ = toVcvioPoly (t1.val[i]'(by rw [t1.property]; exact hi6)) := by
      unfold toVcvioT1; exact Vector.get_ofFn _ ⟨i, hi6⟩
    rw [hlhs, Vector.get_ofFn]
    exact hti.1

theorem decode_t1_lt_1024 (enc : Array Std.U8 1920#usize) (t1 : module_lattice.algebra.Vector_2)
    (h : ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t1) :
    ∀ (r : Fin 6) (j : Fin 256),
      ((t1.val[r.val]'(by rw [t1.property]; exact r.isLt)).val[j.val]'(by rw [(t1.val[r.val]'_).property]; exact j.isLt)).val < 1024 := by
  have h6 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h320 : typenum.uint.UInt_109.Insts.TypenumMarker_traitsUnsigned.USIZE = 320#usize := by
    unfold typenum.uint.UInt_109.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hout0 : ∃ v0 : module_lattice.algebra.Vector_2,
      module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default = ok v0 := by
    unfold module_lattice.algebra.Vector_2.Insts.CoreDefaultDefault.default
    exact ⟨Array.repeat 6#usize (Array.repeat 256#usize 0#u32),
      by simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  obtain ⟨v0, hv0⟩ := hout0
  obtain ⟨t1', hloop, ht1_get⟩ := simple_bit_unpack_vec_loop_spec enc 0#usize (by decide) v0
  have hdec : ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 enc = ok t1' := by
    unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 ml_dsa.encode.simple_bit_unpack_vec
    rw [h6, h320]
    have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 6#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 6#usize } := rfl
    apply bind_step hv0; apply bind_step hiter; exact hloop
  rw [hdec] at h; simp only [ok.injEq] at h; subst h
  intro r j
  have hti := ht1_get r.val r.isLt
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at hti; simp only [Nat.zero_le, ↓reduceIte] at hti
  exact hti.2 j.val j.isLt

/-- Extracted `ml_dsa_65_vk_try_from` rejects every byte slice whose length is not 1952,
    matching `MLDSA.Concrete.pkDecodeChecked mldsa65`. -/
theorem ml_dsa_65_vk_try_from_bad_len (s : Slice Std.U8) (hne : s.val.length ≠ 1952) :
    ml_dsa_65_vk_try_from s = ok none ∧
    MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray s) = none := by
  constructor
  · unfold ml_dsa_65_vk_try_from ArrayU81952.Insts.CoreConvertTryFromSharedSliceU8.try_from
    have hne' : s.val.length ≠ (1952#usize).val := hne
    rw [dite_eq_right (fun h => absurd h hne')]
    exact bind_ok _ _
  · apply MLDSA.Concrete.pkDecodeChecked_eq_none_of_size_ne
    rw [sliceToByteArray_size]
    exact hne

/-- Whenever extracted `ml_dsa_65_vk_try_from` succeeds with `ok (some vk)`, VCVio's
    `pkDecodeChecked mldsa65` returns `some (rho, t1)` with the exact same `rho` and `t1`. -/
theorem ml_dsa_65_vk_try_from_some_refines_vcvio (s : Slice Std.U8)
    (vk : ml_dsa.verifying.VerifyingKey_1)
    (h : ml_dsa_65_vk_try_from s = ok (some vk)) :
    MLDSA.Concrete.pkDecodeChecked MLDSA.mldsa65 (sliceToByteArray s) =
      some (arrayToBytes vk.rho, toVcvioT1 vk.t1.inner) := by
  unfold ml_dsa_65_vk_try_from ArrayU81952.Insts.CoreConvertTryFromSharedSliceU8.try_from at h
  split_ifs at h with hlen
  · simp only [bind_ok] at h
    let enc : Array Std.U8 1952#usize := Array.from s.val hlen
    have henc_val : enc.val = s.val := Array.from_val _ _
    have hba : sliceToByteArray s = arrayToByteArray enc := by
      simp [sliceToByteArray, arrayToByteArray, henc_val]
    have hsz : (sliceToByteArray s).size = MLDSA.mldsa65.publicKeyBytes := by
      rw [sliceToByteArray_size]; exact hlen
    rw [MLDSA.Concrete.pkDecodeChecked_eq_some_of_size_eq _ _ hsz, hba]
    unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.decode at h
    unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.split_vk at h
    unfold hybrid_array.Array_3U8UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B0B1B0B0B0B0B0.split_ref
      haSplitRef at h
    simp only [bind_ok] at h
    let rho : Array Std.U8 32#usize := Array.from (enc.val.take 32) (by rw [List.length_take, enc.property]; decide)
    let t1_enc : Array Std.U8 1920#usize := Array.from (enc.val.drop 32) (by rw [List.length_drop, enc.property]; decide)
    obtain ⟨t1, ht1_ok, ht1_eq⟩ := decode_t1_refines_vcvio t1_enc
    change (do
      let vk' ← (do
        let t1' ← ml_dsa.MlDsa65.Insts.Ml_dsaParamVerifyingKeyParams.decode_t1 t1_enc
        let ss ← ml_dsa.crypto.ShakeState.Insts.CoreDefaultDefault.default
        let s1 ← Aeneas.Std.Mono.ha_as_slice enc
        let ss1 ← ml_dsa.crypto.ShakeStateShake136.absorb ss s1
        let (tr, _) ← ml_dsa.crypto.ShakeStateShake136.squeeze_new ss1
        let a ← Aeneas.Std.Mono.ha_clone rho
        ml_dsa.verifying.VerifyingKey_1MlDsa65.new_expand_a a t1' tr)
      ok (some vk')) = ok (some vk) at h
    rw [ht1_ok, bind_ok] at h
    obtain ⟨vk', hss, hvk_some⟩ := bind_eq_ok h
    have hvk_eq : vk' = vk := by
      have : some vk' = some vk := ok_inj hvk_some
      cases this; rfl
    subst hvk_eq
    have hfields : vk'.rho = rho ∧ vk'.t1.inner = t1 := by
      obtain ⟨ss, _, hss⟩ := bind_eq_ok hss
      obtain ⟨s1, _, hss⟩ := bind_eq_ok hss
      obtain ⟨ss1, _, hss⟩ := bind_eq_ok hss
      obtain ⟨⟨tr, _⟩, _, hss⟩ := bind_eq_ok hss
      obtain ⟨a, ha_eq, hss⟩ := bind_eq_ok hss
      have ha_rho : a = rho := ok_inj (ha_eq.symm.trans (ha_clone_u8_ok rho))
      subst ha_rho
      unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.new_expand_a at hss
      obtain ⟨srho, _, hss⟩ := bind_eq_ok hss
      obtain ⟨A_hat, _, hss⟩ := bind_eq_ok hss
      unfold ml_dsa.verifying.VerifyingKey_1MlDsa65.new at hss
      obtain ⟨pv, _, hss⟩ := bind_eq_ok hss
      unfold module_lattice.maybe_box.MaybeBox_7Vector_2BaseFieldUInt_9UInt_10UInt_5UTermB1B1B0.new
        module_lattice.maybe_box.MaybeBox_8PrecomputedValues_1MlDsa65.new at hss
      simp only [bind_ok] at hss
      have hmk := ok_inj hss
      cases hmk
      exact ⟨rfl, rfl⟩
    rw [hfields.1, hfields.2, ht1_eq]
    apply congrArg some
    rw [MlDsaExtracted.VcvioEncodingBridge.pkDecode_eq]
    apply Prod.ext
    · apply Vector.ext
      intro i hi
      change (byteArrayToVector (arrayToByteArray enc) 0 32).get ⟨i, hi⟩ =
        (arrayToBytes rho).get ⟨i, hi⟩
      unfold byteArrayToVector arrayToBytes arrayToByteArray
      rw [Vector.get_ofFn]
      have hsz' : i < (enc.val.map u8ToByte).toArray.size := by
        simp [enc.property]; change i < 1952; omega
      have hget : (ByteArray.mk (enc.val.map u8ToByte).toArray)[0 + i]? =
          some (u8ToByte (enc.val[i]'(by rw [enc.property]; change i < 1952; omega))) := by
        change (ByteArray.mk (enc.val.map u8ToByte).toArray).data[0 + i]? = _
        simp only [Nat.zero_add, _root_.Array.getElem?_eq_getElem hsz', List.getElem_toArray,
                   List.getElem_map]
      rw [hget]
      simp [rho, Array.from_val, List.getElem_take]
    · apply Vector.ext
      intro i hi
      change (Vector.ofFn fun j : Fin MLDSA.mldsa65.k =>
          polyT1Unpack (sliceByteArray (sliceByteArray (arrayToByteArray enc) 32 (MLDSA.mldsa65.k * polyT1PackedBytes))
            (j.val * polyT1PackedBytes) polyT1PackedBytes)).get ⟨i, hi⟩ =
        (Vector.ofFn fun j : Fin MLDSA.mldsa65.k =>
          polyT1Unpack (sliceByteArray (arrayToByteArray t1_enc)
            (j.val * polyT1PackedBytes) polyT1PackedBytes)).get ⟨i, hi⟩
      rw [Vector.get_ofFn, Vector.get_ofFn]
      apply congrArg polyT1Unpack
      have hs : sliceByteArray (arrayToByteArray enc) 32 (MLDSA.mldsa65.k * polyT1PackedBytes) =
          arrayToByteArray t1_enc := by
        change sliceByteArray (arrayToByteArray enc) 32 (1920#usize).val = arrayToByteArray t1_enc
        rw [sliceByteArray_arrayToByteArray (M := 1920#usize) enc 32 (by decide)]
        apply congrArg arrayToByteArray
        apply (Array.eq_iff _ _).mpr
        simp only [t1_enc, Array.from_val]
        rw [List.take_of_length_le (by rw [List.length_drop, enc.property]; decide)]
      rw [hs]
  · simp [bind_ok] at h

end MlDsaExtracted.DecodeSpec

