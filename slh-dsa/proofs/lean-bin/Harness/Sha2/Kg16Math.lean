/-
The SHA2 `n = 16` tweakable hashes as compressions from the seed state: `F`, `PRF`, `H` and `T`
of FIPS 205 §11.2.1 are `Trunc_16` of one or more compressions starting from
`seedSt PK.seed = compress(H0, PK.seed ‖ 0⁴⁸)`, and the compressed address splits as its first
18 bytes and the big-endian hash address.
-/
import Harness.Sha2.Kg16Base
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg16
open Harness.Sha2.Sched Harness.Sha2.SF256

theorem toByte_zero (n : Nat) : Spec.toByte 0 n = List.replicate n 0#8 := by
  simp only [Spec.toByte, Nat.zero_shiftRight]
  rw [List.map_const', List.length_range]

theorem toByte_length (x n : Nat) : (Spec.toByte x n).length = n := by
  simp [Spec.toByte]

/-- Padding a message after one 64-byte block already hashed. -/
theorem pad_seed (A m : List (BitVec 8)) (hA : A.length = 64) :
    Spec.SHA256.pad (A ++ m) = A ++ padFrom 64 m := by
  simp only [Spec.SHA256.pad, padFrom, List.length_append, hA, List.append_assoc]
  rw [show (64 + m.length) % 64 = m.length % 64 by omega]

theorem drop_len_append {α : Type} (l1 l2 : List α) (n i : Nat) (h : l1.length = n) :
    (l1 ++ l2).drop (n + i) = l2.drop i := by
  subst h; rw [List.drop_append]; simp

theorem blockAt_cons (A P : List (BitVec 8)) (hA : A.length = 64) (k : Nat) :
    Spec.SHA256.blockAt (A ++ P) (k + 1) = Spec.SHA256.blockAt P k := by
  simp only [Spec.SHA256.blockAt]
  rw [show 64 * (k + 1) = 64 + 64 * k by omega, drop_len_append _ _ _ _ hA]

theorem blockAt_zero (A P : List (BitVec 8)) (hA : A.length = 64) :
    Spec.SHA256.blockAt (A ++ P) 0 = A := by
  simp only [Spec.SHA256.blockAt, Nat.mul_zero, List.drop_zero]
  exact List.take_left' hA

/-- SHA-256 of a message whose first block is `A`: the rest hashed from `compress H0 A`. -/
theorem sha256_seed (A m : List (BitVec 8)) (hA : A.length = 64) :
    Spec.sha256 (A ++ m) = sha256From (Spec.SHA256.compress Spec.SHA256.H0 A) 64 m := by
  simp only [Spec.sha256, Spec.SHA256.sha256, sha256From, foldB, digest]
  rw [pad_seed A m hA, List.length_append, hA,
    show (64 + (padFrom 64 m).length) / 64 = (padFrom 64 m).length / 64 + 1 by omega,
    List.range_succ_eq_map, List.foldl_cons, List.foldl_map, blockAt_zero _ _ hA]
  simp only [blockAt_cons _ _ hA]

/-- A message that pads to one block. -/
theorem sha256From_one (st : List (BitVec 32)) (pre : Nat) (m : List (BitVec 8))
    (h : (padFrom pre m).length = 64) :
    sha256From st pre m = digest (Spec.SHA256.compress st (padFrom pre m)) := by
  simp only [sha256From, foldB, h, Nat.reduceDiv, List.range_one, List.foldl_cons, List.foldl_nil,
    Spec.SHA256.blockAt, Nat.mul_zero, List.drop_zero]
  rw [List.take_of_length_le (by omega)]

theorem toByte816 : Spec.toByte (8 * 102) 8 = List.replicate 6 0#8 ++ [0x03#8, 0x30#8] := by
  decide

theorem toByte944 : Spec.toByte (8 * 118) 8 = List.replicate 6 0#8 ++ [0x03#8, 0xb0#8] := by
  decide

theorem padFrom_short (ac m : List (BitVec 8)) (hac : ac.length = 22) (hm : m.length = 16) :
    padFrom 64 (ac ++ m) = shortBlk ac m := by
  simp only [padFrom, shortBlk, List.length_append, hac, hm, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceSub]
  rw [toByte816, show List.replicate 23 (0#8) = List.replicate 17 0#8 ++ List.replicate 6 0#8 from by decide]
  simp only [List.append_assoc]

theorem padFrom_pair (ac l r : List (BitVec 8)) (hac : ac.length = 22) (hl : l.length = 16)
    (hr : r.length = 16) :
    padFrom 64 (ac ++ l ++ r) = pairBlk ac l r := by
  simp only [padFrom, pairBlk, List.length_append, hac, hl, hr, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceSub]
  rw [toByte944, show List.replicate 7 (0#8) = List.replicate 1 0#8 ++ List.replicate 6 0#8 from by decide]
  simp only [List.append_assoc]

theorem shortBlk_length (ac m : List (BitVec 8)) (hac : ac.length = 22) (hm : m.length = 16) :
    (shortBlk ac m).length = 64 := by
  simp [shortBlk, hac, hm]

theorem pairBlk_length (ac l r : List (BitVec 8)) (hac : ac.length = 22) (hl : l.length = 16)
    (hr : r.length = 16) : (pairBlk ac l r).length = 64 := by
  simp [pairBlk, hac, hl, hr]

theorem trunc16_length (st : List (BitVec 32)) (h : st.length = 8) : (trunc16 st).length = 16 := by
  simp [trunc16, digest, toByte_length, List.map_const', h]

theorem compress_length (st : List (BitVec 32)) (b : List (BitVec 8)) :
    (Spec.SHA256.compress st b).length = 8 := by
  simp [Spec.SHA256.compress]

theorem adrs_compress_length (a : Spec.Adrs) : a.compress.length = 22 := by
  simp [Spec.Adrs.compress, Spec.Adrs.bytes, toByte_length]

theorem adc_length (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    (adc layer tree typ kp w2 w3).length = 22 := adrs_compress_length _

/-- The seed prefix `PK.seed ‖ toByte(0, 48)` is one block. -/
theorem seed_prefix (pk x : List (BitVec 8)) (hpk : pk.length = 16) :
    Spec.sha256 (pk ++ Spec.toByte 0 (64 - 16) ++ x) = sha256From (seedSt pk) 64 x := by
  rw [toByte_zero, List.append_assoc]
  rw [← List.append_assoc pk]
  exact sha256_seed _ x (by simp [hpk])

/-- `F`/`PRF` for SHA2 with `n = 16`: one short block from the seed state. -/
theorem sha2_short (pk : List (BitVec 8)) (a : Spec.Adrs) (m : List (BitVec 8))
    (hpk : pk.length = 16) (hm : m.length = 16) :
    (Spec.sha256 (pk ++ Spec.toByte 0 (64 - 16) ++ a.compress ++ m)).take 16 =
      trunc16 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress m)) := by
  have hac := adrs_compress_length a
  rw [List.append_assoc _ a.compress, seed_prefix _ _ hpk,
    sha256From_one _ _ _ (by rw [padFrom_short _ _ hac hm]; exact shortBlk_length _ _ hac hm),
    padFrom_short _ _ hac hm]
  rfl

theorem F_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (pk : List (BitVec 8))
    (a : Spec.Adrs) (m : List (BitVec 8)) (hpk : pk.length = 16) (hm : m.length = 16) :
    Spec.F p pk a m = trunc16 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress m)) := by
  simp only [Spec.F, hf, hn]
  exact sha2_short pk a m hpk hm

theorem PRF_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (pk sk : List (BitVec 8))
    (a : Spec.Adrs) (hpk : pk.length = 16) (hsk : sk.length = 16) :
    Spec.PRF p pk sk a = trunc16 (Spec.SHA256.compress (seedSt pk) (shortBlk a.compress sk)) := by
  simp only [Spec.PRF, hf, hn]
  exact sha2_short pk a sk hpk hsk

theorem H_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (pk : List (BitVec 8))
    (a : Spec.Adrs) (l r : List (BitVec 8)) (hpk : pk.length = 16) (hl : l.length = 16)
    (hr : r.length = 16) :
    Spec.H p pk a (l ++ r) =
      trunc16 (Spec.SHA256.compress (seedSt pk) (pairBlk a.compress l r)) := by
  simp only [Spec.H, hf, hn, ite_true]
  have hac := adrs_compress_length a
  rw [List.append_assoc _ a.compress, seed_prefix _ _ hpk, ← List.append_assoc,
    sha256From_one _ _ _ (by rw [padFrom_pair _ _ _ hac hl hr]; exact pairBlk_length _ _ _ hac hl hr),
    padFrom_pair _ _ _ hac hl hr]
  rfl

theorem T_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (pk : List (BitVec 8))
    (a : Spec.Adrs) (m : List (BitVec 8)) (hpk : pk.length = 16) :
    Spec.T p pk a m = (sha256From (seedSt pk) 64 (a.compress ++ m)).take 16 := by
  simp only [Spec.T, hf, hn, ite_true]
  rw [List.append_assoc _ a.compress, seed_prefix _ _ hpk]

/-! ## The compressed address -/

/-- The first 18 bytes of `ADRSc`: everything but the hash address. -/
def ac18 (a : Spec.Adrs) : List (BitVec 8) := a.compress.take 18

theorem compress_eq (a : Spec.Adrs) : a.compress = ac18 a ++ Spec.toByte a.word3 4 := by
  simp only [ac18, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  simp

theorem ac18_word3 (a : Spec.Adrs) (t : Nat) : ac18 { a with word3 := t } = ac18 a := by
  simp only [ac18, Spec.Adrs.compress, Spec.Adrs.bytes, Spec.toByte, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  simp

theorem ac18_length (a : Spec.Adrs) : (ac18 a).length = 18 := by
  simp [ac18, adrs_compress_length]

/-- One `chain_blocks_portable` step on a short block is one `F`-style compression with the
hash address set to `t`. -/
theorem cstep_short (st : List (BitVec 32)) (a : Spec.Adrs) (m : List (BitVec 8)) (t : Nat)
    (hm : m.length = 16) :
    cstep st (shortBlk a.compress m) t =
      shortBlk { a with word3 := t }.compress
        (trunc16 (Spec.SHA256.compress st (shortBlk { a with word3 := t }.compress m))) := by
  have h18 := ac18_length a
  have h4 := toByte_length a.word3 4
  have hb : (shortBlk a.compress m).take 18 ++ Spec.toByte t 4 ++ (shortBlk a.compress m).drop 22 =
      shortBlk { a with word3 := t }.compress m := by
    have e : shortBlk a.compress m = ac18 a ++ (Spec.toByte a.word3 4 ++ (m ++ ([0x80#8] ++
        (List.replicate 23 0#8 ++ [0x03#8, 0x30#8])))) := by
      simp only [shortBlk, compress_eq, List.append_assoc]
    rw [e, List.take_left' h18, show (22 : Nat) = 18 + 4 from rfl, drop_len_append _ _ _ _ h18,
      show (4 : Nat) = 4 + 0 from rfl, drop_len_append _ _ _ _ h4, List.drop_zero]
    simp only [shortBlk, compress_eq (Spec.Adrs.mk _ _ _ _ _ _), ac18_word3, List.append_assoc]
  simp only [cstep]
  rw [hb]
  have hac := adrs_compress_length { a with word3 := t }
  have e2 : ∀ x : List (BitVec 8), shortBlk { a with word3 := t }.compress x =
      { a with word3 := t }.compress ++ (x ++ ([0x80#8] ++
        (List.replicate 23 0#8 ++ [0x03#8, 0x30#8]))) := by
    intro x; simp only [shortBlk, List.append_assoc]
  rw [e2 m, List.take_left' hac, show (38 : Nat) = 22 + 16 from rfl, drop_len_append _ _ _ _ hac,
    show (16 : Nat) = 16 + 0 from rfl, drop_len_append _ _ _ _ hm, List.drop_zero, e2]
  simp only [List.append_assoc]

end Harness.Sha2.Kg16

