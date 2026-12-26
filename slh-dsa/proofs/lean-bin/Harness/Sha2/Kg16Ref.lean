/-
Byte-level references for SHA2 `n = 16` key generation and their equivalence with FIPS 205:
`skRes` (what `sk_blocks` leaves), `wotsS` (`wots_pk_gen`), `xmssS` (`xmss_node`), and
`wotsS_eq_spec` / `xmssS_eq_spec` / `kgS_eq_spec` against `Spec.wotsPkGen`, `Spec.xmssNode` and
`Spec.slhKeygenInternal` for the SHA2 parameter sets with `n = 16`.
-/
import Harness.Sha2.Kg16Math
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.Kg16
open Harness.Sha2.Sched Harness.Sha2.SF256

attribute [local irreducible] Spec.SHA256.compress sha256From

/-! ## Generic list lemmas -/

theorem flatMap_range_congr {β : Type} {f g : Nat → List β} (n : Nat)
    (h : ∀ c, c < n → f c = g c) : (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    rw [ih (fun c hc => h c (by omega)), h n (by omega)]

theorem foldl_inv {α β : Type} (P : α → Prop) (f g : α → β → α)
    (hfg : ∀ y j, P y → f y j = g y j) (hP : ∀ y j, P y → P (g y j)) :
    ∀ (L : List β) (x : α), P x → L.foldl f x = L.foldl g x := by
  intro L
  induction L with
  | nil => intro x _; rfl
  | cons j L ih =>
    intro x hx
    simp only [List.foldl_cons]
    rw [hfg x j hx]
    exact ih _ (hP x j hx)

theorem blockAt_flatMap (f : Nat → List (BitVec 8)) (hf : ∀ j, (f j).length = 64) :
    ∀ (n i : Nat), i < n → Spec.SHA256.blockAt ((List.range n).flatMap f) i = f i := by
  intro n
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases i with
    | zero => exact blockAt_zero _ _ (hf 0)
    | succ i =>
      rw [blockAt_cons _ _ (hf 0)]
      exact ih (fun j => f (Nat.succ j)) (fun j => hf _) i (by omega)

theorem flatMap_length64 (f : Nat → List (BitVec 8)) (hf : ∀ j, (f j).length = 64) :
    ∀ n, ((List.range n).flatMap f).length = 64 * n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]
    omega

theorem digest_length (st : List (BitVec 32)) : (digest st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [digest, List.flatMap_cons, List.length_append, toByte_length] at ih ⊢
    rw [ih]; simp; omega

theorem sha256From_take_length (st : List (BitVec 32)) (pre : Nat) (m : List (BitVec 8))
    (hst : st.length = 8) : ((sha256From st pre m).take 16).length = 16 := by
  simp only [sha256From, List.length_take, digest_length, foldB_length _ _ hst]
  omega

theorem ofNat_toNat32 (c : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c).toNat = c := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem two_mul_or_one (a : Nat) : 2 * a ||| 1 = 2 * a + 1 := by
  apply Nat.eq_of_testBit_eq; intro j
  cases j with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show 2 * a / 2 = a by omega, show (1 : Nat) / 2 = 0 from rfl, show (2 * a + 1) / 2 = a by omega]
    simp

theorem shl_toNat (i : BitVec 32) (h : 2 * i.toNat < 2 ^ 32) : (i <<< 1).toNat = 2 * i.toNat := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem shl_or_toNat (i : BitVec 32) (h : 2 * i.toNat < 2 ^ 32) :
    ((i <<< 1) ||| 1#32).toNat = 2 * i.toNat + 1 := by
  rw [BitVec.toNat_or, shl_toNat i h]
  simpa using two_mul_or_one i.toNat

/-! ## Chain steps on a short block -/

theorem fold16 (st : List (BitVec 32)) (g : Nat → List (BitVec 8) → List (BitVec 8)) :
    ∀ (L : List Nat) (m : List (BitVec 8)), m.length = 16 →
      (L.foldl (fun x j => trunc16 (Spec.SHA256.compress st (g j x))) m).length = 16 := by
  intro L
  induction L with
  | nil => intro m hm; exact hm
  | cons j L ih =>
    intro m _
    exact ih _ (trunc16_length _ (compress_length _ _))

/-- `k + 1` steps of `chain_blocks_portable` from hash address `s` on a short block. -/
theorem citer_short (st : List (BitVec 32)) (a : Spec.Adrs) (s : Nat) :
    ∀ (k : Nat) (m : List (BitVec 8)), m.length = 16 →
      (List.range (k + 1)).foldl (fun b j => cstep st b (s + j)) (shortBlk a.compress m) =
        shortBlk { a with word3 := s + k }.compress
          ((List.range (k + 1)).foldl (fun x j => trunc16 (Spec.SHA256.compress st
            (shortBlk { a with word3 := s + j }.compress x))) m) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    simp only [Nat.zero_add, Nat.add_zero, List.range_one, List.foldl_cons, List.foldl_nil]
    exact cstep_short st a m s hm
  | succ k ih =>
    intro m hm
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih m hm]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [cstep_short st { a with word3 := s + k } _ (s + (k + 1)) (fold16 _ _ _ _ hm)]

/-! ## `sk_blocks` -/

def zerosL : List (BitVec 32) := List.replicate 67 0#32
def onesL : List (BitVec 32) := List.replicate 67 1#32
def fifteensL : List (BitVec 32) := List.replicate 67 15#32

/-- Block `i` that `sk_blocks` builds: the `PRF` input under `WOTS_PRF`, chain `i`. -/
def skBlk (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sk : List (BitVec 8))
    (i : Nat) : List (BitVec 8) :=
  shortBlk (adc layer tree 5#32 kp (BitVec.ofNat 32 i) 0#32) sk

/-- The 35 blocks before `chain`. -/
def skIn (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sk : List (BitVec 8)) :
    List (BitVec 8) :=
  (List.range 35).flatMap (skBlk layer tree kp sk)

/-- `PRF` of chain `i`. -/
def prfV (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sk : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  trunc16 (Spec.SHA256.compress st (skBlk layer tree kp sk i))

/-- The 35 blocks `sk_blocks` leaves: chain `i`'s secret under the caller's type. -/
def skRes (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sk : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 35).flatMap fun i =>
    shortBlk (adc layer tree typ kp (BitVec.ofNat 32 i) 0#32) (prfV st layer tree kp sk i)

theorem shortBlk_adc_length (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (m : List (BitVec 8)) (hm : m.length = 16) :
    (shortBlk (adc layer tree typ kp w2 w3) m).length = 64 :=
  shortBlk_length _ _ (adc_length _ _ _ _ _ _) hm

theorem prfV_length (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (sk : List (BitVec 8)) (i : Nat) : (prfV st layer tree kp sk i).length = 16 :=
  trunc16_length _ (compress_length _ _)

theorem skIn_length (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sk : List (BitVec 8))
    (hsk : sk.length = 16) : (skIn layer tree kp sk).length = 2240 :=
  flatMap_length64 _ (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ hsk) 35

theorem skRes_length (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sk : List (BitVec 8)) : (skRes st layer tree typ kp sk).length = 2240 :=
  flatMap_length64 _ (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ (prfV_length _ _ _ _ _ _)) 35

theorem getD_rep (v : BitVec 32) (i : Nat) (hi : i < 67) :
    (List.replicate 67 v).getD i 0#32 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi, Option.getD_some]

/-- One chain step from 0 on the `sk_blocks` input: the `PRF` values, still under `WOTS_PRF`. -/
theorem chain_skIn (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sk : List (BitVec 8)) (hsk : sk.length = 16) :
    chainOut st (skIn layer tree kp sk) zerosL onesL 35 =
      (List.range 35).flatMap fun i =>
        shortBlk (adc layer tree 5#32 kp (BitVec.ofNat 32 i) 0#32) (prfV st layer tree kp sk i) := by
  unfold chainOut
  apply flatMap_range_congr
  intro i hi
  rw [skIn, blockAt_flatMap (skBlk layer tree kp sk) (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ hsk) 35 i hi,
    zerosL, onesL, getD_rep _ _ (by omega), getD_rep _ _ (by omega),
    show (0#32 : BitVec 32).toNat = 0 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl]
  simp only [citer, Nat.sub_zero, skBlk]
  have hA : { toSpec layer tree 5#32 kp (BitVec.ofNat 32 i) 0#32 with word3 := 0 } =
      toSpec layer tree 5#32 kp (BitVec.ofNat 32 i) 0#32 := rfl
  have := citer_short st (toSpec layer tree 5#32 kp (BitVec.ofNat 32 i) 0#32) 0 0 sk hsk
  simp only [Nat.zero_add, hA, List.range_one, List.foldl_cons, List.foldl_nil] at this
  simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil] at this ⊢
  rw [adc, this, prfV, skBlk, adc]

/-! ## `wots_pk_gen` -/

/-- Chain `i` after 15 steps. -/
def chV (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sk : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  (List.range 15).foldl (fun x j => trunc16 (Spec.SHA256.compress st
    (shortBlk { toSpec layer tree typ kp (BitVec.ofNat 32 i) 0#32 with word3 := j }.compress x)))
    (prfV st layer tree kp sk i)

/-- Block `i` after the 15 chain steps. -/
def chBlk (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sk : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  shortBlk { toSpec layer tree typ kp (BitVec.ofNat 32 i) 0#32 with word3 := 14 }.compress
    (chV st layer tree typ kp sk i)

theorem citer_skRes (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sk : List (BitVec 8)) (i : Nat) :
    citer st (shortBlk (adc layer tree typ kp (BitVec.ofNat 32 i) 0#32) (prfV st layer tree kp sk i)) 0 15 =
      chBlk st layer tree typ kp sk i := by
  unfold citer chBlk
  rw [adc, show (15 : Nat) - 0 = 14 + 1 from rfl,
    citer_short st _ 0 14 _ (prfV_length st layer tree kp sk i)]
  simp only [Nat.zero_add]
  rw [show (14 + 1 : Nat) = 15 from rfl, chV]

theorem chV_length (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sk : List (BitVec 8)) (i : Nat) : (chV st layer tree typ kp sk i).length = 16 := by
  unfold chV; exact fold16 _ _ _ _ (prfV_length _ _ _ _ _ _)

theorem valsMsg_chain (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sk : List (BitVec 8)) (ac : List (BitVec 8)) :
    valsMsg ac (chainOut st (skRes st layer tree typ kp sk) zerosL fifteensL 35) =
      ac ++ (List.range 35).flatMap (chV st layer tree typ kp sk) := by
  have hblk : ∀ i, i < 35 → citer st (Spec.SHA256.blockAt (skRes st layer tree typ kp sk) i)
      ((zerosL.getD i 0#32).toNat) ((fifteensL.getD i 0#32).toNat) =
      chBlk st layer tree typ kp sk i := by
    intro i hi
    rw [skRes, blockAt_flatMap (fun i => shortBlk (adc layer tree typ kp (BitVec.ofNat 32 i) 0#32)
      (prfV st layer tree kp sk i)) (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ (prfV_length _ _ _ _ _ _))
      35 i hi, zerosL, fifteensL, getD_rep _ _ (by omega), getD_rep _ _ (by omega),
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (15#32 : BitVec 32).toNat = 15 from rfl]
    exact citer_skRes st layer tree typ kp sk i
  have hc : chainOut st (skRes st layer tree typ kp sk) zerosL fifteensL 35 =
      (List.range 35).flatMap (chBlk st layer tree typ kp sk) := by
    unfold chainOut
    exact flatMap_range_congr 35 hblk
  rw [valsMsg, hc]
  refine congrArg (ac ++ ·) ?_
  apply flatMap_range_congr
  intro i hi
  rw [blockAt_flatMap (chBlk st layer tree typ kp sk) (fun _ => shortBlk_length _ _
    (adrs_compress_length _) (chV_length _ _ _ _ _ _ _)) 35 i hi, chBlk]
  have hac := adrs_compress_length { toSpec layer tree typ kp (BitVec.ofNat 32 i) 0#32 with word3 := 14 }
  have hv : (chV st layer tree typ kp sk i).length = 16 := chV_length _ _ _ _ _ _ _
  simp only [shortBlk, List.append_assoc]
  rw [show (22 : Nat) = 22 + 0 from rfl, drop_len_append _ _ _ _ hac, List.drop_zero,
    List.take_left' hv]

/-- What `wots_pk_gen` writes: `T_35` of the 35 chain ends under `WOTS_PK`. -/
def wotsS (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32) :
    List (BitVec 8) :=
  (sha256From (seedSt pk) 64 (valsMsg (adc layer tree 1#32 kp 0#32 0#32)
    (chainOut (seedSt pk) (skRes (seedSt pk) layer tree typ kp sk) zerosL fifteensL 35))).take 16

theorem seedSt_length (pk : List (BitVec 8)) : (seedSt pk).length = 8 := compress_length _ _

theorem wotsS_length (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) : (wotsS pk sk layer tree typ kp).length = 16 :=
  sha256From_take_length _ _ _ (seedSt_length pk)

theorem len35 (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) : p.len = 35 := by
  simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl]
  decide

/-- The leaf is `wots_pkGen` (Algorithm 6) under `xmss_node`'s `WOTS_HASH` address. -/
theorem wotsS_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (pk sk : List (BitVec 8)) (hpk : pk.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    wotsS pk sk layer tree 0#32 i =
      Spec.wotsPkGen p sk pk { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } := by
  have hlen := len35 p hn hl
  have hw : p.w - 1 = 15 := by simp only [Spec.Params.w, hl]
  unfold Spec.wotsPkGen
  simp only [hlen, hw]
  rw [T_eq p hf hn _ _ _ hpk, wotsS, valsMsg_chain]
  have hT : (List.range 35).flatMap (chV (seedSt pk) layer tree 0#32 i sk) =
      (List.range 35).flatMap fun c =>
        Spec.chain p (Spec.PRF p pk sk { Spec.wotsSkAdrs
          { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with word2 := c }) 0 15 pk
          { { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with word2 := c } := by
    apply flatMap_range_congr
    intro c hc
    have hc' : (BitVec.ofNat 32 c).toNat = c := ofNat_toNat32 c (by omega)
    rw [PRF_eq p hf hn _ _ _ hpk hsk]
    unfold Spec.chain chV
    have hA : toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32 =
        { Spec.wotsSkAdrs { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat }
          with word2 := c } := by
      simp [toSpec, Spec.wotsSkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PRF, hla, htr, hc']
    have hprf : prfV (seedSt pk) layer tree i sk c = trunc16 (Spec.SHA256.compress (seedSt pk)
        (shortBlk { Spec.wotsSkAdrs { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat }
          with word2 := c }.compress sk)) := by
      rw [prfV, skBlk, adc, hA]
    rw [hprf]
    symm
    refine foldl_inv (fun y => y.length = 16) _ _ (fun y j hy => ?_)
      (fun y j _ => trunc16_length _ (compress_length _ _)) _ _ (trunc16_length _ (compress_length _ _))
    have hB : { toSpec layer tree 0#32 i (BitVec.ofNat 32 c) 0#32 with word3 := j } =
        { { { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with word2 := c }
          with word3 := 0 + j } := by
      simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, hla, htr, hc']
    rw [F_eq p hf hn _ _ _ hpk hy, hB]
  have hC : toSpec layer tree 1#32 i 0#32 0#32 =
      Spec.wotsPkAdrs { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } := by
    simp [toSpec, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, hla, htr]
  rw [hT, adc, hC]

/-! ## `xmss_node` -/

/-- The node `xmss_node::<16>` computes at height `z`, index `i`. -/
def xmssS (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) :
    Nat → BitVec 32 → List (BitVec 8)
  | 0, i => wotsS pk sk layer tree 0#32 i
  | z + 1, i => trunc16 (Spec.SHA256.compress (seedSt pk)
      (pairBlk (adc layer tree 2#32 0#32 (BitVec.ofNat 32 (z + 1)) i)
        (xmssS pk sk layer tree z (i <<< 1)) (xmssS pk sk layer tree z ((i <<< 1) ||| 1#32))))

theorem xmssS_length (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (z : Nat)
    (i : BitVec 32) : (xmssS pk sk layer tree z i).length = 16 := by
  cases z with
  | zero => exact wotsS_length _ _ _ _ _ _
  | succ z => exact trunc16_length _ (compress_length _ _)

theorem xmssS_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (pk sk : List (BitVec 8)) (hpk : pk.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      xmssS pk sk layer tree z i = Spec.xmssNode p sk i.toNat z pk adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [xmssS, Spec.xmssNode]
    exact wotsS_eq_spec p hf hn hl pk sk hpk hsk layer tree i adrs hla htr
  | succ z ih =>
    intro i hi
    have hP : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hdbl : (2 * i.toNat + 2) * 2 ^ z = (i.toNat + 1) * 2 ^ (z + 1) := by
      rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega, Nat.mul_assoc, Nat.mul_left_comm, hP]
    have h2 : 2 * i.toNat < 2 ^ 32 := by
      have : 2 * i.toNat + 2 ≤ (2 * i.toNat + 2) * 2 ^ z := Nat.le_mul_of_pos_right _ hpos
      omega
    have hz : z + 1 < 2 ^ 32 := by
      have h1 : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (z + 1) ≤ (i.toNat + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hl' : ((i <<< 1).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_toNat i h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (hdbl ▸ hi)
    have hr' : (((i <<< 1) ||| 1#32).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_or_toNat i h2, show 2 * i.toNat + 1 + 1 = 2 * i.toNat + 2 by omega, hdbl]
      exact hi
    simp only [xmssS, Spec.xmssNode]
    rw [← shl_or_toNat i h2, ← shl_toNat i h2, ← ih _ hl', ← ih _ hr',
      H_eq p hf hn _ _ _ _ hpk (xmssS_length _ _ _ _ _ _) (xmssS_length _ _ _ _ _ _)]
    have hA : toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (z + 1)) i =
        { adrs.setTypeAndClear Spec.TREE with word2 := z + 1, word3 := i.toNat } := by
      simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.TREE, hla, htr, ofNat_toNat32 (z + 1) hz]
    rw [adc, hA]

theorem xmssS_eq_spec' (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (pk sk : List (BitVec 8)) (hpk : pk.length = 16) (hsk : sk.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (z : Nat) (i : BitVec 32)
    (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    xmssS pk sk layer tree z i =
      Spec.xmssNode p sk i.toNat z pk { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat } :=
  xmssS_eq_spec p hf hn hl pk sk hpk hsk layer tree _ rfl rfl z i hi

/-! ## Key generation -/

/-- `PK.root` as `slh_keygen_internal` computes it, for `w0 = d` and `w1 = h'`. -/
abbrev kgRoot (skSeed pkSeed : List (BitVec 8)) (d : BitVec 32) (hp : Nat) : List (BitVec 8) :=
  xmssS pkSeed skSeed (d - 1#32) 0#64 hp 0#32

theorem kgS_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (skSeed skPrf pkSeed : List (BitVec 8)) (hsk : skSeed.length = 16) (hpk : pkSeed.length = 16)
    (hd1 : 1 ≤ p.d) (hd : p.d < 2 ^ 32) (hhp : p.hp ≤ 32) :
    (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp,
      pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp) =
      Spec.slhKeygenInternal p skSeed skPrf pkSeed := by
  have hl' : (BitVec.ofNat 32 p.d - 1#32).toNat = p.d - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hi : ((0#32 : BitVec 32).toNat + 1) * 2 ^ p.hp ≤ 2 ^ 32 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hhp
  simp only [Spec.slhKeygenInternal, kgRoot]
  rw [xmssS_eq_spec' p hf hn hl _ _ hpk hsk _ _ _ _ hi, hl']
  rfl

end Harness.Sha2.Kg16

