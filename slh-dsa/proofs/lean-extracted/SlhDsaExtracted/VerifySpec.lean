import SlhDsaExtracted.Funs
import SlhDsaExtracted.DecodeSpec
import SlhDsaExtracted.ShakeSpec
import SlhDsaExtracted.HashSuiteSpec
import SlhDsaExtracted.UtilSpec
import SlhDsaExtracted.ChainsSpec
import SlhDsaExtracted.ForsWotsSpec
import HashSig.SLHDSA.Xmss
import HashSig.SLHDSA.HypertreeGeneral
import HashSig.SLHDSA.GeneralScheme
import HashSig.SLHDSA.External
import HashSig.SLHDSA.External.Wire
import HashSig.SLHDSA.Concrete.Codec

/-!
# End-to-End Verification Refinement for Extracted SLH-DSA-SHAKE-128s

Proves panic-freedom and exact refinement of the Aeneas-extracted Rust verification
pipeline against VCVio's FIPS 205 SLH-DSA-SHAKE-128s specification:
- `xmss_pk_from_sig.default` refines `SLHDSA.xmssPkFromSig`
- `ht_verify.default` refines `SLHDSA.GeneralHypertree.verify`
- `raw_slh_verify_internal` refines `SLHDSA.GeneralScheme.verifyInternal`
- `try_verify_with_context` refines `SLHDSA.External.verifyPure`
- `shake128s_verify_internal` refines `SLHDSA.External.verifyPure` (empty context)
- Wire-level composition with `shake128s_vk_try_from` / `shake128s_sig_try_from` refines
  `SLHDSA.External.verifyPureWire` and `SLHDSA.External.verifyInternalWire` at
  `SLHDSA.Concrete.approvedWireCodec .SLHDSA_SHAKE_128s` and
  `SLHDSA.Concrete.approvedPrimitives .SLHDSA_SHAKE_128s`.
-/

namespace SlhDsaExtracted.VerifySpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SLHDSA SLHDSA.Concrete
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.HashSuiteSpec
open SlhDsaExtracted.UtilSpec
open SlhDsaExtracted.ChainsSpec
open SlhDsaExtracted.ForsWotsSpec

set_option maxHeartbeats 1600000

private abbrev vp128s : SLHDSA.ValidatedParams :=
  FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams

private abbrev prims128s : SLHDSA.Primitives vp128s.params :=
  approvedPrimitives .SLHDSA_SHAKE_128s

private abbrev codec128s : SLHDSA.CoreWireCodec vp128s.params prims128s.core :=
  approvedWireCodec .SLHDSA_SHAKE_128s

local instance : DecidableEq prims128s.Y :=
  inferInstanceAs (DecidableEq (SLHDSA.Bytes 16))

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem climb_snoc_len {Y : Type _} (hash : ℕ → ℕ → Y → Y → Y)
    (idx : ℕ) (leaf : Y) (xs : List Y) (s : Y) (k : ℕ) (hlen : xs.length = k) :
    PerfectMerkleTree.climb hash idx leaf (xs ++ [s]) =
      if (idx / 2 ^ k) % 2 = 0 then
        hash (k + 1) (idx / 2 ^ (k + 1)) (PerfectMerkleTree.climb hash idx leaf xs) s
      else
        hash (k + 1) (idx / 2 ^ (k + 1)) s (PerfectMerkleTree.climb hash idx leaf xs) := by
  subst hlen
  exact climb_snoc hash idx leaf xs s

private theorem loop_step_cont {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a a' : α} {r : Result β}
    (hstep : body a = ok (cont a')) (hrest : loop body a' = r) :
    loop body a = r := by
  rw [loop.eq_1, hstep, bind_ok]; dsimp only; exact hrest

private theorem loop_step_done {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β} (hstep : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, hstep, bind_ok]

private theorem range_next_u32_lt {a b a1 : Std.U32} (hlt : a < b) (hadd : a + 1#u32 = ok a1) :
    Aeneas.Std.Mono.range_next_u32 { start := a, «end» := b } =
      ok (some a, { start := a1, «end» := b }) := by
  unfold Aeneas.Std.Mono.range_next_u32
  simp only [hlt, ↓reduceIte, hadd, bind_ok]

private theorem bind_range_next_u32_lt {α : Type _} {a b a1 : Std.U32}
    (hlt : a < b) (hadd : a + 1#u32 = ok a1)
    (f : Option Std.U32 → core.ops.range.Range Std.U32 → Result α) :
    (do let (o, iter1) ← Aeneas.Std.Mono.range_next_u32 { start := a, «end» := b }; f o iter1) =
      f (some a) { start := a1, «end» := b } := by
  rw [range_next_u32_lt hlt hadd, bind_ok]; rfl

private theorem bind_ok_eq {α β : Type _} {m : Result α} {a : α}
    (h : m = ok a) (f : α → Result β) :
    (do let x ← m; f x) = f a := by
  rw [h, bind_ok]

private theorem vector_getElem_tail {α : Type _} {n : ℕ} (v : Vector α (n + 1))
    (i : ℕ) (hi : i < n) : v.tail[i]'hi = v[i + 1]'(by omega) := by
  simp [Vector.tail, Nat.add_comm]

private theorem vector_head_ofFn {α : Type _} {n : ℕ} (f : Fin (n + 1) → α) :
    (Vector.ofFn f).head = f ⟨0, Nat.zero_lt_succ n⟩ := by
  simp [Vector.head]

private theorem bind_ok_triple {α β γ δ : Type _} (x : α) (y : β) (z : γ)
    (f : α → β → γ → Result δ) :
    (do let (a, b, c) ← (ok (x, y, z) : Result (α × β × γ)); f a b c) = f x y z := by
  rw [bind_ok]; rfl

private theorem uscalar_and_val {ty : UScalarTy} (a b : UScalar ty) :
    (a &&& b).val = a.val &&& b.val := by
  cases a; cases b; exact BitVec.toNat_and _ _

private theorem eqList_u8 (l1 l2 : List Std.U8) :
    Aeneas.Std.Mono.eqList Aeneas.Std.Mono.MonoPartialEq.eq l1 l2 = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 <;> simp [Aeneas.Std.Mono.eqList]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [Aeneas.Std.Mono.eqList]
    | cons y ys =>
      unfold Aeneas.Std.Mono.eqList
      have hxy : (Aeneas.Std.Mono.MonoPartialEq.eq x y : Result Bool) = ok (decide (x = y)) := by
        change ok (x == y) = ok (decide (x = y))
        by_cases h : x = y <;> simp [h]
      rw [hxy, bind_ok]
      by_cases h : x = y
      · subst h; simp [ih ys]
      · simp [h]

private theorem partial_eq_eq_array_u8 {N : Usize} (a b : Array Std.U8 N) :
    Aeneas.Std.Mono.partial_eq_eq a b = ok (decide (a = b)) := by
  unfold Aeneas.Std.Mono.partial_eq_eq Aeneas.Std.Mono.MonoPartialEq.eq
  dsimp only [Aeneas.Std.Mono.instMonoPartialEqArray]
  rw [eqList_u8]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val ≠ b.val := fun hv => h ((Array.eq_iff a b).mpr hv)
    simp [h, hne]

private theorem xmssNodeHash_eq_shakeH (pk : prims128s.PkSeed) (vAdrs : Adrs)
    (z t : ℕ) (l r : prims128s.Y) :
    xmssNodeHash prims128s pk vAdrs z t l r =
      shakeH pk (xmssNodeAdrs vAdrs z t) l r := by
  unfold xmssNodeHash xmssNodeHashM xmssNodeHashWith
  simp only [PublicHash.simulateQ_h]
  unfold Primitives.H prims128s approvedPrimitives shakePrimitives shakeThash shakeH
  simp only [FipsParameterSet.hashFamily, FipsParameterSet.params, concatBytes, List.foldl,
    shakeAddressKey, shakeAddress, bytesToByteArray, Adrs.toVector,
    ByteArray.empty_append, ByteArray.append_assoc]

private theorem wots_hash_clone_eq (a : slh_dsa.address.WotsHash) :
    slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
  cases a
  simp only [bind_ok]

private theorem arrayToBytes_injective {N : Usize} {a b : Array Std.U8 N}
    (h : arrayToBytes a = arrayToBytes b) : a = b := by
  apply (Array.eq_iff a b).mpr
  apply List.ext_getElem
  · rw [a.property, b.property]
  · intro i ha hb
    have hi : i < N.val := by rwa [a.property] at ha
    have hv := congrArg (fun v : SLHDSA.Bytes N.val => v[i]'hi) h
    simp only [arrayToBytes, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
      u8ToByte] at hv
    have hbv : a.val[i].bv = b.val[i].bv := congrArg UInt8.toBitVec hv
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

/-! ## Section 1: XMSS Public Key Recovery -/

private theorem xmss_loop_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (auth : Array (Array Std.U8 16#usize) 9#usize)
    (vAdrs : Adrs)
    (authList : List prims128s.Y)
    (hauth_len : authList.length = 9)
    (hauth_get : ∀ (k : ℕ) (hk : k < 9),
      authList[k]'(by omega) = arrayToBytes (auth.val[k]'(by rw [auth.property]; exact hk)))
    (idx0 : ℕ) (leaf0 : prims128s.Y) :
    ∀ (rem : ℕ) (j : Std.U32) (node : Array Std.U8 16#usize)
      (adrs : slh_dsa.address.HashTree) (idx : Std.U32),
      j.val + rem = 9 →
      adrs.layer_adrs.val.val = vAdrs.layer →
      adrs.tree_adrs_high.val = 0#u32 →
      adrs.tree_adrs_low.val.val = vAdrs.tree →
      adrs.type_const.val.val = 2 →
      adrs.padding.val.val = 0 →
      idx.val = idx0 / 2 ^ j.val →
      arrayToBytes node =
        PerfectMerkleTree.climb (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
          idx0 leaf0 (authList.take j.val) →
      ∃ out : Array Std.U8 16#usize,
        slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop
          { start := j, «end» := 9#u32 } ht auth node adrs idx = ok out ∧
        arrayToBytes out =
          PerfectMerkleTree.climb (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx0 leaf0 authList := by
  intro rem
  induction rem with
  | zero =>
    intro j node adrs idx hj _ _ _ _ _ _ hnode
    have hdone : slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body ht auth
        { start := j, «end» := 9#u32 } node adrs idx = ok (done node) := by
      unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body
        Aeneas.Std.Mono.range_next_u32
      have hge : ¬ (j < 9#u32) := by
        intro hlt; have : j.val < 9 := hlt; omega
      simp only [hge, ↓reduceIte, bind_ok]
      rfl
    refine ⟨node, ?_, ?_⟩
    · unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop
      exact loop_step_done hdone
    · have hj9 : j.val = 9 := by omega
      rw [hj9, ← hauth_len, List.take_length] at hnode
      exact hnode
  | succ r ih =>
    intro j node adrs idx hj hlayer htree_hi htree_lo htype hpad hidx hnode
    have hlt : j < 9#u32 := by change j.val < 9; omega
    have hj1_ok : ∃ j1 : Std.U32, j + 1#u32 = ok j1 ∧ j1.val = j.val + 1 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := j + 1#u32) (P := fun u => u.val = j.val + 1)
        (by step; omega)
      exact ⟨u, hu, huv⟩
    rcases hj1_ok with ⟨j1, hj1_eq, hj1_val⟩
    have hshr_ok : ∃ idx1 : Std.U32, idx >>> 1#i32 = ok idx1 ∧ idx1.val = idx.val / 2 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := idx >>> 1#i32) (P := fun u => u.val = idx.val / 2)
        (by step; omega)
      exact ⟨u, hu, huv⟩
    rcases hshr_ok with ⟨idx1, hidx1_eq, hidx1_val⟩
    have hidx1_div : idx1.val = idx0 / 2 ^ (j.val + 1) := by
      rw [hidx1_val, hidx, Nat.div_div_eq_div_mul, ← pow_succ]
    have hrem_val : (idx &&& 1#u32).val = idx.val % 2 := by
      rw [uscalar_and_val]
      change idx.val &&& 1 = idx.val % 2
      exact Nat.and_one_is_mod idx.val
    have hcast_val : (UScalar.cast .Usize j).val = j.val := by
      scalar_tac
    have h9 : (9#usize).val = 9 := rfl
    have hlt_a : j.val < auth.val.length := by rw [auth.property, h9]; omega
    have hidx_auth : Aeneas.Std.Mono.ha_index_usize auth (UScalar.cast .Usize j) =
        ok (auth.val[j.val]'hlt_a) := by
      unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
      have hspec : (Array.index_usize auth (UScalar.cast .Usize j) : Result (Array Std.U8 16#usize)) ⦃ x => x = auth.val[j.val]'hlt_a ⦄ := by
        step as ⟨x, hx⟩
        simp only [hx, hcast_val]
      rcases of_wp hspec with ⟨x, hx_eq, hx_val⟩
      rw [hx_val] at hx_eq
      exact hx_eq
    set sib := auth.val[j.val]'hlt_a
    set targetAdrs : Adrs := xmssNodeAdrs vAdrs (j.val + 1) (idx0 / 2 ^ (j.val + 1))
    set adrs' : slh_dsa.address.HashTree :=
      { adrs with tree_height := { val := j1 }, tree_index := { val := idx1 } }
    have hadrs_ref : ∀ s, zerocopy.IntoBytes.as_bytes_3.default adrs' = ok s →
        listU8ToByteArray s.val = shakeAddress targetAdrs := by
      apply adrs_hash_tree_refines_vcvio
      · exact hlayer
      · exact htree_hi
      · exact htree_lo
      · rw [htype]; rfl
      · rw [hpad]; rfl
      · rw [hj1_val]; rfl
      · exact hidx1_div
    have htake_succ : authList.take (j.val + 1) =
        authList.take j.val ++ [authList[j.val]'(by omega)] := by
      exact List.take_succ_eq_append_getElem (by omega)
    have htake_len : (authList.take j.val).length = j.val := by
      rw [List.length_take]; omega
    have hsib_eq : authList[j.val]'(by omega) = arrayToBytes sib := hauth_get j.val (by omega)
    by_cases hrem0 : (idx &&& 1#u32) = 0#u32
    · rcases h_1_refines_vcvio pk_seed ht hinv adrs' node sib targetAdrs hadrs_ref with
        ⟨node1, hnode1_eq, hnode1_val⟩
      have hstep : slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body ht auth
          { start := j, «end» := 9#u32 } node adrs idx =
          ok (cont ({ start := j1, «end» := 9#u32 }, node1, adrs', idx1)) := by
        unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body
        refine (bind_range_next_u32_lt hlt hj1_eq _).trans ?_
        dsimp only
        unfold zerocopy.byteorder.U32BigEndian.set lift
        rw [hj1_eq, bind_ok, bind_ok, hidx1_eq, bind_ok, bind_ok, bind_ok]
        simp only [hrem0, ↓reduceIte, bind_ok, hidx_auth]
        exact (bind_ok_eq hnode1_eq _)
      have hmod0 : (idx0 / 2 ^ j.val) % 2 = 0 := by
        rw [← hidx, ← hrem_val, hrem0]; rfl
      have hclimb_step : arrayToBytes node1 =
          PerfectMerkleTree.climb (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx0 leaf0 (authList.take j1.val) := by
        rw [hj1_val, htake_succ]
        rw [climb_snoc_len (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
          idx0 leaf0 (authList.take j.val) (authList[j.val]'(by omega)) j.val htake_len]
        simp only [hmod0, ↓reduceIte]
        rw [← hnode, hsib_eq]
        exact hnode1_val.trans (xmssNodeHash_eq_shakeH (arrayToBytes pk_seed) vAdrs
          (j.val + 1) (idx0 / 2 ^ (j.val + 1)) (arrayToBytes node) (arrayToBytes sib)).symm
      rcases ih j1 node1 adrs' idx1 (by omega) hlayer htree_hi htree_lo htype hpad
          (by rw [hj1_val]; exact hidx1_div) hclimb_step with ⟨out, hout_eq, hout_val⟩
      refine ⟨out, ?_, hout_val⟩
      unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop
      exact loop_step_cont hstep hout_eq
    · rcases h_1_refines_vcvio pk_seed ht hinv adrs' sib node targetAdrs hadrs_ref with
        ⟨node1, hnode1_eq, hnode1_val⟩
      have hstep : slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body ht auth
          { start := j, «end» := 9#u32 } node adrs idx =
          ok (cont ({ start := j1, «end» := 9#u32 }, node1, adrs', idx1)) := by
        unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop.body
        refine (bind_range_next_u32_lt hlt hj1_eq _).trans ?_
        dsimp only
        unfold zerocopy.byteorder.U32BigEndian.set lift
        rw [hj1_eq, bind_ok, bind_ok, hidx1_eq, bind_ok, bind_ok, bind_ok]
        simp only [hrem0, ↓reduceIte, bind_ok, hidx_auth]
        exact (bind_ok_eq hnode1_eq _)
      have hmod1 : (idx0 / 2 ^ j.val) % 2 ≠ 0 := by
        intro h0
        apply hrem0
        apply UScalar.eq_of_val_eq
        rw [hrem_val, hidx, h0]; rfl
      have hclimb_step : arrayToBytes node1 =
          PerfectMerkleTree.climb (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx0 leaf0 (authList.take j1.val) := by
        rw [hj1_val, htake_succ]
        rw [climb_snoc_len (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
          idx0 leaf0 (authList.take j.val) (authList[j.val]'(by omega)) j.val htake_len]
        simp only [hmod1, ↓reduceIte]
        rw [← hnode, hsib_eq]
        exact hnode1_val.trans (xmssNodeHash_eq_shakeH (arrayToBytes pk_seed) vAdrs
          (j.val + 1) (idx0 / 2 ^ (j.val + 1)) (arrayToBytes sib) (arrayToBytes node)).symm
      rcases ih j1 node1 adrs' idx1 (by omega) hlayer htree_hi htree_lo htype hpad
          (by rw [hj1_val]; exact hidx1_div) hclimb_step with ⟨out, hout_eq, hout_val⟩
      refine ⟨out, ?_, hout_val⟩
      unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default_loop
      exact loop_step_cont hstep hout_eq

/-- Extracted `xmss_pk_from_sig.default` never panics and computes `SLHDSA.xmssPkFromSig`
at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
theorem xmss_pk_from_sig_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (idx : Std.U32) (sig : slh_dsa.xmss.XmssSig) (m : Array Std.U8 16#usize)
    (adrs : slh_dsa.address.WotsHash) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 0)
    (hha : adrs.hash_adrs.val.val = 0) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default ht idx sig m adrs = ok out ∧
      arrayToBytes out =
        SLHDSA.xmssPkFromSig prims128s idx.val (toVcvioXmss sig) (arrayToBytes m)
          (arrayToBytes pk_seed) vAdrs := by
  unfold slh_dsa.xmss.XmssParams.xmss_pk_from_sig.default
  rw [wots_hash_clone_eq, bind_ok]
  unfold zerocopy.byteorder.U32BigEndian.set
  rw [bind_ok]
  rcases wots_pk_from_sig_refines_vcvio pk_seed ht hinv sig.sig m
      { adrs with key_pair_adrs := { val := idx } } (wotsLeafAdrs vAdrs idx.val)
      hlayer htree_hi htree_lo htype rfl rfl hha with ⟨leaf, hleaf_eq, hleaf_val⟩
  rw [hleaf_eq, bind_ok]
  have htree_adrs : slh_dsa.address.WotsHash.tree_adrs
      { adrs with key_pair_adrs := { val := idx } } =
      ok ({ layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
            tree_adrs_low := adrs.tree_adrs_low, type_const := { val := 2#u32 },
            padding := { val := 0#u32 }, tree_height := { val := 0#u32 },
            tree_index := { val := 0#u32 } } : slh_dsa.address.HashTree) := by
    unfold slh_dsa.address.WotsHash.tree_adrs Aeneas.Std.Mono.into Aeneas.Std.Mono.MonoFrom.fromVal
      slh_dsa.address.HashTree.Insts.Slh_dsaAddressAddress.TYPE_CONST
      instMonoFromU32U32
    simp only [bind_ok]
  rw [htree_adrs, bind_ok]
  unfold Aeneas.Std.Mono.range_into_iter
    typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U32
  rw [bind_ok]
  have hauth_len : (toVcvioXmss sig).auth.toList.length = 9 := by
    have hhp : FipsParameterSet.SLHDSA_SHAKE_128s.params.hp = 9 := rfl
    simp [toVcvioXmss, hhp]
  have hauth_get : ∀ (k : ℕ) (hk : k < 9),
      (toVcvioXmss sig).auth.toList[k]'(by rw [hauth_len]; exact hk) =
        arrayToBytes (sig.auth.val[k]'(by rw [sig.auth.property]; exact hk)) := by
    intro k hk
    rw [Vector.getElem_toList]
    exact Vector.getElem_ofFn (f := fun i : Fin FipsParameterSet.SLHDSA_SHAKE_128s.params.hp =>
      arrayToBytes (sig.auth.val[i.val]'(by rw [sig.auth.property]; exact i.isLt))) (by exact hk)
  rcases xmss_loop_spec pk_seed ht hinv sig.auth vAdrs (toVcvioXmss sig).auth.toList
      hauth_len hauth_get idx.val (arrayToBytes leaf)
      9 0#u32 leaf
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := { val := 2#u32 },
        padding := { val := 0#u32 }, tree_height := { val := 0#u32 },
        tree_index := { val := 0#u32 } }
      idx rfl hlayer htree_hi htree_lo rfl rfl (by simp)
      (by exact (climb_nil _ _ _).symm) with ⟨out, hout_eq, hout_val⟩
  refine ⟨out, hout_eq, ?_⟩
  have hxmss : SLHDSA.xmssPkFromSig prims128s idx.val (toVcvioXmss sig) (arrayToBytes m)
      (arrayToBytes pk_seed) vAdrs =
      PerfectMerkleTree.climb (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs) idx.val
        (wotsPkFromSig prims128s (toVcvioXmss sig).wots (arrayToBytes m) (arrayToBytes pk_seed)
          (wotsLeafAdrs vAdrs idx.val)) (toVcvioXmss sig).auth.toList :=
    xmssPkFromSig_eq_climb prims128s idx.val (toVcvioXmss sig) (arrayToBytes m)
      (arrayToBytes pk_seed) vAdrs
  have hwots : (toVcvioXmss sig).wots = toVcvioWots sig.sig := by
    apply Vector.ext; intro i hi
    simp only [toVcvioXmss, toVcvioWots]
  exact hout_val.trans (by
    rw [hxmss, hwots]
    exact congrArg (fun lv => PerfectMerkleTree.climb
      (xmssNodeHash prims128s (arrayToBytes pk_seed) vAdrs) idx.val lv
      (toVcvioXmss sig).auth.toList) hleaf_val)

/-! ## Section 2: Hypertree Verification -/

private theorem ht_verify_loop_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.hypertree.HypertreeSig) :
    ∀ (rem : ℕ) (j : Std.U32)
      (pos : LayerPosition vp128s)
      (hrem : pos.layer.val + (rem + 1) = vp128s.params.d)
      (idx_tree : Std.U64) (idx_leaf : Std.U32)
      (u5 : zerocopy.byteorder.U32) (u6 : zerocopy.byteorder.U64)
      (root : Array Std.U8 16#usize),
      (hj : j.val + rem = 7) →
      1 ≤ j.val →
      pos.layer.val + 1 = j.val →
      idx_tree.val = pos.tree.val →
      ∃ out : Array Std.U8 16#usize,
        slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop
          { start := j, «end» := 7#u32 } ht sig idx_tree idx_leaf
          u5 { val := 0#u32 } u6 { val := 0#u32 } { val := 0#u32 }
          { val := 0#u32 } { val := 0#u32 } root = ok out ∧
        (rem = 0 → out = root) ∧
        (∀ (hpos : 0 < rem),
          arrayToBytes out =
            SLHDSA.GeneralHypertree.recoverFromPosition vp128s prims128s
              (arrayToBytes pk_seed)
              (pos.next (by have _hd : vp128s.params.d = 7 := rfl; omega))
              rem (by simp [LayerPosition.next]; omega)
              (arrayToBytes root)
              (Vector.ofFn (fun k : Fin rem =>
                (toVcvioHt sig)[j.val + k.val]'(by
                  have hd : FipsParameterSet.SLHDSA_SHAKE_128s.params.d = 7 := rfl
                  have hk : k.val < rem := k.isLt
                  omega)))) := by
  intro rem
  induction rem with
  | zero =>
    intro j pos _ idx_tree idx_leaf u5 u6 root hj _ _ _
    have hdone : slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body ht sig
        { val := 0#u32 } { val := 0#u32 } { val := 0#u32 } { val := 0#u32 } { val := 0#u32 }
        { start := j, «end» := 7#u32 } idx_tree idx_leaf u5 u6 root = ok (done root) := by
      unfold slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body
        Aeneas.Std.Mono.range_next_u32
      have hge : ¬ (j < 7#u32) := by
        intro hlt; have : j.val < 7 := hlt; omega
      simp only [hge, ↓reduceIte, bind_ok]
      rfl
    refine ⟨root, ?_, fun _ => rfl, fun h => by omega⟩
    unfold slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop
    exact loop_step_done hdone
  | succ r ih =>
    intro j pos hrem idx_tree idx_leaf u5 u6 root hj hj1 hlayer htree
    have hlt : j < 7#u32 := by change j.val < 7; omega
    have hj1_ok : ∃ j1 : Std.U32, j + 1#u32 = ok j1 ∧ j1.val = j.val + 1 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := j + 1#u32) (P := fun u => u.val = j.val + 1)
        (by step; omega)
      exact ⟨u, hu, huv⟩
    rcases hj1_ok with ⟨j1, hj1_eq, hj1_val⟩
    have hshl : (1#u64 <<< 9#u32 : Result Std.U64) = ok 512#u64 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := (1#u64 <<< 9#u32 : Result Std.U64))
        (P := fun u => u.val = 512) (by step as ⟨u, hu⟩; rw [hu]; simp [U64.size, U64.numBits])
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have hsub : (512#u64 - 1#u64 : Result Std.U64) = ok 511#u64 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := (512#u64 - 1#u64 : Result Std.U64))
        (P := fun u => u.val = 511) (by step; omega)
      rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
    have hand_val : (idx_tree &&& 511#u64).val = idx_tree.val % 512 := by
      rw [uscalar_and_val]
      change idx_tree.val &&& (2 ^ 9 - 1) = idx_tree.val % 2 ^ 9
      exact Nat.and_two_pow_sub_one_eq_mod idx_tree.val 9
    have htry_le : (idx_tree &&& 511#u64).val ≤ UScalar.max .U32 := by
      have : (idx_tree &&& 511#u64).val < 512 := by rw [hand_val]; omega
      scalar_tac
    set idx_leaf1 : Std.U32 := ⟨BitVec.ofNat 32 (idx_tree &&& 511#u64).val⟩
    have hleaf1_val : idx_leaf1.val = pos.tree.val % 512 := by
      change (BitVec.ofNat 32 (idx_tree &&& 511#u64).val).toNat = pos.tree.val % 512
      rw [BitVec.toNat_ofNat, hand_val, htree]
      exact Nat.mod_eq_of_lt (by omega)
    have hshr_ok : ∃ idx_tree1 : Std.U64,
        idx_tree >>> 9#u64 = ok idx_tree1 ∧ idx_tree1.val = idx_tree.val / 512 := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := idx_tree >>> 9#u64)
        (P := fun u => u.val = idx_tree.val / 512)
        (by step; omega)
      exact ⟨u, hu, huv⟩
    rcases hshr_ok with ⟨idx_tree1, htree1_eq, htree1_val⟩
    have hcast_val : (UScalar.cast .Usize j).val = j.val := by
      scalar_tac
    have h7 : (7#usize).val = 7 := rfl
    have hlt_s : j.val < sig.val.length := by rw [sig.property, h7]; omega
    have hidx_sig : Aeneas.Std.Mono.ha_index_usize sig (UScalar.cast .Usize j) =
        ok (sig.val[j.val]'hlt_s) := by
      unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
      have hspec : (Array.index_usize sig (UScalar.cast .Usize j) : Result slh_dsa.xmss.XmssSig) ⦃ x => x = sig.val[j.val]'hlt_s ⦄ := by
        step as ⟨x, hx⟩
        simp only [hx, hcast_val]
      rcases of_wp hspec with ⟨x, hx_eq, hx_val⟩
      rw [hx_val] at hx_eq
      exact hx_eq
    set pos1 : LayerPosition vp128s := pos.next (by change pos.layer.val + 1 < 7; omega)
    have hpos1_layer : pos1.layer.val = j.val := by
      simp [pos1, LayerPosition.next, hlayer]
    have hpos1_tree : pos1.tree.val = idx_tree1.val := by
      rw [htree1_val, htree]
      change pos.tree.val / 2 ^ 9 = pos.tree.val / 512
      rfl
    have hpos1_leaf : pos1.leaf.val = idx_leaf1.val := by
      rw [hleaf1_val]
      change pos.tree.val % 2 ^ 9 = pos.tree.val % 512
      rfl
    have hpos1_adrs_layer : pos1.toAdrs.layer = j.val := by
      simp [LayerPosition.toAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress, hpos1_layer]
    have hpos1_adrs_tree : pos1.toAdrs.tree = idx_tree1.val := by
      simp [LayerPosition.toAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress, hpos1_tree]
    rcases xmss_pk_from_sig_refines_vcvio pk_seed ht hinv idx_leaf1
        (sig.val[j.val]'hlt_s) root
        { layer_adrs := { val := j }, tree_adrs_high := { val := 0#u32 },
          tree_adrs_low := { val := idx_tree1 }, type_const := { val := 0#u32 },
          key_pair_adrs := { val := 0#u32 }, chain_adrs := { val := 0#u32 },
          hash_adrs := { val := 0#u32 } }
        pos1.toAdrs hpos1_adrs_layer.symm rfl hpos1_adrs_tree.symm rfl rfl with
      ⟨root1, hroot1_eq, hroot1_val⟩
    have hstep : slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body ht sig
        { val := 0#u32 } { val := 0#u32 } { val := 0#u32 } { val := 0#u32 } { val := 0#u32 }
        { start := j, «end» := 7#u32 } idx_tree idx_leaf u5 u6 root =
        ok (cont ({ start := j1, «end» := 7#u32 }, idx_tree1, idx_leaf1,
          { val := j }, { val := idx_tree1 }, root1)) := by
      unfold slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop.body
      refine (bind_range_next_u32_lt hlt hj1_eq _).trans ?_
      dsimp only
      unfold typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U32
        typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.U64
        lift U64.Insts.CoreConvertTryIntoU32.try_into Aeneas.Std.Mono.result_expect
        zerocopy.byteorder.U32BigEndian.set zerocopy.byteorder.U64BigEndian.set
      rw [hshl, bind_ok, hsub, bind_ok, bind_ok]
      simp only [htry_le, ↓reduceIte, bind_ok]
      rw [htree1_eq, bind_ok]
      exact (bind_ok_eq hidx_sig _).trans (bind_ok_eq hroot1_eq _)
    have hxs_eq : toVcvioXmss (sig.val[j.val]'hlt_s) =
        (toVcvioHt sig)[j.val]'(by have hd : FipsParameterSet.SLHDSA_SHAKE_128s.params.d = 7 := rfl; omega) := by
      exact (Vector.getElem_ofFn (f := fun i : Fin FipsParameterSet.SLHDSA_SHAKE_128s.params.d =>
        toVcvioXmss (sig.val[i.val]'(by rw [sig.property]; exact i.isLt))) (by exact (show j.val < 7 by omega))).symm
    rcases ih j1 pos1 (by simp [pos1, LayerPosition.next]; have hd : vp128s.params.d = 7 := rfl; omega)
        idx_tree1 idx_leaf1 { val := j } { val := idx_tree1 } root1
        (by omega) (by omega) (by rw [hpos1_layer, hj1_val]) hpos1_tree.symm with
      ⟨out, hout_eq, hout_zero, hout_pos⟩
    refine ⟨out, ?_, fun h => by omega, fun _ => ?_⟩
    · unfold slh_dsa.hypertree.HypertreeParams.ht_verify.default_loop
      exact loop_step_cont hstep hout_eq
    cases r with
    | zero =>
      have hout_r : out = root1 := hout_zero rfl
      have hrec1 := SLHDSA.GeneralHypertree.recoverFromPosition_one vp128s prims128s
        (arrayToBytes pk_seed) pos1 (by simp [pos1, LayerPosition.next]; have hd : vp128s.params.d = 7 := rfl; omega)
        (arrayToBytes root)
        (Vector.ofFn (fun k : Fin 1 => (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega)))
      have hhead : (Vector.ofFn (fun k : Fin 1 =>
          (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega))).head =
          (toVcvioHt sig)[j.val]'(by change j.val < 7; omega) := by
        rw [vector_head_ofFn]; congr 1
      refine Eq.trans ?_ hrec1.symm
      rw [hout_r, hroot1_val, hxs_eq, hpos1_leaf.symm]
      exact congrArg (fun xs => SLHDSA.xmssPkFromSig prims128s pos1.leaf.val xs
        (arrayToBytes root) (arrayToBytes pk_seed) pos1.toAdrs) hhead.symm
    | succ r' =>
      have hout_rec := hout_pos (by omega)
      have hrec2 := SLHDSA.GeneralHypertree.recoverFromPosition_add_two vp128s prims128s
        (arrayToBytes pk_seed) pos1 r' (by simp [pos1, LayerPosition.next]; have hd : vp128s.params.d = 7 := rfl; omega)
        (arrayToBytes root)
        (Vector.ofFn (fun k : Fin (r' + 2) => (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega)))
      have hhead : (Vector.ofFn (fun k : Fin (r' + 2) =>
          (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega))).head =
          (toVcvioHt sig)[j.val]'(by change j.val < 7; omega) := by
        rw [vector_head_ofFn]; congr 1
      have htail : (Vector.ofFn (fun k : Fin (r' + 2) =>
          (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega))).tail =
          Vector.ofFn (fun k : Fin (r' + 1) =>
            (toVcvioHt sig)[j1.val + k.val]'(by change j1.val + k.val < 7; omega)) := by
        apply Vector.ext; intro i hi
        rw [vector_getElem_tail, Vector.getElem_ofFn, Vector.getElem_ofFn]
        congr 1; dsimp only; omega
      have hroot_eq : SLHDSA.xmssPkFromSig prims128s pos1.leaf.val
          (Vector.ofFn (fun k : Fin (r' + 2) => (toVcvioHt sig)[j.val + k.val]'(by change j.val + k.val < 7; omega))).head
          (arrayToBytes root) (arrayToBytes pk_seed) pos1.toAdrs = arrayToBytes root1 := by
        rw [hhead, ← hxs_eq, hpos1_leaf, ← hroot1_val]
      refine (hout_rec.trans ?_).trans hrec2.symm
      dsimp only
      exact congrArg₂ (SLHDSA.GeneralHypertree.recoverFromPosition vp128s prims128s
        (arrayToBytes pk_seed) (pos1.next (by simp [pos1, LayerPosition.next]; have hd : vp128s.params.d = 7 := rfl; omega))
        (r' + 1) (by simp [pos1, LayerPosition.next]; have hd : vp128s.params.d = 7 := rfl; omega))
        hroot_eq.symm htail.symm

/-- Extracted `ht_verify.default` never panics and computes `SLHDSA.GeneralHypertree.verify`
at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
theorem ht_verify_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (m : Array Std.U8 16#usize) (sig : slh_dsa.hypertree.HypertreeSig)
    (idx_tree : Std.U64) (idx_leaf : Std.U32) (pk_root : Array Std.U8 16#usize)
    (parts : DigestParts FipsParameterSet.SLHDSA_SHAKE_128s.params)
    (htree : idx_tree.val = parts.idxTree.val)
    (hleaf : idx_leaf.val = parts.idxLeaf.val) :
    ∃ b : Bool,
      slh_dsa.hypertree.HypertreeParams.ht_verify.default ht m sig idx_tree idx_leaf pk_root = ok b ∧
      b = SLHDSA.GeneralHypertree.verify vp128s prims128s
        (arrayToBytes m) (toVcvioHt sig) (arrayToBytes pk_seed) parts (arrayToBytes pk_root) := by
  unfold slh_dsa.hypertree.HypertreeParams.ht_verify.default
  have hdef : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default =
      ok ({ layer_adrs := { val := 0#u32 }, tree_adrs_high := { val := 0#u32 },
            tree_adrs_low := { val := 0#u64 }, type_const := { val := 0#u32 },
            key_pair_adrs := { val := 0#u32 }, chain_adrs := { val := 0#u32 },
            hash_adrs := { val := 0#u32 } } : slh_dsa.address.WotsHash) := by
    unfold slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default Aeneas.Std.Mono.into
      Aeneas.Std.Mono.MonoFrom.fromVal instMonoFromU32U32 instMonoFromU64U64
    simp only [bind_ok]
  rw [hdef, bind_ok]
  unfold zerocopy.byteorder.U64BigEndian.set Aeneas.Std.Mono.range_into_iter
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32
  have hlt0 : (0#usize).val < sig.val.length := by rw [sig.property]; decide
  have hidx0 : Aeneas.Std.Mono.ha_index_usize sig 0#usize = ok (sig.val[0]'hlt0) := by
    unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize; simp
  rw [bind_ok, hidx0, bind_ok]
  set pos0 : LayerPosition vp128s := LayerPosition.initial vp128s parts
  have hpos0_adrs_layer : pos0.toAdrs.layer = 0 := by
    simp [pos0, LayerPosition.initial, LayerPosition.toAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress]
  have hpos0_adrs_tree : pos0.toAdrs.tree = idx_tree.val := by
    simp [pos0, LayerPosition.initial, LayerPosition.toAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress, htree]
  rcases xmss_pk_from_sig_refines_vcvio pk_seed ht hinv idx_leaf
      (sig.val[0]'hlt0) m
      { layer_adrs := { val := 0#u32 }, tree_adrs_high := { val := 0#u32 },
        tree_adrs_low := { val := idx_tree }, type_const := { val := 0#u32 },
        key_pair_adrs := { val := 0#u32 }, chain_adrs := { val := 0#u32 },
        hash_adrs := { val := 0#u32 } }
      pos0.toAdrs hpos0_adrs_layer.symm rfl hpos0_adrs_tree.symm rfl rfl with
    ⟨root0, hroot0_eq, hroot0_val⟩
  rw [hroot0_eq, bind_ok]
  dsimp only
  rw [bind_ok]
  rcases ht_verify_loop_spec pk_seed ht hinv sig 6 1#u32 pos0 rfl idx_tree idx_leaf
      { val := 0#u32 } { val := idx_tree } root0 rfl (by decide) rfl htree with
    ⟨root1, hroot1_eq, _, hroot1_pos⟩
  rw [hroot1_eq, bind_ok]
  have hrec := hroot1_pos (by decide)
  have hpk_from_sig : arrayToBytes root1 =
      SLHDSA.GeneralHypertree.pkFromSig vp128s prims128s
        (arrayToBytes m) (toVcvioHt sig) (arrayToBytes pk_seed) parts := by
    have hpk_eq := SLHDSA.GeneralHypertree.pkFromSig_eq_recoverFromPosition vp128s prims128s
      (arrayToBytes m) (toVcvioHt sig) (arrayToBytes pk_seed) parts
    rw [hpk_eq]
    dsimp only
    let ht7 : Vector _ 7 := toVcvioHt sig
    have hadd2 := SLHDSA.GeneralHypertree.recoverFromPosition_add_two vp128s prims128s
      (arrayToBytes pk_seed) pos0 5 rfl (arrayToBytes m) ht7
    have hhead : ht7.head = toVcvioXmss (sig.val[0]'hlt0) := by
      exact vector_head_ofFn (fun i : Fin 7 =>
        toVcvioXmss (sig.val[i.val]'(by rw [sig.property]; exact i.isLt)))
    have htail : ht7.tail =
        Vector.ofFn (fun k : Fin 6 => (toVcvioHt sig)[1 + k.val]'(by change 1 + k.val < 7; omega)) := by
      apply Vector.ext; intro i hi
      rw [vector_getElem_tail, Vector.getElem_ofFn]
      congr 1; dsimp only; omega
    have hleaf0 : pos0.leaf.val = idx_leaf.val := hleaf.symm
    have hroot_eq : SLHDSA.xmssPkFromSig prims128s pos0.leaf.val ht7.head
        (arrayToBytes m) (arrayToBytes pk_seed) pos0.toAdrs = arrayToBytes root0 := by
      rw [hhead, hleaf0, ← hroot0_val]
    refine (hrec.trans ?_).trans hadd2.symm
    dsimp only
    exact congrArg₂ (SLHDSA.GeneralHypertree.recoverFromPosition vp128s prims128s
      (arrayToBytes pk_seed) (pos0.next (by simp [pos0, LayerPosition.initial]; decide))
      6 (by simp [pos0, LayerPosition.next, LayerPosition.initial]; decide))
      hroot_eq.symm htail.symm
  refine ⟨decide (root1 = pk_root), partial_eq_eq_array_u8 root1 pk_root, ?_⟩
  have hveq := SLHDSA.GeneralHypertree.verify_eq_decide vp128s prims128s
    (arrayToBytes m) (toVcvioHt sig) (arrayToBytes pk_seed) parts (arrayToBytes pk_root)
  refine Eq.trans ?_ hveq.symm
  rw [← hpk_from_sig]
  by_cases h : root1 = pk_root
  · subst h
    simp only [decide_true]
    exact Eq.symm (by
      have hdec : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true := fun {p d} hp => by
        cases d with
        | isTrue _ => rfl
        | isFalse hnp => exact False.elim (hnp hp)
      exact hdec rfl)
  · have hne : arrayToBytes root1 ≠ arrayToBytes pk_root := fun heq => h (arrayToBytes_injective heq)
    exact (decide_eq_false h).trans (decide_eq_false hne).symm

/-! ## Section 3: Internal and Pure Verification -/

private theorem hmsg_eq_shakeHmsg (rand : prims128s.Y) (pkSeed : prims128s.PkSeed)
    (pkRoot : prims128s.Y) (msg : List SLHDSA.Byte) :
    prims128s.Hmsg rand pkSeed pkRoot msg =
      shakeHmsg FipsParameterSet.SLHDSA_SHAKE_128s.params rand pkSeed pkRoot msg := by
  rfl

/-- Extracted `raw_slh_verify_internal` never panics and refines
`SLHDSA.GeneralScheme.verifyInternal` at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
theorem raw_slh_verify_internal_refines_vcvio
    (vk : slh_dsa.verifying_key.VerifyingKey)
    (msg : Slice (Slice (Slice Std.U8)))
    (sig : slh_dsa.signature_encoding.Signature) :
    ∃ r : core.result.Result Unit signature.error.Error,
      slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_slh_verify_internal
        vk msg sig = ok r ∧
      (match r with | .Ok () => true | .Err _ => false) =
        SLHDSA.GeneralScheme.verifyInternal vp128s prims128s
          (flattenParts msg).data.toList (toVcvioSig sig) (toVcvioPk vk) := by
  unfold slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_slh_verify_internal
  rcases new_from_pk_seed_spec vk.pk_seed with ⟨ht, hht_eq, hht_inv⟩
  rw [hht_eq, bind_ok]
  rcases h_msg_refines_vcvio sig.randomizer vk.pk_seed vk.pk_root msg with
    ⟨digest, hdig_eq, hdig_val⟩
  rw [hdig_eq, bind_ok]
  rcases split_digest_refines_vcvio digest with ⟨md, idx_tree, idx_leaf, hsplit_eq, hmd_eq, htree_eq, hleaf_eq⟩
  rw [hsplit_eq, bind_ok_triple]
  set parts := splitDigest FipsParameterSet.SLHDSA_SHAKE_128s.params (arrayToBytes digest)
  have hfors_new : slh_dsa.address.ForsTree.new idx_tree idx_leaf =
      ok ({ layer_adrs := { val := 0#u32 }, tree_adrs_high := { val := 0#u32 },
            tree_adrs_low := { val := idx_tree }, type_const := { val := 3#u32 },
            key_pair_adrs := { val := idx_leaf }, tree_height := { val := 0#u32 },
            tree_index := { val := 0#u32 } } : slh_dsa.address.ForsTree) := by
    unfold slh_dsa.address.ForsTree.new Aeneas.Std.Mono.into Aeneas.Std.Mono.MonoFrom.fromVal
      slh_dsa.address.ForsTree.Insts.Slh_dsaAddressAddress.TYPE_CONST
      instMonoFromU32U32 instMonoFromU64U64
    simp only [bind_ok]
  rw [hfors_new, bind_ok]
  rcases fors_pk_from_sig_refines_vcvio vk.pk_seed ht hht_inv sig.fors_sig md
      { layer_adrs := { val := 0#u32 }, tree_adrs_high := { val := 0#u32 },
        tree_adrs_low := { val := idx_tree }, type_const := { val := 3#u32 },
        key_pair_adrs := { val := idx_leaf }, tree_height := { val := 0#u32 },
        tree_index := { val := 0#u32 } }
      parts.forsAdrs rfl rfl rfl htree_eq rfl rfl hleaf_eq with
    ⟨fors_pk, hfors_eq, hfors_val⟩
  rw [hfors_eq, bind_ok]
  rcases ht_verify_refines_vcvio vk.pk_seed ht hht_inv fors_pk sig.ht_sig idx_tree idx_leaf
      vk.pk_root parts htree_eq hleaf_eq with
    ⟨b, hb_eq, hb_val⟩
  rw [hb_eq, bind_ok]
  have hmd_list : md.val.map u8ToByte = parts.md.toList := by
    rw [← hmd_eq]
    rfl
  have hparts_eq : parts = splitDigest vp128s.params
      (prims128s.Hmsg (toVcvioSig sig).randomness (toVcvioPk vk).pkSeed (toVcvioPk vk).pkRoot
        (flattenParts msg).data.toList) := by
    dsimp only [parts, toVcvioSig, toVcvioPk]
    exact congrArg (splitDigest FipsParameterSet.SLHDSA_SHAKE_128s.params)
      (hdig_val.trans (hmsg_eq_shakeHmsg _ _ _ _).symm)
  have hb_final : b = SLHDSA.GeneralScheme.verifyInternal vp128s prims128s
      (flattenParts msg).data.toList (toVcvioSig sig) (toVcvioPk vk) := by
    have hveq := SLHDSA.GeneralScheme.verifyInternal_eq vp128s prims128s
      (flattenParts msg).data.toList (toVcvioSig sig) (toVcvioPk vk)
    refine Eq.trans ?_ hveq.symm
    dsimp only
    rw [hb_val, hfors_val, hmd_list, ← hparts_eq]
    rfl
  unfold core.bool.Bool.then_some signature.error.Error.new
    signature.error.Error.Insts.CoreDefaultDefault.default core.option.Option.ok_or
  cases b
  · exact ⟨.Err (), by simp, hb_final⟩
  · exact ⟨.Ok (), by simp, hb_final⟩

private theorem flattenParts_pure_eq (msg ctx : Slice Std.U8) (ctx_len : Std.U8)
    (hlen : ctx_len.val = ctx.val.length) :
    (flattenParts
      (Array.to_slice
        (Array.make 2#usize
          [ Array.to_slice
              (Array.make 3#usize
                [ Array.to_slice (Array.make 1#usize [ 0#u8 ]),
                  Array.to_slice (core.num.U8.to_be_bytes ctx_len),
                  ctx ]),
            Array.to_slice (Array.make 1#usize [ msg ]) ]))).data.toList =
      [0, UInt8.ofNat (sliceToBytes ctx).length] ++ sliceToBytes ctx ++ sliceToBytes msg := by
  have hctx_len : (sliceToBytes ctx).length = ctx.val.length := by
    simp [sliceToBytes]
  have hbyte : u8ToByte ctx_len = UInt8.ofNat (sliceToBytes ctx).length := by
    rw [hctx_len, ← hlen]
    unfold u8ToByte
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change ctx_len.bv.toNat = ctx_len.bv.toNat % 256
    exact (Nat.mod_eq_of_lt ctx_len.bv.isLt).symm
  have htobe : (core.num.U8.to_be_bytes ctx_len).val = [ctx_len] := by
    unfold core.num.U8.to_be_bytes
    have hbe : ctx_len.bv.toBEBytes = [ctx_len.bv] := by
      unfold BitVec.toBEBytes BitVec.toLEBytes
      simp [BitVec.toLEBytes]
    rw [Array.from_val, hbe]
    rfl
  have hlist : ∀ (l : List Std.U8), (listU8ToByteArray l).data.toList = l.map u8ToByte := by
    intro l
    simp only [listU8ToByteArray, List.toList_toArray]
    exact List.map_congr_left (fun x _ => u8ToVcvio_eq_u8ToByte x)
  have happ : ∀ (a b : ByteArray), (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
    intro a b; simp
  have hfp : flattenParts
      (Array.to_slice
        (Array.make 2#usize
          [ Array.to_slice
              (Array.make 3#usize
                [ Array.to_slice (Array.make 1#usize [ 0#u8 ]),
                  Array.to_slice (core.num.U8.to_be_bytes ctx_len),
                  ctx ]),
            Array.to_slice (Array.make 1#usize [ msg ]) ])) =
      listU8ToByteArray [0#u8] ++ listU8ToByteArray [ctx_len] ++
      listU8ToByteArray ctx.val ++ listU8ToByteArray msg.val := by
    unfold flattenParts flattenGroup
    simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, htobe,
      List.foldl, ByteArray.empty_append, ByteArray.append_assoc]
  rw [hfp, happ, happ, happ, hlist, hlist, hlist, hlist]
  simp only [List.map, hbyte]
  have h0 : u8ToByte 0#u8 = 0 := rfl
  rw [h0]
  simp [sliceToBytes]

/-- Extracted `try_verify_with_context` never panics and refines
`SLHDSA.External.verifyPure` at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
theorem try_verify_with_context_refines_vcvio
    (vk : slh_dsa.verifying_key.VerifyingKey)
    (msg : Slice Std.U8) (ctx : Slice Std.U8)
    (sig : slh_dsa.signature_encoding.Signature) :
    ∃ r : core.result.Result Unit signature.error.Error,
      slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.try_verify_with_context
        vk msg ctx sig = ok r ∧
      (match r with | .Ok () => true | .Err _ => false) =
        SLHDSA.External.verifyPure vp128s prims128s
          (sliceToBytes msg) (toVcvioSig sig) (sliceToBytes ctx) (toVcvioPk vk) := by
  unfold slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.try_verify_with_context
    slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_try_verify_with_context
    lift U8.Insts.CoreConvertTryFromUsize.try_from
  rw [bind_ok]
  have hmax8 : UScalar.max .U8 = 255 := by scalar_tac
  have hlen_ctx : (Slice.len ctx).val = (sliceToBytes ctx).length := by
    simp [Slice.len, sliceToBytes]
  by_cases hle : (Slice.len ctx).val ≤ UScalar.max .U8
  · simp only [hle, ↓reduceIte, bind_ok]
    set ctx_len : Std.U8 := ⟨BitVec.ofNat 8 (Slice.len ctx).val⟩
    have hcl_val : ctx_len.val = ctx.val.length := by
      change (BitVec.ofNat 8 (Slice.len ctx).val).toNat = ctx.val.length
      rw [BitVec.toNat_ofNat]
      have : (Slice.len ctx).val = ctx.val.length := by simp [Slice.len]
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rcases raw_slh_verify_internal_refines_vcvio vk
        (Array.to_slice
          (Array.make 2#usize
            [ Array.to_slice
                (Array.make 3#usize
                  [ Array.to_slice (Array.make 1#usize [ 0#u8 ]),
                    Array.to_slice (core.num.U8.to_be_bytes ctx_len),
                    ctx ]),
              Array.to_slice (Array.make 1#usize [ msg ]) ])) sig with
      ⟨r, hr_eq, hr_val⟩
    refine ⟨r, hr_eq, ?_⟩
    rw [hr_val, flattenParts_pure_eq msg ctx ctx_len hcl_val]
    unfold SLHDSA.External.verifyPure
    rw [SLHDSA.External.encodePureMessage_eq_ok (sliceToBytes ctx) (sliceToBytes msg) (by omega)]
  · simp only [hle, ↓reduceIte, bind_ok]
    unfold signature.error.Error.new signature.error.Error.Insts.CoreDefaultDefault.default
    rw [bind_ok]
    refine ⟨core.result.Result.Err (), rfl, ?_⟩
    symm
    exact SLHDSA.External.verifyPure_eq_false_of_contextTooLong vp128s prims128s
      (sliceToBytes msg) (toVcvioSig sig) (sliceToBytes ctx) (toVcvioPk vk) (by omega)

/-- Extracted `shake128s_verify_internal` (pure verification with empty context)
never panics and refines `SLHDSA.External.verifyPure` at `ctx = []`. -/
theorem shake128s_verify_internal_refines_vcvio
    (vk : slh_dsa.verifying_key.VerifyingKey)
    (msg : Slice Std.U8) (sig : slh_dsa.signature_encoding.Signature) :
    ∃ b : Bool,
      shake128s_verify_internal vk msg sig = ok b ∧
      b = SLHDSA.External.verifyPure vp128s prims128s
        (sliceToBytes msg) (toVcvioSig sig) [] (toVcvioPk vk) := by
  unfold shake128s_verify_internal lift
  rw [bind_ok]
  rcases try_verify_with_context_refines_vcvio vk msg
      (Array.to_slice (Std.Array.empty Std.U8)) sig with ⟨r, hr_eq, hr_val⟩
  rw [hr_eq, bind_ok]
  have hempty : sliceToBytes (Array.to_slice (Std.Array.empty Std.U8)) = [] := by
    simp [sliceToBytes, Array.to_slice, Std.Array.empty]
  rw [hempty] at hr_val
  unfold core.result.Result.is_ok
  cases r <;> simp [hr_val]

/-! ## Section 4: Wire-Level Refinement (Bytes In, Bool Out) -/

/-- End-to-end pure wire verification: decoding `pk_bytes` and `sig_bytes` via
`shake128s_vk_try_from` / `shake128s_sig_try_from` and running `try_verify_with_context`
never panics and agrees with `SLHDSA.External.verifyPureWire` on all byte inputs. -/
theorem shake128s_verify_pure_wire_refines_vcvio
    (pk_bytes msg ctx sig_bytes : Slice Std.U8) :
    ∃ b : Bool,
      (do
        let rvk ← shake128s_vk_try_from pk_bytes
        let rsig ← shake128s_sig_try_from sig_bytes
        match rvk, rsig with
        | core.result.Result.Ok vk, core.result.Result.Ok sig =>
          let r ← slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.try_verify_with_context
            vk msg ctx sig
          core.result.Result.is_ok r
        | _, _ => ok false) = ok b ∧
      b = SLHDSA.External.verifyPureWire vp128s prims128s codec128s
        (sliceToBytes pk_bytes) (sliceToBytes msg) (sliceToBytes ctx) (sliceToBytes sig_bytes) := by
  unfold SLHDSA.External.verifyPureWire
  rcases shake128s_vk_try_from_panic_free pk_bytes with ⟨rvk, hrvk⟩
  rcases shake128s_sig_try_from_panic_free sig_bytes with ⟨rsig, hrsig⟩
  rw [hrvk, bind_ok, hrsig, bind_ok]
  cases hrvk_case : rvk with
  | Err e =>
    have hrej := (shake128s_vk_try_from_rejects_iff_vcvio pk_bytes).mp (hrvk_case ▸ hrvk)
    cases hdec : decodePublicKey codec128s (sliceToBytes pk_bytes) with
    | error _ => exact ⟨false, rfl, rfl⟩
    | ok a =>
      have hdec' : decodeApprovedPublicKey .SLHDSA_SHAKE_128s (sliceToBytes pk_bytes) = Except.ok a := hdec
      rw [hdec'] at hrej; simp [Except.isOk, Except.toBool] at hrej
  | Ok vk =>
    have hpk_dec := (shake128s_vk_try_from_refines_vcvio pk_bytes vk).mp (hrvk_case ▸ hrvk)
    change decodePublicKey codec128s (sliceToBytes pk_bytes) = Except.ok (toVcvioPk vk) at hpk_dec
    rw [hpk_dec]
    cases hrsig_case : rsig with
    | Err e =>
      have hrej := (shake128s_sig_try_from_rejects_iff_vcvio sig_bytes).mp (hrsig_case ▸ hrsig)
      cases hdec : decodeSignature vp128s codec128s (sliceToBytes sig_bytes) with
      | error _ => exact ⟨false, rfl, rfl⟩
      | ok a =>
        have hdec' : decodeApprovedSignature .SLHDSA_SHAKE_128s (sliceToBytes sig_bytes) = Except.ok a := hdec
        rw [hdec'] at hrej; simp [Except.isOk, Except.toBool] at hrej
    | Ok sig =>
      have hsig_dec := (shake128s_sig_try_from_refines_vcvio sig_bytes sig).mp (hrsig_case ▸ hrsig)
      change decodeSignature vp128s codec128s (sliceToBytes sig_bytes) = Except.ok (toVcvioSig sig) at hsig_dec
      rw [hsig_dec]
      dsimp only
      rcases try_verify_with_context_refines_vcvio vk msg ctx sig with ⟨r, hr_eq, hr_val⟩
      rw [hr_eq, bind_ok]
      unfold core.result.Result.is_ok
      cases r <;> simp [hr_val]

/-- End-to-end internal wire verification: decoding `pk_bytes` and `sig_bytes` via
`shake128s_vk_try_from` / `shake128s_sig_try_from` and running `raw_slh_verify_internal`
never panics and agrees with `SLHDSA.External.verifyInternalWire` on all byte inputs. -/
theorem shake128s_verify_internal_wire_refines_vcvio
    (pk_bytes : Slice Std.U8) (msg : Slice (Slice (Slice Std.U8))) (sig_bytes : Slice Std.U8) :
    ∃ b : Bool,
      (do
        let rvk ← shake128s_vk_try_from pk_bytes
        let rsig ← shake128s_sig_try_from sig_bytes
        match rvk, rsig with
        | core.result.Result.Ok vk, core.result.Result.Ok sig =>
          let r ← slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_slh_verify_internal
            vk msg sig
          core.result.Result.is_ok r
        | _, _ => ok false) = ok b ∧
      b = SLHDSA.External.verifyInternalWire vp128s prims128s codec128s
        (sliceToBytes pk_bytes) (flattenParts msg).data.toList (sliceToBytes sig_bytes) := by
  unfold SLHDSA.External.verifyInternalWire
  rcases shake128s_vk_try_from_panic_free pk_bytes with ⟨rvk, hrvk⟩
  rcases shake128s_sig_try_from_panic_free sig_bytes with ⟨rsig, hrsig⟩
  rw [hrvk, bind_ok, hrsig, bind_ok]
  cases hrvk_case : rvk with
  | Err e =>
    have hrej := (shake128s_vk_try_from_rejects_iff_vcvio pk_bytes).mp (hrvk_case ▸ hrvk)
    cases hdec : decodePublicKey codec128s (sliceToBytes pk_bytes) with
    | error _ => exact ⟨false, rfl, rfl⟩
    | ok a =>
      have hdec' : decodeApprovedPublicKey .SLHDSA_SHAKE_128s (sliceToBytes pk_bytes) = Except.ok a := hdec
      rw [hdec'] at hrej; simp [Except.isOk, Except.toBool] at hrej
  | Ok vk =>
    have hpk_dec := (shake128s_vk_try_from_refines_vcvio pk_bytes vk).mp (hrvk_case ▸ hrvk)
    change decodePublicKey codec128s (sliceToBytes pk_bytes) = Except.ok (toVcvioPk vk) at hpk_dec
    rw [hpk_dec]
    cases hrsig_case : rsig with
    | Err e =>
      have hrej := (shake128s_sig_try_from_rejects_iff_vcvio sig_bytes).mp (hrsig_case ▸ hrsig)
      cases hdec : decodeSignature vp128s codec128s (sliceToBytes sig_bytes) with
      | error _ => exact ⟨false, rfl, rfl⟩
      | ok a =>
        have hdec' : decodeApprovedSignature .SLHDSA_SHAKE_128s (sliceToBytes sig_bytes) = Except.ok a := hdec
        rw [hdec'] at hrej; simp [Except.isOk, Except.toBool] at hrej
    | Ok sig =>
      have hsig_dec := (shake128s_sig_try_from_refines_vcvio sig_bytes sig).mp (hrsig_case ▸ hrsig)
      change decodeSignature vp128s codec128s (sliceToBytes sig_bytes) = Except.ok (toVcvioSig sig) at hsig_dec
      rw [hsig_dec]
      dsimp only
      rcases raw_slh_verify_internal_refines_vcvio vk msg sig with ⟨r, hr_eq, hr_val⟩
      rw [hr_eq, bind_ok]
      unfold core.result.Result.is_ok
      cases r <;> simp [hr_val]

end SlhDsaExtracted.VerifySpec
